#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd -- "$(dirname -- "$0")"

VERIFY_LOG=$(mktemp)
AUDIT_LOG=$(mktemp)
trap 'rm -f "$VERIFY_LOG" "$AUDIT_LOG"' EXIT
export VERIFY_LOG AUDIT_LOG

echo "=== 1. lake build ==="
lake --wfail --log-level=warning build
echo "PASS: lake build completed with 0 errors and 0 warnings."

python3 - <<'PY'
import json
import os
import re
from pathlib import Path

forbidden = {
    "sorry", "admit", "sorryAx", "native_decide", "ofReduceBool", "trustCompiler",
    "implemented_by", "unsafe", "opaque", "partial",
}
word = re.compile(r"[\w']+")
char_literal = re.compile(r"'(?:[^\\\n']|\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.))'")
raw_string = re.compile(r'r(#+)?"')
interpolated_terms = {
    "s!", "m!", "f!", "v!", "dbg_trace", "println!", "throwError",
    "reportEMatchIssue!", "reportIssue!", "reportDbgIssue!",
}
diagnostics = {
    "throwErrorAt", "throwNamedError", "throwNamedErrorAt",
    "logNamedError", "logNamedErrorAt", "logNamedWarning", "logNamedWarningAt",
}
traces = {"trace", "trace_goal"}


def scan_source(path):
    source = path.read_text(encoding="utf-8")
    offset = 0
    hits = []

    def record(token, start):
        if token in forbidden or token == "axiom":
            hits.append((token, f"{path}:{source.count(chr(10), 0, start) + 1}: {token}"))

    def skip_block_comment():
        nonlocal offset
        depth = 1
        offset += 2
        while depth and offset < len(source):
            if source.startswith("/-", offset):
                depth += 1
                offset += 2
            elif source.startswith("-/", offset):
                depth -= 1
                offset += 2
            else:
                offset += 1
        if depth:
            raise ValueError(f"{path}: unterminated block comment")

    def scan_string(interpolated):
        nonlocal offset
        offset += 1
        while offset < len(source):
            char = source[offset]
            offset += 1
            if char == '"':
                return
            if char == "\\":
                offset += 1
            elif char == "{" and interpolated:
                scan_code(in_splice=True)
        raise ValueError(f"{path}: unterminated string")

    def scan_code(in_splice=False):
        nonlocal offset
        prefix = ""
        braces = 0
        while offset < len(source):
            char = source[offset]
            if source.startswith("--", offset):
                newline = source.find("\n", offset)
                offset = len(source) if newline == -1 else newline
            elif source.startswith("/-", offset):
                skip_block_comment()
            elif char.isspace():
                offset += 1
            elif char == '"':
                scan_string(prefix in interpolated_terms or prefix in diagnostics or prefix == "trace]")
                prefix = ""
            elif char == "«":
                end = source.find("»", offset + 1)
                if end == -1:
                    raise ValueError(f"{path}: unterminated quoted identifier")
                identifier = source[offset + 1:end]
                if identifier in forbidden:
                    record(identifier, offset)
                offset = end + 1
                prefix = ""
            elif match := raw_string.match(source, offset):
                close = '"' + (match[1] or "")
                end = source.find(close, match.end())
                if end == -1:
                    raise ValueError(f"{path}: unterminated raw string")
                offset = end + len(close)
                prefix = ""
            elif match := char_literal.match(source, offset):
                offset = match.end()
                prefix = ""
            elif match := word.match(source, offset):
                token = match[0]
                record(token, offset)
                offset = match.end()
                if source.startswith("!", offset) and token + "!" in interpolated_terms:
                    token += "!"
                    offset += 1
                if prefix not in diagnostics and prefix != "trace[":
                    prefix = token
            else:
                offset += 1
                if in_splice and char == "}":
                    if braces == 0:
                        return
                    braces -= 1
                elif in_splice and char == "{":
                    braces += 1
                if char == "[" and prefix in traces:
                    prefix = "trace["
                elif char == "]" and prefix == "trace[":
                    prefix = "trace]"
                elif char != ".":
                    prefix = ""
        if in_splice:
            raise ValueError(f"{path}: unterminated interpolation")

    scan_code()
    return hits


# Audit project sources, including Lean files outside the library tree.
def raise_walk_error(error):
    raise error


print("=== 2. forbidden Lean token scan ===", flush=True)
try:
    paths = []
    for directory, subdirs, filenames in os.walk(".", onerror=raise_walk_error):
        subdirs[:] = [name for name in subdirs if name not in {".git", ".lake"}]
        paths.extend(Path(directory) / name for name in filenames if name.endswith(".lean"))
    if not paths:
        raise SystemExit("FAIL: no project Lean files found")
    challenge = Path("Challenge.lean")
    challenge_lines = challenge.read_text(encoding="utf-8").splitlines()
    allowed_sorries = {
        f"{challenge}:{n}: sorry"
        for n, line in enumerate(challenge_lines, start=1)
        if line.endswith(":= by sorry") or line == "set_option warn.sorry false"
    }
    theorem_count = len(json.loads(Path("comparator.json").read_text())["theorem_names"])
    if sum(line.endswith(":= by sorry") for line in challenge_lines) != theorem_count:
        raise SystemExit("FAIL: expected one Challenge proof placeholder per compared theorem")
    if len(challenge_lines) > 300 or challenge.stat().st_size > 32 * 1024:
        raise SystemExit("FAIL: Challenge exceeds Palomar's warning-free size limits")

    hits = []
    for path in sorted(paths):
        if path.is_symlink() or not path.is_file():
            raise SystemExit(f"FAIL: {path} is not a regular Lean source file")
        source = path.read_bytes()
        if not source.startswith(b"module\n"):
            raise SystemExit(f"FAIL: {path} must start with a module header")
        line_count = source.count(b"\n") + bool(source and not source.endswith(b"\n"))
        if line_count > 10_000:
            raise SystemExit(f"FAIL: {path} has {line_count} physical lines")
        hits.extend(
            (token, location)
            for token, location in scan_source(path)
            if path != challenge or location not in allowed_sorries
        )
except (OSError, ValueError) as error:
    raise SystemExit(f"FAIL: {error}") from error

blocked = [location for token, location in hits if token in forbidden]
if blocked:
    print(*blocked, sep="\n")
    raise SystemExit("FAIL: found forbidden Lean tokens")
print(f"PASS: {len(paths)} module headers and line limits, {theorem_count} expected Challenge placeholders, 0 forbidden tokens")

print("=== 3. custom axiom declaration scan ===", flush=True)
axioms = [location for token, location in hits if token == "axiom"]
if axioms:
    print(*axioms, sep="\n")
    raise SystemExit("FAIL: found custom axiom declarations")
print("PASS: 0 custom axioms")
PY

echo "=== 4. Verification.lean (#print axioms) ==="
if ! lake env lean Sniep5/Verification.lean > "$VERIFY_LOG" 2>&1; then
  cat "$VERIFY_LOG"
  exit 1
fi

python3 - <<'PY'
import os
import re
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
required = {
    "Sniep5.sniep5_global_criterion",
    "Sniep5.sniep5_global_criterion_with_finite_bounds",
    "Sniep5.mcdonald_neumann_ineq_proved",
    "Sniep5.BranchR.cells_partition",
    "Sniep5.BranchR.cells_sign_invariant",
    "Sniep5.BranchR.finite_sampling_43",
    "Sniep5.branchR_criterion_cells_43",
}
expected = set(re.findall(
    r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)",
    Path("Sniep5/Verification.lean").read_text(encoding="utf-8"),
    re.MULTILINE,
))
if missing := required - expected:
    raise SystemExit(f"FAIL: missing #print axioms directives for {sorted(missing)}")
entry = re.compile(
    r"^(?:info:[ \t]*)?'(?P<theorem>[^\n]+?)'\s+"
    r"(?:depends on axioms:\s*\[(?P<axioms>[^\]]*)\]|does not depend on any axioms)[ \t]*$",
    re.MULTILINE,
)
log = Path(os.environ["VERIFY_LOG"]).read_text(encoding="utf-8")
seen = set()
end = 0
for match in entry.finditer(log):
    if unexpected := log[end:match.start()].strip():
        raise SystemExit(f"FAIL: unexpected verification output:\n{unexpected}")
    theorem = match["theorem"]
    if theorem in seen:
        raise SystemExit(f"FAIL: duplicate axiom report for {theorem}")
    seen.add(theorem)
    axioms = match["axioms"]
    if axioms and axioms.strip():
        dependencies = {name.strip() for name in axioms.split(",")}
        if disallowed := dependencies - allowed:
            raise SystemExit(f"FAIL: {theorem} depends on disallowed axioms: {sorted(disallowed)}")
    end = match.end()

if unexpected := log[end:].strip():
    raise SystemExit(f"FAIL: unexpected verification output:\n{unexpected}")
if not seen:
    raise SystemExit("FAIL: no theorem axiom reports found")
if missing := expected - seen:
    raise SystemExit(f"FAIL: missing axiom reports for {sorted(missing)}")
if unexpected := seen - expected:
    raise SystemExit(f"FAIL: unexpected axiom reports for {sorted(unexpected)}")
print(f"Total #print axioms checked: {len(seen)}")
print("PASS: all dependencies are in {propext, Classical.choice, Quot.sound}.")
PY

echo "=== 5. Audit.lean (standalone referee entry) ==="
if ! lake env lean Audit.lean > "$AUDIT_LOG" 2>&1; then
  cat "$AUDIT_LOG"
  exit 1
fi
python3 - <<'PY'
import json
import os
import re
from pathlib import Path

allowed = {"propext", "Classical.choice", "Quot.sound"}
required = {
    "Sniep5.Audit.realizableSpec5_eq",
    "Sniep5.sniep5_global_criterion",
    "Sniep5.sniep5_global_criterion_with_finite_bounds",
    "Sniep5.mcdonald_neumann_ineq_proved",
    "Sniep5.spector_zero_trace_iff_proved",
    "Sniep5.loewy_mcdonald_2004_thm4_proved",
}
required.update(json.loads(Path("comparator.json").read_text())["theorem_names"])
audit_src = Path("Audit.lean").read_text(encoding="utf-8")
expected_checks = len(re.findall(r"^[ \t]*#check\b", audit_src, re.MULTILINE))
expected_axioms = set(re.findall(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)", audit_src, re.MULTILINE))
if missing := required - expected_axioms:
    raise SystemExit(f"FAIL (Audit.lean): missing #print axioms directives for {sorted(missing)}")

log = Path(os.environ["AUDIT_LOG"]).read_text(encoding="utf-8")
if re.search(r"^(?:error|warning):", log, re.MULTILINE):
    raise SystemExit(f"FAIL (Audit.lean): diagnostics present:\n{log}")

axiom_line = re.compile(
    r"^(?:info:[ \t]*)?'(?P<theorem>[^\n]+?)'\s+"
    r"(?:depends on axioms:\s*\[(?P<axioms>[^\]]*)\]|does not depend on any axioms)[ \t]*$",
    re.MULTILINE,
)
seen = set()
for match in axiom_line.finditer(log):
    thm = match["theorem"]
    if thm in seen:
        raise SystemExit(f"FAIL (Audit.lean): duplicate axiom report for {thm}")
    seen.add(thm)
    axioms = match["axioms"]
    if axioms and axioms.strip():
        deps = {n.strip() for n in axioms.split(",")}
        if disallowed := deps - allowed:
            raise SystemExit(f"FAIL (Audit.lean): {thm} depends on {sorted(disallowed)}")

# Verify remaining text consists only of `#check` output lines (no unexpected errors/notes).
rem = axiom_line.sub("", log).strip()
check_headers = re.findall(r"^Sniep5\.", rem, re.MULTILINE) + re.findall(r"^Sniep5Criterion\b", rem, re.MULTILINE)
if len(check_headers) != expected_checks:
    raise SystemExit(f"FAIL (Audit.lean): expected {expected_checks} #check outputs, saw {len(check_headers)}:\n{rem}")
if seen != expected_axioms:
    raise SystemExit(f"FAIL (Audit.lean): axiom report mismatch: missing={sorted(expected_axioms - seen)}, extra={sorted(seen - expected_axioms)}")
print(f"PASS: Audit.lean verified {len(seen)} declarations in {{propext, Classical.choice, Quot.sound}}.")
PY

echo "PASS: check_lean4.sh completed cleanly."
