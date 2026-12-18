import json
import os
import re
from pathlib import Path

forbidden = {
    "sorry", "admit", "sorryAx", "native_decide", "ofReduceBool", "trustCompiler",
    "implemented_by", "unsafe", "opaque", "partial", "axioms", "ofReduceNat", "extern", "run_elab", "run_meta",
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
        if token == "axioms" and source[max(0,start-7):start] == "#print ": return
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
        )
except (OSError, ValueError) as error:
    raise SystemExit(f"FAIL: {error}") from error

blocked = [location for token, location in hits if token in forbidden]
if blocked:
    print(*blocked, sep="\n")
    raise SystemExit("FAIL: found forbidden Lean tokens")
print(f"PASS: {len(paths)} module headers and line limits, 0 placeholders, 0 forbidden tokens")

print("=== 3. custom axiom declaration scan ===", flush=True)
axioms = [location for token, location in hits if token == "axiom"]
if axioms:
    print(*axioms, sep="\n")
    raise SystemExit("FAIL: found custom axiom declarations")
print("PASS: 0 custom axioms")
