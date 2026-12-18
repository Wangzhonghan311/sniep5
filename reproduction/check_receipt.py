"""Verify completed comparisons against the frozen corpus without solving again."""
import json
from pathlib import Path
root = Path(__file__).resolve().parent
frozen = (root/'fixed-trace/solver/old-results.jsonl').read_text().splitlines()
observed = [line for line in (root/'receipts/paired.txt').read_text().splitlines() if line.startswith('[')]
if len(observed) != 11 or len(frozen) != 11:
    raise ValueError('expected 11 rows')
for i, (actual, target) in enumerate(zip(observed, frozen)):
    xs, expected, branch, _ = json.loads(target)
    row = json.loads(actual)
    if row[:5] != [i, xs, expected, branch, expected] or len(row) != 6:
        raise ValueError((row, target))
print('11/11 saved rows agree with both decisions and the common-shift branch')
