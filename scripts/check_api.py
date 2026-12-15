"""Compare normalized, elaborated Lean types with the v0.9 public API."""
import hashlib
from pathlib import Path
import sys

BASELINE = Path(__file__).with_name("api-0.9.sha256")


def read_rows(lines, baseline=False):
    result = {}
    for row in lines:
        parts = row.rstrip(b"\n").split(b"\t")
        if len(parts) != (2 if baseline else 4):
            raise ValueError(f"Unexpected Lean output: {row[:180]!r}")
        name = parts[0].decode("utf-8")
        if not name or name in result:
            raise ValueError(f"Empty or duplicate declaration: {name!r}")
        result[name] = (parts[1].decode("ascii") if baseline else hashlib.sha256(row).hexdigest())
    if not result:
        raise ValueError("Empty API snapshot")
    return result


def main():
    with BASELINE.open("rb") as src:
        old = read_rows(src, baseline=True)
    new = read_rows(sys.stdin.buffer)
    removed = old.keys() - new.keys()
    changed = {n for n in old.keys() & new.keys() if old[n] != new[n]}
    added = new.keys() - old.keys()
    print(f"v0.9 baseline: {len(old)} public declarations. Current: {len(new)}.")
    print(f"Removed: {len(removed)}. Changed signatures: {len(changed)}. Added: {len(added)}.")
    for status, names in [("removed", removed), ("changed", changed), ("added", added)]:
        for name in sorted(names):
            print(f"{status} {name}")
    return int(bool(removed or changed))


if __name__ == "__main__":
    sys.exit(main())
