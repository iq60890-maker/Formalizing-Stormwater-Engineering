"""Build the Stage B dashboard page from the Lean Float run.

Usage (run by scripts/check.sh from the repository root, after scripts/Dashboard.lean):
    python3 scripts/dashboard/build.py docs/dashboard/run.json docs/dashboard/index.html

Author: Eswar Chandra Pudur Vrushailapathi.

Inlines run.json (written by scripts/Dashboard.lean) into scripts/dashboard/template.html, so the
page opens by double-click with no server. The numbers are copied unchanged: this script does no
arithmetic.
"""
import json
import sys
from pathlib import Path

TEMPLATE = Path(__file__).with_name("template.html")
PLACEHOLDER = "/*RUN_JSON*/null"


def main(src: str, dst: str) -> None:
    raw = Path(src).read_text()
    json.loads(raw)  # fail loudly if Lean wrote something that is not JSON
    page = TEMPLATE.read_text()
    if page.count(PLACEHOLDER) != 1:
        sys.exit("template must contain the data placeholder exactly once")
    Path(dst).write_text(page.replace(PLACEHOLDER, raw.strip()))
    print(f"wrote {dst}")


if __name__ == "__main__":
    main(*sys.argv[1:3])
