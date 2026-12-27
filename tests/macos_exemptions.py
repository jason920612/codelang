"""Check the Mac project graph and reject new or enlarged exemptions in a PR."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from audit_native import check_exemptions, compare_exemptions, read_limits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path)
    parser.add_argument("--base", help="Git revision of the pull request base")
    args = parser.parse_args()
    project = "compiler/macos.clproj"
    ledger = project + ".limits.json"
    graph = json.loads(subprocess.check_output(
        [args.seed.resolve(), "graph", project], cwd=ROOT))
    count, statements, totals = check_exemptions(graph, ROOT / ledger)
    print(f"Mac compiler: {len(graph['functions'])} checked, {count} exempt, "
          f"{statements} statements, {totals['expressions']} expressions, "
          f"{totals['dependencySlots']} dependency slots")
    if args.base:
        previous = read_limits(subprocess.check_output(
            ["git", "cat-file", "blob", args.base + ":" + ledger], cwd=ROOT))
        current = read_limits((ROOT / ledger).read_bytes())
        compare_exemptions(previous, current, set(), set())
        print("Removed exemptions:", sorted(previous[0].keys() - current[0].keys()))


if __name__ == "__main__":
    main()
