"""Run all finite examples without writing to the checkout. Python >= 3.10."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1] / "experiments"
CASES = (
    "rank/inverse",
    "rank/rank",
    "rank/obstructions",
    "critical/columns",
    "critical/switch",
    "critical/first",
    "constants/bounds",
    "rounding/rounding",
    "grid-profile/profiles",
)


def main() -> None:
    for case in CASES:
        script = (ROOT / case).with_suffix(".py")
        run = subprocess.run(
            [sys.executable, "-E", "-S", "-B", script.name],
            cwd=script.parent, stdout=subprocess.PIPE, text=True, check=True,
        )
        if case == "grid-profile/profiles":
            # The program checks both profiles against the examples in the paper.
            print(run.stdout, end="")
        else:
            reference = script.with_suffix(".json")
            if run.stdout != reference.read_text(encoding="utf-8"):
                raise SystemExit(f"Output differs from {case}.json")
        print(f"Passed  {case}", flush=True)


if __name__ == "__main__":
    main()
