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
    "joint/interval",
    "joint/solve",
    "joint/verify",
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
        elif case == "joint/verify":
            if run.stdout.splitlines()[-1] != "Verified 35 cases, 13 strict product gaps.":
                raise SystemExit("Unexpected number of verified examples or strict gaps")
            print(run.stdout.splitlines()[-1])
        else:
            reference = (script.with_name("certificates.json") if case == "joint/solve"
                         else script.with_suffix(".json"))
            if run.stdout != reference.read_text(encoding="utf-8"):
                raise SystemExit(f"Output differs from {case} reference data")
        print(f"Passed  {case}", flush=True)


if __name__ == "__main__":
    main()
