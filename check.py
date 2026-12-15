"""Run the paper's finite tests in separate processes."""
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    root = Path(__file__).resolve().parent
    for script in sorted(root.glob("verify_*.py")):
        print(script.name, flush=True)
        args = [sys.executable, "-B", script.name]
        subprocess.run(args, cwd=root, check=True)
    print("All finite checks passed.")
