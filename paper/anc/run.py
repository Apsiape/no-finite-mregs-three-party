"""Run the exact checks and compare their output with the archived text."""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
TESTS = ("evaluation", "independence", "arithmetic", "matrices", "verify")


def main():
    for name in TESTS:
        result = subprocess.run([sys.executable, "-I", "-S", "-B", str(HERE/(name+".py"))],
                                check=True, stdout=subprocess.PIPE,
                                encoding="utf-8")
        expected = (HERE/"expected"/(name+".txt")).read_text(encoding="utf-8")
        if result.stdout != expected:
            raise RuntimeError(f"Output differs for {name}")
        print(name + ": matched")
    print("All five checks passed.")


if __name__ == "__main__":
    main()
