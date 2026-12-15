"""Check that the Lean axiom reporter covered exactly the listed targets."""

from pathlib import Path
import re
import sys

targets = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
report = Path(sys.argv[2]).read_text(encoding="utf-8")
permitted = {"propext", "Classical.choice", "Quot.sound"}
lines = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", report):
    lines[name] = set(axioms.split(", ")) if axioms else set()
for name in re.findall(r"'([^']+)' does not depend on any axioms", report):
    lines[name] = set()
if set(lines) != set(targets):
    raise SystemExit(f"Axiom report coverage differs: {sorted(set(lines) ^ set(targets))}")
for name in targets:
    forbidden = lines[name] - permitted
    if forbidden:
        raise SystemExit(f"{name}: unexpected axioms {sorted(forbidden)}")
print(f"{len(targets)} audited targets")

