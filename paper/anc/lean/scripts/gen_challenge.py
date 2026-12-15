"""Freeze a stand-alone Mathlib proof, modular imports, target names and the audit."""
import json
from pathlib import Path
import sys
import re

path = Path(__file__).resolve().parents[1]
mods = (path/'scripts/modules.txt').read_text().splitlines()
imports, bodies, names = [], [], []
for m in mods:
    s = (path/'Mregs'/f'{m}.lean').read_text()
    lines = []
    for ln in s.splitlines():
        if ln.startswith('import '):
            if ln.startswith('import Mathlib.') and ln not in imports:
                imports.append(ln)
            elif ln.startswith('import Mregs.'):
                assert ln[13:] in mods[:mods.index(m)]
            elif not ln.startswith('import Mathlib.'):
                raise ValueError(ln)
        else:
            lines.append(ln)
    if lines: bodies.append(f'\nsection {m}\n'+'\n'.join(lines).strip() + f'\nend\nend {m}\n')
    names += ['Mregs.'+x for x in re.findall(r'^theorem ([^ \n(]+)',s,flags=re.M)]
assert names and len(set(names)) == len(names)
config = dict(challenge_module='Challenge', solution_module='Solution', theorem_names=names,
              permitted_axioms=['propext','Quot.sound','Classical.choice'],
              external_kernels=dict(nanoda=['nanoda_bin']))
def put(f, text):
    p = path/f
    if '--check' in sys.argv:
        if not p.is_file() or p.read_text() != text:
            raise SystemExit('Stale '+f)
    else:
        p.write_text(text)
put('Solution.lean',''.join('import Mregs.'+m+'\n' for m in mods))
put('Challenge.lean','\n'.join(imports)+'\n'+''.join(bodies))
put('scripts/targets.txt',''.join(n+'\n' for n in names))
put('Audit.lean','import Solution\n'+''.join('#print axioms '+n+'\n' for n in names))
put('comparator.json',json.dumps(config, ensure_ascii=False, indent=2)+'\n')
print(len(names),'targets in',len(mods),'modules')
