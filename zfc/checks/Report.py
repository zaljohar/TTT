"""Summarize only checks with evidence from this job. Keep failures and skipped stages visible."""
from pathlib import Path
from datetime import datetime, timezone
import os
e = os.environ
path = Path('verification-report/console.log')
lines = path.read_text(errors='replace').splitlines() if path.exists() else []
def contains(s):
    return any(s in line for line in lines)
def status(ok):
    return 'Passed' if ok else 'Incomplete'
success = e.get('CHECKS') == 'success' and contains('PASS ZFC verification, five locks')
print('# TTT · ZFC verification report\n')
print('**' + ('Passed' if success else 'Incomplete or failed') + '** for `ZF.zfc_proves_con_nf : ZF.Proves ZF.PureZFC ZF.Code.NFConsistency`.\n')
print('Commit `' + e.get('GITHUB_SHA','local') + '`  ')
if e.get('GITHUB_RUN_ID'):
    url = f"{e['GITHUB_SERVER_URL']}/{e['GITHUB_REPOSITORY']}/actions/runs/{e['GITHUB_RUN_ID']}"
    print(f"[GitHub Actions run]({url}) · Attempt {e.get('GITHUB_RUN_ATTEMPT','1')}  ")
print(datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M UTC')+'\n')
print('| Stage | Outcome |\n|---|---|')
for k, title in [('INPUTS','Archive and Direct comparison'),('INSTALL','Toolchain installation'),('CACHE','Dependencies'),('CHECKS','Complete verification')]:
    print(f"| {title} | {e.get(k,'unrecorded')} |")
print('\n## Verification evidence\n')
print('| Check | Result |\n|---|---|')
def row(title,*markers):
    print('| '+title+' | '+status(all(contains(s) for s in markers))+' |')
row('Default Lean and fresh kernel replay','Build completed successfully','PASS fresh kernel replay','Lean default kernel accepts','PASS all six rejected the same damaged term')
row('L1 · Nine frozen statements and pinned exports','PASS Lake Comparator matched nine','PASS both reference exports','PASS proof export and seven closed sentences')
for num,title,tool,display in [('L2','Paranoid Lean','leanchecker-paranoid','Lean paranoid'),('L3','Con-Leche','con-leche','con-leche'),('L4','Con-Ron','con-ron','con-ron')]:
    row(num+' · '+title,display+' kernel accepts the solution','PASS verified rejection diagnostic for '+tool)
row('L5 · NanoDa and Lean4Lean','nanoda kernel accepts the solution','lean4lean kernel accepts the solution','PASS verified rejection diagnostic for nanoda_bin','PASS verified rejection diagnostic for lean4lean')
for n,(name,title) in enumerate([('axiom_inventory','Pure ZFC axiom inventory'),('membership_only','Auxiliary symbols'),('simultaneous_blocks','Shared carrier and links'),('shift_on_pairs','Simultaneous shift'),('bounded_data','Hereditary size and least database'),('total_safe_levels','Internal recursion and safe levels'),('finite_refutation_transfer','Finite refutation transfer')],1):
    row(f'S{n} · {title}', 'PASS ZF.SemanticAudit.'+name+' |')
row('Whole-module and dependency scans','PASS ZF visited','PASS 52 named dependency checks')
row('Source controls and unused axiom','PASS ten invalid source','PASS whole-module scan rejected')
row('Altered goal, admission and forbidden choice','PASS altered-conclusion rejected','PASS admitted-proof rejected','PASS NanoDa rejected Classical.choice')
row('Damaged proof rejected by six checkers','PASS all six rejected the same damaged term')
print('\nThe evidence concerns the formal definitions in this revision. The audit names and limitations are in the included README. Expected diagnostics on intentionally invalid inputs are retained separately.\n')
print('## Selected log entries\n\n```text')
for line in lines:
    if line.startswith(('Lean (','Build completed','PASS ZF.','PASS export','PASS all','PASS fresh','PASS ZFC','ZF safe roots','Excluded unsafe','PASS 234','PASS 52','PASS proof','PASS verified','PASS altered','PASS admitted','PASS NanoDa','PASS both','PASS Lake','PASS whole','PASS ten','1f0271','Your solution is okay!')):
        print(line[:350])
print('```')
