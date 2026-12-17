"""Render evidence even for a partial run. Missing records fail a successful job."""
import os
from pathlib import Path
import sys

env = os.environ
log = Path("verification-report/console.log")
lines = log.read_text(errors="replace").splitlines() if log.is_file() else []
rows = []
def row(title, *strings):
    rows.append((title, all(any(s in line for line in lines) for s in strings)))

row("Pinned inputs and source screen", "PASS source screen", "PASS pinned original inputs")
row("Default kernel and fresh replay", "Lean default kernel accepts the solution", "PASS fresh kernel replay of Prop87.")
row("L1 · Eleven independent statements and pinned exports", "PASS both reference exports", "PASS exact solution digest", "PASS Lake Comparator matched eleven")
for num, name in enumerate(("Lean paranoid", "con-leche", "con-ron", "nanoda", "lean4lean"), 2):
    row("L%d · %s" % (min(num, 5), name), name+" kernel accepts the solution", "PASS six accepted the pinned export and six rejected")
for i, name in enumerate(("ray_cutoff", "point_fields", "slice_growth", "unique_slice", "concrete_growth", "same_assembly", "all_types"), 1):
    row(f"C{i} · {name}", "PASS ZF.TypeCardinal.Audit."+name+" |")
row("Safe roots and all eleven dependency guards", "PASS Prop87 proof roots ", "PASS semantic roots 7,", "PASS all eleven endpoints")
row("Invalid inferences and unused local axiom", "PASS Proposition 8.7 rejected ten", "PASS Proposition 8.7 scan rejected an unused local axiom")
row("Altered goal, admitted proof and forbidden choice", "PASS altered-conclusion rejected", "PASS admitted-proof rejected", "PASS NanoDa rejected Classical.choice")
row("Six rejections of the same damaged proof", "PASS six accepted the pinned export and six rejected")
row("Final input and export checks", "PASS Proposition 8.7 verification, five locks")
stages = ("INPUTS", "INSTALL", "CACHE", "CHECKS")
good = all(v for _,v in rows) and all(env.get(s)=="success" for s in stages)
print("# Proposition 8.7 verification\n")
print("**" + ("PASS" if good else "INCOMPLETE OR FAILED") + "**\n")
print("Commit `"+env.get("GITHUB_SHA","local")+"`\n")
if "GITHUB_RUN_ID" in env:
    print("[Workflow run](https://github.com/"+env["GITHUB_REPOSITORY"]+"/actions/runs/"+env["GITHUB_RUN_ID"]+")\n")
print("The cardinal computation concerns the common carrier of the concrete typed construction before Transfer. The Direct and ZFC certificates have their own workflows.\n")
print("| Check | Evidence |\n|---|---|")
for step in stages:
    print(f"| {step} | {env.get(step, 'unknown')} |")
for title,ok in rows:
    print(f"| {title} | {'PASS' if ok else 'missing'} |")
print("\n## Evidence\n\n```text")
for line in lines:
    if line.startswith(("Lean (","Build completed","PASS ","Excluded generated","Checking Prop87")) or line.endswith("  proof.ndjson"):
        print(line)
print("```\n\nThe two L5 checkers must both pass. The logs and controls/replay.json give separate results for each checker. Only propext, Classical.choice and Quot.sound are permitted in the proof export.")
if env.get("CHECKS") == "success" and not good:
    sys.exit("A required verification record is missing")
