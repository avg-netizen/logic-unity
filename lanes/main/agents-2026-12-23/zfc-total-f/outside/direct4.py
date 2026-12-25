# direct.py OUT JOBS PROJECT_SRC...   (run inside the sandbox) compiles all modules under the given source roots with plain `lean`,
# in the order of their imports, JOBS at a time. No Lake. Each root is ROOT or ROOT:MODULE_PREFIX_FILTER. Resumable.
import sys, os, re, subprocess, time, hashlib
out, jobs, roots = sys.argv[1], int(sys.argv[2]), sys.argv[3:]
P = ".lake/packages"; cwd = os.getcwd()
pk = [f"{cwd}/{P}/{p}/.lake/build/lib/lean" for p in "mathlib batteries aesop Qq proofwidgets importGraph LeanSearchClient plausible".split()]
src = {}
for r in roots:
    r, _, only = r.partition(":")
    for d, ds, fs in os.walk(r):
        ds[:] = [x for x in ds if not x.startswith(".") and not (d == "." and x == "Upper" and r == ".")]
        for f in fs:
            if f.endswith(".lean"):
                m = os.path.relpath(os.path.join(d, f), r)[:-5].replace("/", ".")
                if not only or m == only or m.startswith(only + "."): 
                    assert m not in src, m
                    src[m] = os.path.join(d, f)
deps = {}
for m, f in src.items():
    t = open(f, encoding="utf-8").read()
    deps[m] = {x for x in re.findall(r"^\s*(?:public )?(?:meta )?import (?:all )?([\w.']+)", t, re.M) if x in src}
def path(m, e): return f"{out}/{m.replace('.', '/')}{e}"
def key(m): return hashlib.sha256(open(src[m], "rb").read() + "".join(sorted(done[d] for d in deps[m])).encode()).hexdigest()
done, fail, run = {}, {}, {}
def rootof(f): return next(r.partition(":")[0] for r in roots if f.startswith(r.partition(":")[0] + "/"))
env = dict(os.environ, LEAN_PATH=":".join([out, os.environ["OURS"]]), LEAN_NUM_THREADS="2")
t0 = time.time(); new = 0
while True:
    for m in list(run):
        p, k, t, log = run[m]
        if p.poll() is not None:
            del run[m]; dt = time.time() - t
            if p.returncode == 0:
                open(path(m, ".key"), "w").write(k); done[m] = k; new += 1
                print(f"ok {m} {dt:.1f}s", flush=True)
            else: fail[m] = p.returncode; print(f"FAIL {m} {p.returncode} {dt:.1f}s", flush=True)
    ready = [m for m in src if m not in done and m not in fail and m not in run and all(d in done for d in deps[m])]
    skip = False
    for m in ready:
        k = key(m)
        if os.path.exists(path(m, ".key")) and open(path(m, ".key")).read() == k: done[m] = k; skip = True; continue
        if len(run) < jobs:
            os.makedirs(os.path.dirname(path(m, ".x")), exist_ok=True)
            log = open(path(m, ".log"), "w")
            run[m] = (subprocess.Popen(["/tc/bin/lean", "-R", f"{cwd}/{rootof(src[m])}", "-o", path(m, ".olean"), "-i", path(m, ".ilean"), src[m]], stdout=log, stderr=log, env=env), k, time.time(), log)
    if not run and not skip: break
    if not skip: time.sleep(0.05)
print(f"modules {len(src)}, done {len(done)}, new {new}, failed {len(fail)}, not reached {len(src)-len(done)-len(fail)}, {time.time()-t0:.0f} s", flush=True)
sys.exit(0 if len(done) == len(src) else 1)
