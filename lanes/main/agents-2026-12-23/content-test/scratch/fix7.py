p='../NOTE.md'; s=open(p).read()
def r(a,b,n=1):
    global s
    assert s.count(a)==n,(s.count(a),a); s=s.replace(a,b)
r("[Lean] `mmp_news_ord`, `News.own` with [hand] least copies of order alone","[Lean] `mmp_own_ord`, `mmp_news_ord`")
r("| the same, `mrp_news` |","| [Lean] `mrp_own_ord`, `mrp_news` |")
r("(`mmp_news_ord`). Somebody","(`mmp_own_ord`, `mmp_news_ord`). Somebody")
import re
n=open('AxCtt.log').read().count('MainBenchCtt.'); jobs=re.search(r'\((\d+) jobs\)',open('build2.log').read()).group(1)
r("6939 jobs",jobs+" jobs"); r("88 declarations",str(n)+" declarations"); r("scratch/kernel.log","scratch/kernel2.log")
open(p,'w').write(s); print(n,jobs)
