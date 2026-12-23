f='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/cross-root/EXPOSITION.md'
s=open(f).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:80]); s=s.replace(a,b)
r("The functions g_x lie between two of mathlib's with near indices [`fast_between`]. For mathlib's g′_x","For mathlib's g′_x")
r("- g′_ω(2^(n+1) − 2) ≤ g_ω(n) for n ≥ 1","- so for x ≥ ω the function g_x lies between two uses of g′_x: g′_x(n+1) ≤ g_x(n) + 1 and g_x(n) < g′_x(2^(n+1)) [`fast_between`];\n- g′_ω(2^(n+1) − 2) ≤ g_ω(n) for n ≥ 1")
r("change of the argument is needed in the second line.","change of the argument is needed.")
i=s.index("```\nS (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (3,5,6,7)(3,5,6,7,8)      (7 rows)"); j=s.index("```\n",i+4)+4
blk=s[i:j]; s=s[:i]+s[j:].lstrip("\n")
blk=blk.replace("the one with 6 rows above","the 6 rows of e_0 in section 2").replace("the tape of C above ","the 8 rows of C     ")
k=s.index("The following tapes are outside the class [`half_not_class`"); s=s[:k]+"Two tapes with their shortest tapes in the class:\n\n"+blk+"\n"+s[k:]
r(" No longer tape that begins with this one is in `OrdA` either [`four_out`, `four_stay`]. Appendix D has counts up to six rows."," Appendix D has more, and counts up to six rows.")
open(f,'w').write(s)
