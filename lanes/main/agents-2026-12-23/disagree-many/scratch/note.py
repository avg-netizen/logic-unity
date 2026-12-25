s=open('NOTE.md').read()
def r(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
r("""   The bound is only for families in which W_i and W_j, i < j, disagree on y_i, a set on which W_i also disagrees with V. For levels that disagree with each other on sets outside L[V] nothing is shown.
""","""   The bound is only for families with a linear order in which one set y_i ∈ L[V] serves against V and against all later W_j. For families in which the set depends on both i and j (inside L[V] or not) nothing is shown.
""")
r("Open: κ⁺ many if μ < κ⁺; the disagreement must then be on sets outside L[U].","Open: κ⁺ many if μ < κ⁺; then the set on which two levels disagree must depend on both of them.")
i=s.index("κ⁺ many if μ < κ⁺. A first question")
s=s[:i]+"""κ⁺ many if μ < κ⁺. [hand] By `first_common`, a small level that agrees with V on the common sets has V itself as its measure, so two such levels agree. So all but one class of the levels disagree with V on some z ∈ L[V], and since there are only κ many z, κ⁺ many levels would have to share one z.
So the first question is: **are there two small levels at κ, in disagreement, that both disagree with V on the same given set z?** The lists used here contain only sets of V, so the present method does not control z. The open question of `../agree-bound` (W of length ≥ μ that disagrees with V) is near to it.
"""
open('NOTE.md','w').write(s)
