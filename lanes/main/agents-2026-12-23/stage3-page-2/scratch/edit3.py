p='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/stage-3/EXPOSITION.md'
s=open(p).read()
R=[
("representation, the five demands and agreement are provable in RCA₀","representation and the five demands are provable in RCA₀"),
(" This is closer to what one wants from an iteration, and harder.",""),
("The literature mostly uses the levels J_α[U], closed under the functions rudimentary in U. If","The literature mostly uses the levels J_α[U]. If"),
("It mentions neither θ nor a filter, and the points of the iterate along X are this order","The points of the iterate along X are this order, whatever θ is"),
("**This measures the notation, and it is low.** It says nothing about the measure or about well-founded iterates in section 1. The theorems on closed sets are weaker still (section 3).",
 "**This measures the notation, and it is low**; it says nothing about the measure or about well-founded iterates. The theorems on closed sets are weaker still (section 3)."),
]
for a,b in R:
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
open(p,'w').write(s); print(len(s.split()),len(s))
