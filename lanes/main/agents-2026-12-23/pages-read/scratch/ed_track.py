import sys
P="lanes/main/track-a/EXPOSITION.md"; t=open(P).read()
E=[
("State of 23 December 2026.","State of 24 December 2026."),
("One file prints the type and the axioms of every name in brackets: `lanes/main/agents-2026-12-23/tower-orders/scratch/page/Names.lean`.",
 "Two files print the type and the axioms of every name in brackets: `Names.lean` in `lanes/main/agents-2026-12-23/tower-orders/scratch/page/`, and for the names added later `PageA.lean` in `lanes/main/agents-2026-12-23/pages-read/scratch/`."),
("Names with a star are in `Extra.lean` beside it: the numbers in the examples, and three small theorems of audit 19.",
 "Names with a star are in `Extra.lean` beside the first: the numbers in the examples, and three small theorems. The sentences were compared with the statements in Lean by two sessions that did not write them (`audit-combined-2` and `pages-read` in `lanes/main/agents-2026-12-23/`), both of one language model; no outside reader has gone through the page."),
("where w is a word with critical point n [`point_eq`].","where w is any word with critical point n [`point_eq`, `index_app`]."),
("So κ₀, κ₁, κ₂, κ₃ are the numbers 0, 1, 2, 4. The word uᵢ fixes κₖ for k < i and sends κₖ to κₖ₊₁ for k ≥ i [`slot_kappa`].",
 "The word uᵢ fixes κₖ for k < i and sends κₖ to κₖ₊₁ for k ≥ i [`slot_kappa`]. So, by the example, κ₀, κ₁, κ₂, κ₃ are the numbers 0, 1, 2, 4."),
("and the support is a theorem (audit 19).","and the support is a theorem."),
("The critical points of any embedding algebra that satisfies Laver's laws, acting on a well-order, give the same family [`movers_same`].",
 "Take any algebra of nontrivial embeddings of a well-order, with application and composition, that satisfies Laver's laws, and one element j of it. The critical points of the words in this j give the same family [`movers_same`]."),
("A pattern with a chosen point names an ordinal below C; two names are equal if they name the same ordinal.",
 "A pattern with a chosen point names an ordinal below C, and each such ordinal has a name; two names are equal if they name the same ordinal."),
("and if so finds the diagram [`locate_iff`].","and if so finds the diagram [`locate_iff`, `locate_some`]."),
("The points behind a mark move with it. The ordinal x and the marks","The points behind a mark move with it [`rising_act`, `go_at`]. The ordinal x and the marks"),
]
for a,b in E:
    n=t.count(a)
    if n!=1: sys.exit(f"{n}x: {a[:70]}")
    t=t.replace(a,b)
if "w" in sys.argv: open(P,"w").write(t)
print("ok")
