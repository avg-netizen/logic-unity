p='scratch/new.md'; t=open(p).read()
R=[("open: least copies, MIXED-MINIMA, blocked row 11","least copies open: MIXED-MINIMA, blocked row 11"),
("- For one measure, the present patterns say nothing about the measure, and no proof is known that needs one of these calculi.","- For one measure, patterns on the points of the iterates say nothing about the measure, and no proof is known that needs one of these calculi."),
("*Second reader*: another session read the statements; so far always a session of the same model.","*Second reader*: another session read the statements, usually of the same model."),
("all three with a polynomial bound on the counted steps, for ε and most other bases","all three with a polynomial bound on the counted steps, for ε and each base without a row that begins with 0,1,2,3"),
("a canonical tape, a shortest one of its rank over the same base","a canonical tape, a shortest Mixed tape of its rank over the same base"),
("`nmv`: `mrp` with first point 0 and one named map S of the indices, for example ω·ξ, or β + ξ with β < ω^ω","`nmv`: `mrp` with first point 0 and one named map S of the indices, which moves the exponents of normal forms by a strictly increasing rule h and puts a fixed β < ω^ω in front, for example ω·ξ or β + ξ"),
("yes iff the rule of S is computable (`nmv_passes_iff`) | no: `Types` fails, and there is no representation theorem, because the patterns cannot say","yes iff h is computable (`nmv_passes_iff`) | not yet: `Types` fails, no representation theorem is proved, and the patterns cannot say"),
("For `rep S` with ω·ξ also, if the worlds are ω^(ω + Y). For β + ξ representation and recovery are derivable, while \"every closed tuple has a least copy\", for all β together, is equivalent to BΣ⁰₂, and one set that compares them to IΣ⁰₂.","For `rep S` with ω·ξ representation, occurrence, least copies, comparison and recovery are derivable, if the worlds are ω^(ω + Y). For β + ξ representation and recovery are, while two statements on all β together are equivalent to more: \"each closed tuple has a least copy\" to BΣ⁰₂, \"for each world one set compares all least copies\" to IΣ⁰₂."),
("two iterates along one θ (stage 3), and","two iterates along one θ, if they are well-founded (stage 3), and"),
("with further hypotheses (`short_to_measure`); for κ = κ′ it fails;","with further hypotheses (`short_to_measure`) [Lean], and by hand if U is normal at κ⁺ of L[U]; for κ = κ′ it can fail (`short_same_kappa`);"),
("- well-founded iterates are a hypothesis","- well-foundedness of the iterates is a hypothesis"),
]
for a,b in R:
    assert t.count(a)==1,a[:50]; t=t.replace(a,b)
open(p,'w').write(t)
