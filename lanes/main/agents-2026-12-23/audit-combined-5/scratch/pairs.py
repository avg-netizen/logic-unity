"""pairs.py: the corrections for ROADMAP.md; tests that each old text occurs exactly once. Changes nothing. With `md`: prints them for the note."""
import sys,os
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../../../ROADMAP.md')
P=[
("proved through least copies of the calculus with sums, not through closed sets; the names over a well-order are an initial segment of the ordinals with their own + and · (`ord_onto`, `ord_append`, `ord_mul`).",
 "proved through minimal copies of the calculus with sums and these products, not through closed sets; it is a program in principle only, since already for one variable its search bound has more than 10^150 digits; the names over a well-order are an initial segment of the ordinals with their own + and products by ω^(ω^j) (`ord_onto`, `ord_append`, `ord_mul`)."),
("But the bound for solutions, ω^(ω^(J+1)) if all j ≤ J, best possible (`pull_down`, `bound_sharp`), has a direct proof by normal forms, and solvability is decidable by Büchi's theorem, as quoted in arXiv 1803.01418, since these products are definable from + (`mul_def`) [Lean; the last step by hand;",
 "But the bound for minimal solutions, ω^(ω^(J+1)) if all j ≤ J, best possible for each J (`minSol_lt`, `bound_sharp`), has a direct proof by normal forms (`pull_down`), and solvability is decidable by Büchi's theorem, as quoted in arXiv 1803.01418, since these products are definable from + (`mul_def`); in the same way the list of minimal solutions is computable, so what the calculus adds is only that it is primitive recursive [Lean; the steps from Büchi's theorem by hand;"),
("With parameters of the form ω^(ω^ω·γ), γ ≠ 0, the minimal solutions are finitely many fixed normal forms in the parameters, listed by one program (`minP_iff`, `solsP_primrec`);",
 "With parameters α₀ < … < α_(n-1) of the form ω^(ω^ω·γ), γ ≠ 0, the minimal solutions are finitely many normal forms in the parameters, which depend only on n and the system and are listed by one program (`minP_iff`, `solsP_primrec`);"),
("with renamings it fails (`frl_shift_fails`).",
 "with renamings it fails as soon as there is a seed (`frl_shift_fails`)."),
("Without a sign for ω least copies fail, first at {0, 1, ω, κ, κ'} (`fro_not_least`), and the second score holds (`fro_front`).",
 "Without a sign for ω least copies fail in every world (`fro_not_least` with two seeds; without seeds in `audit-combined-5/scratch/Frl5.lean`), first at the pattern of {0, 1, ω, κ, κ'} (\"first\" by hand), and the second score holds (`fro_front`)."),
("new is only that a finite pattern can say that two seeds are different (`frl_never_apart`, `same_new`).",
 "new is only that a finite pattern can say that two letters have different seeds, or that a letter has a seed (`frl_never_apart`, `same_new`)."),
("**None of these levels says anything about the measure: the patterns see only the number of seeds**",
 "**None of these levels says anything about the measure: the patterns see at most the number of seeds (`sds_shows`), those of `frl` not even this**"),
]
s=open(R).read();ok=True
for i,(a,b) in enumerate(P,1):
    n=s.count(a);ok&=n==1
    if 'md' in sys.argv: print(f'{i}. Old: {a}\n   New: {b}\n')
    else: print(i,n)
print('' if 'md' in sys.argv else ('all once' if ok else 'NOT all once'))
