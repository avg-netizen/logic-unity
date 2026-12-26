"""Proposed texts (row-limit-sandbox). Default: checks that each old text occurs exactly once. --show prints them. --apply writes; for the main thread only."""
import sys
R='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/'
LOGTEXT="25 December 2026, row-limit-sandbox (lane D): hzyhhzy's theorem on Π¹ₙ-CA₀ joined to our library, n by n, in the sandbox (`RowCores.lean`, Lean 4.32.0-rc1; both outside projects compiled next to ours). `pto n` is the order type of our standard matrices with n+1 rows; it is at most the type of the core of Rₙ⁺ (n ≥ 1) and at most κ_{n+1}; `pto 2` is at most the supremum of the types of the C_k^∞. So step C of the main result on order 2 with addition is no longer a citation beside our Lean; by hand is only step B3. New theorem: Π¹₂-CA₀ does not derive that all orders C_k^∞ are well-founded, for any computable coding uniform in k and any arithmetical formula for it; the sentence is true. With true Σ¹₁ sentences added this stays by hand. The usual ordinal of Π¹ₙ-CA₀ is at most `pto n`: in Lean for any computable linear order on a computable set (`order_lt_pto`), the rest by reading."
T=[
('additive-text/TEXT.md','**cited**: a theorem of hzyhhzy, checked in Lean by its author, used in this direction only | 7 |',
 '**Lean**, together with an outside project: a theorem of hzyhhzy, compiled next to our library and joined to our matrices there; used in this direction only | 7 |'),
('additive-text/TEXT.md','So a reader who trusts Lean has two things to check: section 6, and the citation in section 7. In addition one must agree',
 'So a reader who trusts Lean has one proof to check: section 6. In addition one must agree'),
('additive-text/TEXT.md','So the ordinal there is at least the usual one [reading], and (C) holds for the usual one, which section 6 is about. No theorem of Kreisel is needed.',
 'So the ordinal there is at least the usual one, and (C) holds for the usual one, which section 6 is about. In Lean: a computable linear order on a computable set of numbers, given by any arithmetical formula, that Π¹ₙ-CA₀ proves well-founded is shorter than the ordinal there (`QiOutside.order_lt_pto`; N:row-limit-sandbox). That this covers the usual definition is by reading. No theorem of Kreisel is needed.'),
('additive-text/TEXT.md',"*The matrices there* are ours by a theorem in Lean up to Hunter's definition, and from there by reading the definitions and, for small matrices, by a program.",
 '*The matrices there* are ours, by a theorem in Lean (`QiOutside.pto_matrices`). For this both outside projects were compiled next to our library, in a separate place, with small changes in the proofs of a few files and none in statements or definitions. In that place Lean also checks the consequence that we need: the ordinal of Π¹ₙ-CA₀, as defined there, is at most the order type of the core of R_n⁺, for every n ≥ 1, and for n = 2 at most the supremum of the types of the C_k^∞ (`pto_le_core`, `pto_two_le_sup`).'),
('additive-text/TEXT.md','so T₂ cannot prove it, not even with true Σ¹₁ sentences added. Let W be this statement, "every C_k^∞ is well-ordered".',
 'so T₂ cannot prove it, not even with true Σ¹₁ sentences added. For T₂ itself this is in Lean, together with the outside project of section 7: for every computable coding of the orders C_k^∞, uniform in k, and every arithmetical formula for it, T₂ has no derivation (`QiOutside.not_derivable`; N:row-limit-sandbox). With Σ¹₁ sentences it is by hand. Let W be this statement, "every C_k^∞ is well-ordered".'),
('additive-text/TEXT.md','**Not in Lean:** section 6; everything that speaks of theories, except inside the outside project.',
 'Step C, and the unprovability of W in section 6, are in one file that needs the outside projects (`RowCores.lean`, theorems `QiOutside.pto_matrices`, `pto_le_core`, `pto_two_le_sup`, `not_derivable`, `order_lt_pto`); it is not part of our library.\n\n**Not in Lean:** section 6, except for that point.'),
('patterns-text/TEXT.md','Steps 2 to 4 are not in our Lean library.',
 'Steps 2 to 4 are not in our Lean library.\n\n**Each N by itself.** Steps 1 to 3 are one theorem that Lean checks from end to end, in a separate place where both outside projects are compiled next to our library [outside for step 3; N:row-limit-sandbox]: p_{N−1} is the order type of our standard matrices with N rows, so p_{N−1} ≤ κ_N, and for n ≥ 1 p_n ≤ the order type of the core of R_n⁺. For step 4 Lean has: every computable linear order on a computable set of numbers that Π¹ₙ-CA₀ proves well-founded, by whatever arithmetical formula it is given, is shorter than p_n. That the usual definition is covered by this is by reading.'),
('patterns-text/TEXT.md','| κ_N ≥ \\|Π¹_{N−1}-CA₀\\| for single N | none | citation, section 5 |',
 '| κ_N ≥ \\|Π¹_{N−1}-CA₀\\| for single N; core of R_n⁺ ≥ \\|Π¹ₙ-CA₀\\|, n ≥ 1 | `QiOutside.pto_le_value`, `pto_le_core`, `order_lt_pto` | Lean together with the outside project, section 5 |'),
('chains-reverse/NOTE.md',"| [hand], on [Lean], [outside], and Kreisel's theorem [source, second hand] |",
 "| for T itself in Lean, together with the outside project (`QiOutside.not_derivable`, `../row-limit-sandbox/NOTE.md`, section 2); with true Σ¹₁ sentences [hand], on [Lean], [outside], and Kreisel's theorem [source, second hand] |"),
]
bad=0; B={}
for f,a,b in T:
    B.setdefault(f,open(R+f).read())
    n=B[f].count(a)
    if n!=1: bad+=1; print('NOT ONCE',n,f,a[:60])
    B[f]=B[f].replace(a,b)
    if '--show' in sys.argv: print(f,'\nOLD',a,'\nNEW',b,'\n')
if '--show' in sys.argv: print(LOGTEXT)
print('checked',len(T),'bad',bad)
if '--apply' in sys.argv and not bad:
    for f in B: open(R+f,'w').write(B[f])
