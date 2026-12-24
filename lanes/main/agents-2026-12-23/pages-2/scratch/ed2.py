import sys
def go(P,E,add):
    t=open(P).read()
    for a,b in E:
        n=t.count(a)
        if n!=1: sys.exit(f"{P} {n}x: {a[:80]}")
        t=t.replace(a,b)
    t=t.rstrip()+"\n"+add
    if "w" in sys.argv and (P.split("/")[-2] in sys.argv): open(P,"w").write(t)
    print("ok",P)
RULES='''**Ranks.** Let P be a valid tape and t its last row, with step l. Two operations are needed.

- *Copying.* Let a < b be the entries of t at the places l+2 and l+1 from the end (the last entry has place 1). If a = 0, the last row cannot be copied. Otherwise t is removed, and copies of the rows a, a+1, …, b−1 are appended, with their steps. In a copy an entry x ≥ a is moved up by d − a, where d is the last entry but one of t; an entry smaller than the first entry of t stays; any other x must occur in t and becomes the entry of t that stands l places after x. If it does not occur in t, the last row cannot be copied.
- *Completing* a row i of odd length 2l+1 > 3. Let p be the entry before its middle entry. Start with the middle entry, and go from a number x to the third entry from the end of row x, until a number ≤ p is reached. Let t₁ < … < t_u be the numbers met strictly between; if there are none, nothing changes. Write row i as A, M, i, i+1 with l entries in A. It is replaced by the rows A, t₁, …, t_r, M, i, …, i+r with step l+r, for r = 1, …, u, and then the row A, t₁, …, t_u, M, i, …, i+u+1 with step l+u. In all later rows the entries above i are moved up by u.

The first rule that applies gives the rank:

1. A tape with two rows has rank 0.
2. If the last row cannot be copied, the rank is that of P without the last row.
3. If the last row begins with 0,1,2 and has five entries, the rank is that of P without the last row, plus 1.
4. If the last row begins with 0,1,2 and has six entries and step 3, let a be its fourth entry; remove the row, and m times append the row (a, n+1, n+2), where n is the present number of rows, and copy; the rank is the supremum over m ≥ 1 of the ranks of these tapes, which must all have one.
5. Otherwise copy, then complete all rows of odd length greater than 3, from the last such row to the first (rows inserted on the way are left as they are), and take the rank of the result.

These definitions, word by word in Lean, are proved equal to those of the library on valid tapes [`Plain.plainRank_iff`]. A tape has at most one rank [`hasRankRaw_unique`].

*Example* (the tapes were computed with the definitions in Lean, `Ex.lean` in `lanes/main/agents-2026-12-23/pages-2/scratch/`). Write S for the tape `(0,1,2)(0,1,2,3)(0,1,2,3,4)`, the *stem* of section 2. By the rules 3 and 1 it has rank 1. Take P = S `(0,1,2,3,4,5)/3`. Rule 4 applies, with a = 3:

| m | tape | rank, by the rules 3 and 1 |
|---|---|---|
| 1 | S `(0,1,2,4,5)` | 2 |
| 2 | S `(0,1,2,4,5)(0,1,2,5,6)(0,1,2,6,7)` | 4 |
| 3 | S `(0,1,2,4,5)(0,1,2,5,6)` … `(0,1,2,10,11)`, ten rows | 8 |

For m = 1 the row `(3,4,5)` is appended, and copying replaces it by a copy of row 3. Each further round doubles the number of rows after the second. So P has rank ω [`omega_pointer_rank`]. *For rule 5* take S `(2,3,4,5)`. Copying turns row 3 into the new row 4, `(0,1,3,4,5)`. Completing it inserts 2, and gives S `(0,1,2,3,4,5)/3 (0,1,2,3,4,5,6)`.
'''
MOVE='''
*Example, over the base ε.* The term *move s s () ()*, with s the seed, no kᵢ and the empty word, has a tape of 24 rows: the eight rows of the seed, and then

    (3,4,9,10)(0,1,2,9,10,11)/3(3,4,9,11,12)(0,1,2,9,12,13)/3(3,4,9,11,13,14)/3(0,1,2,9,14,15)/3
    (0,1,2,13,15,16)/3(13,15,16,17)(13,15,16,17,18)(16,17,18,19)(0,1,2,17,19,20)/3
    (0,1,2,11,20,21)/3(11,20,21,22)(11,20,21,22,23)(21,22,23,24)(0,1,2,22,24,25)/3

*(computed, `Ex.lean`)*. Both p and q have rank C, and the empty word gives a = 0. So the rank is the first value above C of the Veblen function over ε that has the coefficient C at place C [`move_eq`].

A term is *legal* if'''
SRC_M='''
## Sources

The data are taken from the papers named or from lists of references in papers that the project has as text; they were not looked up again.

- R. Qi, *Notes on Laver tables*, arXiv 2501.06733.
- R. Laver, *The left distributive law and the freeness of an algebra of elementary embeddings*, Adv. Math. 91 (1992), 209–231; *On the algebra of elementary embeddings of a rank into itself*, Adv. Math. 110 (1995), 334–346.
- R. Dougherty and T. Jech, *Finite left-distributive algebras and embedding algebras*, Adv. Math. 130 (1997), 201–241; arXiv math/9209202.
- T. J. Carlson, *Patterns of resemblance of order 2*, Ann. Pure Appl. Logic 158 (2009), 90–124. *Ranked β-calculi I: Framework*: a draft, cited so by Wilken (2021).
- G. Wilken, *Pure patterns of order 2*, Ann. Pure Appl. Logic 169 (2018), 54–82, arXiv 1608.08421; *Pure Σ₂-elementarity beyond the core*, Ann. Pure Appl. Logic 172 (2021), 1–93, arXiv 1710.01870.
- J. B. Kruskal, *Well-quasi-ordering, the tree theorem, and Vazsonyi's conjecture*, Trans. Amer. Math. Soc. 95 (1960), 210–225.
- G. Buriola and A. Weiermann, *Ordinal analysis of well-ordering principles, well quasi-orders closure properties, and Σₙ-collection schema*, arXiv 2511.11196v2.
- S. G. Simpson, *Subsystems of second order arithmetic*, 2nd edition, Cambridge University Press, 2009.
- VEBLEN
- SCHUTTE

To be looked up: the title of Dougherty's paper arXiv math/9503204 (section 4); which paper of Buchholz has the notation meant in section 2.
'''
MIX=[
("**Ranks.** Rules on finite tables produce from a valid tape nothing, or one other tape, or a sequence of tapes P₀, P₁, … ; accordingly the rank is 0, or the rank of the other tape or one more, or the supremum of the ranks of the Pₙ. The five rules are in `lanes/main/cross-root/EXPOSITION.md`, section 1; the definition there is proved equal to the one of the library on valid tapes [`Plain.plainRank_iff`]. A tape has at most one rank [`hasRankRaw_unique`].\n",RULES),
("\nA term is *legal* if",MOVE),
]
SRC_T='''
## Sources

The data are taken from the papers named or from lists of references in papers that the project has as text; they were not looked up again.

- R. Laver, *The left distributive law and the freeness of an algebra of elementary embeddings*, Adv. Math. 91 (1992), 209–231; *On the algebra of elementary embeddings of a rank into itself*, Adv. Math. 110 (1995), 334–346.
- R. Dougherty, *Critical points in an algebra of elementary embeddings*, Ann. Pure Appl. Logic 65 (1993), 211–241.
- R. Dougherty and T. Jech, *Finite left-distributive algebras and embedding algebras*, Adv. Math. 130 (1997), 201–241; arXiv math/9209202.
- R. Qi, *Notes on Laver tables*, arXiv 2501.06733.
- J.-Y. Girard, *Π¹₂-logic, Part 1: Dilators*, Ann. Math. Logic 21 (1981), 75–219.
- T. J. Carlson, *Elementary patterns of resemblance*, Ann. Pure Appl. Logic 108 (2001), 19–77; *Patterns of resemblance of order 2*, Ann. Pure Appl. Logic 158 (2009), 90–124.
- G. Wilken, *Pure patterns of order 2*, Ann. Pure Appl. Logic 169 (2018), 54–82, arXiv 1608.08421.

To be looked up: a source for ptykes, and one for idempotent ultrafilters.
'''
TR=[
("Laver's function F counts critical points; F(0), …, F(3) are 0, 1, 2, 4 *(known)*,",
 "Laver's function F counts critical points: F(n) is the number of critical points of words in j that lie below that of uₙ, where u₀ = j and uₙ₊₁ = j·uₙ. F(0), …, F(3) are 0, 1, 2, 4 *(known)*,"),
("`lanes/main/agents-2026-12-23/audit-combined-2/scratch/laver2.c`)*.",
 "`lanes/main/agents-2026-12-23/audit-combined-2/scratch/laver2.c`; Dougherty's bound is far larger, F(4) > Ack(9, Ack(8, Ack(8, 254))) with the Ackermann function Ack, as quoted in the introduction of Qi's paper)*."),
("**Positions.** Let u₀ = j and uᵢ₊₁ = j·uᵢ, and let κᵢ be the critical point of uᵢ.",
 "**Positions.** Let κᵢ be the critical point of uᵢ; so its number is F(i)."),
("The profile of an ultrafilter is the limit of the products of its lists in the inverse limit of the tables.\n",
 """The profile of an ultrafilter is the limit of the products of its lists in the inverse limit of the tables.

*How two critical names are compared.* To add a place a to the term (n; F), let i be the number of elements of F below a. The result is (uᵢ(n); F ∪ {a}), where uᵢ(n) is the critical point to which uᵢ sends n [`Limit.add`]. To compare two terms, add to each the places of the other, and compare the two numbers [`Limit.Less`]; if they are equal, the two terms are the same name. Let a be a position in F, and let i be the number of elements of F below a. Then a is in the support if and only if uᵢ and uᵢ₊₁ send n to different points [`Limit.active`].
"""),
]
go("lanes/main/mixed/EXPOSITION.md",MIX,SRC_M.replace("- VEBLEN\n","- O. Veblen, *Continuous increasing functions of finite and transfinite ordinals*, Trans. Amer. Math. Soc. 9 (1908), 280–292.\n").replace("- SCHUTTE\n","- K. Schütte, *Kennzeichnung von Ordnungszahlen durch rekursiv erklärte Funktionen*, Math. Ann. (1954), 15–32.\n"))
go("lanes/main/track-a/EXPOSITION.md",TR,SRC_T)
