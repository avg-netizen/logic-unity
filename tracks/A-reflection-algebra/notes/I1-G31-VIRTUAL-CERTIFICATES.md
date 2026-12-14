# G31: bounded virtual reflection and the critical-orbit test

Status: set-theoretic proofs on paper, not Lean formalizations of forcing or
virtual embeddings. The conclusion about forests concerns certificates, not
a new determination of their ranks. The general and Named realization
questions remain open.

## 1. Two repairs to G30

A tree of arbitrary finite partial elementary maps does not, without an
exhaustive domain enumeration, test for a total map: a branch can simply
omit points. Gitman–Schindler's [Lemma 3.1][GS] uses a tree **after**
collapsing the domain, with pinned values and the stipulated critical
point. Do not use the unenumerated tree's ground-model ill-foundedness
as the defining formula. Also, the original pointer proof tries to use
the formula for a fact ending at c *in* V_(c+1). Its objects include
the whole target V_(c+1), which is not an element of that structure.

Here is a bounded replacement. Let Ω be the nonzero limits of limit
ordinals below λ. If d<c are in Ω, then d+ω<c. For a strictly increasing
list x_0,...,x_n=c and 0<l≤n, put e=x_(n−l). A fact is the virtual
existence of an elementary K between the **ground-model** sets
   V_(e+1) → V_(c+1)                         if l=1,
   V_(e+ω) → V_(c+ω)                         if l≥2,
with critical point x_0 and K(x_i)=x_(i+l) for all i≤n−l. Every other
list/step is false. In particular K(e)=c.

**Bounded coding lemma.** For A=V_α, B=V_β, α≤β, and fixed critical-point
and finite-ordinal pins, virtual existence of an elementary map A→B has
a uniform first-order code absolute between V and every limit-rank
V_δ with β<δ (and δ>ω). To see this, take the regular-open completion
of the finite-function collapse of A to countable. Ask for a nonzero
Boolean condition b and a Boolean matrix (b_uv : u∈A, v∈B). Below b,
each u has one value: the join of its row includes b and distinct cells
of a row are disjoint below b. Require b≤b_uv at pinned images, including
all ordinals strictly below the prescribed critical point. For every
first-order formula code and pair of finite assignments of matching
length, if the two ground satisfaction tables disagree then b met with
the finitely many corresponding matrix entries is zero. Equality is
included among the formula codes, so injectivity is automatic. This is
equivalent to b forcing a total elementary graph, by the Boolean-valued
interpretation, and to virtual existence by [Lemma 3.1][GS]. If an
embedding exists in the collapse extension, the Boolean values of its
graph name restricted below a condition forcing the requirements give
the matrix in V.

For the bound, use functions/tuples as sets of ordered pairs (not
iterated nested pairs of unbounded length), and natural-number syntax.
The rank-hierarchy sequences, finite assignments, satisfaction
tables, collapse poset, its subsets, regular-open algebra, its subsets
and the graph of the Boolean matrix are all in V_(β+N) for some uniform
finite N. All defining tests quantify over these fixed sets or their
fixed finite iterates of powerset. In a transitive limit V_δ containing
them these tests have the same witnesses and values. In particular
low-step facts ending at d are absolute in V_(d+ω), and **both**
kinds ending at d<c in Ω are absolute in V_(c+1). This does not
postulate a truth predicate for the ambient V_δ itself.

## 2. The three certificate axioms

* **Downward reflection.** For F finite below c, make a tuple of its
  increasing elements. The target structure can assert that a tuple
  below c realizes the order, membership in Ω, fixed ordinal values
  below x_0, the pinned values x_(i+l), and every positive fact with all
  entries in F. There are finitely many such facts since their lists
  are strictly increasing and 0<l≤n. The tuple F is a witness. The
  actual parameters are images under K of e, the fixed ordinals, and
  the finitely many x_i corresponding to pinned values. Reflect the
  existential by elementarity, then use the coding lemma in the source
  for the resulting facts with top <e. The finite inverse assignment
  extends arbitrarily outside F.
* **Single-point interpolation.** An odd suitable fact has l≥2, so
  its witness is padded. If t lies in the left gap, y=K(t) is in the
  right gap, belongs to Ω and gives the final odd fact using the same
  K. The even intermediate fact uses K restricted to V_(t+ω), mapping
  into V_(y+ω). Both rank segments are definable in the corresponding
  padded structures since t<e, y<c and all four ordinals belong to Ω.
  This proves the single-point axiom and hence its iteration.
* **Pointer.** The six-entry step-three witness maps (x0,x1,x2) to
  (a,b,c). The **low-step** formula for the input triple ending at x2<a
  is correct in V_(a+ω). After transfer, the same low-step formula
  ending at c is correct in V_(c+ω), which has room for its codes.
  This proves the pointer, without a derived extender or the
  unavailable unpadded target truth predicate.

A single uniform pad on all steps would not justify the last bullet:
the transferred formula would then ask for codes of the full padded
target. The two levels and the spacing of Ω are deliberate.

## 3. What an ordinary virtual self-embedding realizes

Assume j:V_λ^V→V_λ^V in a set-forcing extension and put
κ_i=j^i(crit(j)). These ordinals belong to Ω: the first moved ordinal
cannot be a successor or the next limit above a smaller fixed ordinal,
and membership in Ω propagates by elementarity. Each κ_i+ω is below a
later member of the sequence. Restricting ordinary j^d proves the low
triple [κ_0,κ_d,κ_(2d)] for d>0. The bounded coding lemma in V_λ and
elementarity of j^a give [κ_a,κ_(a+d),κ_(a+2d)] for every finite a.
No application j^+(j) is used.

Give each depth-first forest node j a critical index n_j. Increase the
index at a root (no Clean active fact is required there); at a nonroot
with parent p<j choose n_(j+1)=2n_j−n_p. Start after three smaller
points. This makes the required [κ_(n_p),κ_(n_j),κ_(n_(j+1))] a fact
and makes the whole assignment strictly increasing. It certifies every
forest in the **CleanRows** interface, including the two leaves at
κ_0,κ_1,κ_2,κ_4 (shift this quartet above the three base points if using
only orbit points). This is not an every-row certificate for forests.

The same **common orbit, equal-index-jump per row** ansatz cannot
certify either Named pattern in the every-row interface. The step-one
base rows force n_0,n_1,n_2,n_3 to form an arithmetic progression of
positive difference d. The step-two root [0,1,2,3,4] and fourth row
[0,1,2,3,4,5] force n_4=n_0+4d and n_5=n_0+5d. In p_init the next
row [0,1,2,3,5,6]/3 demands n_3−n_0=n_5−n_1, i.e. 3d=4d.
In p_BO the root [0,1,2,5,6]/2 demands
n_2−n_0=n_5−n_1, i.e. 2d=4d. The obstruction concerns only the
common-orbit construction; different virtual embeddings may realize
these rows. It is not a counterexample to rank existence.

## 4. Remaining wall

Qi's [Notes on Laver Tables][Qi] uses realizations from the algebra
generated by an actual rank-into-rank embedding. Ordinary composition
and first-order transport solve the Clean forest triples above but
do not supply the nonuniform critical-index jumps of the Named rows.
The formula for Laver application uses j on graphs of restrictions
of another map, and those graphs need not be in the ground V_λ
on which a virtual j acts. One needs a *different* finite realization
or a bounded operation on codes that produces the necessary new
facts; treating external graphs as elements of the ground structure
does not supply it. General I-1 and a pure-ZFC system remain open.

[GS]: https://victoriagitman.github.io/files/virtualLargeCardinalsEdited.pdf
[Qi]: https://arxiv.org/abs/2501.06733
