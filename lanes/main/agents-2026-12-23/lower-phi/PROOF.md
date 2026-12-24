# lower-phi: from the canonical codes to the notations below Γ₀ and below φ(1,0,0,0) [hand]

M is any model of RCA₀. φ(a,b,c) is the ternary Veblen function over φ(0,0,c) = ω^c; φ(0,b,c) = φ_b(c).

## 1. Notations: one system for both bounds
x = 0, or x = `tv a b c r`, read φ(a,b,c) + r. [x] is the first term of x alone. The comparison cV is by recursion on x + y:
sums lexicographically, first terms first; for φ(a,b,c) against X = φ(a',b',c'):
* a < a': if b < X compare c with X; if b = X the answer is = for c = 0 and > for c ≠ 0; if b > X it is >.
* a = a', b < b': compare c with X. a = a', b = b': compare c with c'. The other cases are the mirror images.
Here b, c are sums and X stands for the sum [y]. These are the usual clauses; every call is at a smaller sum.
**Fixed points.** The clauses are exact also for terms like φ_a(b) with b = φ_a(b): the answer is then =. So the comparison needs no normal forms. Normal forms are needed only so that = is equality:
NF x: hereditarily, each of a, b, c is below [x], and the first term of r is not above [x]. The notations below Γ₀ are those with a = 0 everywhere (`Z1`).

## 2. The map
S(0) = 0, S(φ(a,b,c) + r) = (A, exponent 0) followed by S(r), with A = ⟨0; G(a), G(b); S(c)⟩ and G(x) = ⟨0; seed, seed; S(x)⟩.
**Lemma.** cC (S x) (S y) = cV x y for all x, y. By induction on x + y; no normal form.
(a) cE (G x) (G y) = cC (S x) (S y): same stage, same parts.
(b) The scan S3 of an expression with the sum S(z) against A(y): it is < for z = 0, otherwise the first atom of S(z) is compared with A(y), and "=" counts only if nothing follows. This is cC (S z) (S [y]), so cV z [y] by induction.
(c) cE (G z) (A(y)): the part p of G(z) is the seed, that of A(y) is a move, so seed < G(a') and the clause is S2; its first test, seed < A(y), holds; what remains is S3, that is (b).
(d) So the clauses for A(x), A(y) are those of cV: S2 is the case a < a', S3 the case b < b'. □
For NF x, S(x) is sorted with atoms printable at 0, so G(x) is printable; its source is legal with value G(x), as in lower-eps. So x ↦ src(G(x)) keeps the order, and no descent for codes gives no descent for the notations.
Linear order: irreflexive and transitive by the lemma; if cV x y is "=" for normal x, y then x = y by induction: if a < a', then "=" says c = X or b = X, but X = [x] and b, c < [x].

## 3. On ℕ
ev(φ(a,b,c) + r) = φ(ev a, ev b, ev c) + ev r.
(i) cV compares the values, for sums sorted by value: X = φ(a',b',c') with a < a' satisfies φ(a,b,X) = X for b < X and φ(a,X,0) = X; the cases follow by strict monotonicity in c. For normal forms sortedness by value follows by induction on x.
(ii) Values lie below φ(1,0,0,0), which is closed under φ(·,·,·) and +. With a = 0 everywhere they lie below Γ₀.
(iii) Each o < φ(1,0,0,0) has a normal notation: o = P + r, P = ω^(log o), r < o. P = φ(a,b,c) with a, b, c < P: let a+1 be the least number a₁ with P not in the range of φ(a₁,0,·) (limits are intersections, so it is a successor); then the least b+1 with P not in the range of φ(a,b+1,·); then P = φ(a,b,c) and c ≠ P. If b = P or a = P, then P would lie in the next range.
(iv) If o < Γ₀, then a = 0 throughout, since the values with a ≥ 1 are ≥ φ(1,0,0) = Γ₀.
So the order types are φ(1,0,0,0) and Γ₀.

## 4. Estimate before Lean
In the model 170 lines, on ℕ 230, sentences 110: about 510 for both bounds (my earlier estimate for both was 800).
