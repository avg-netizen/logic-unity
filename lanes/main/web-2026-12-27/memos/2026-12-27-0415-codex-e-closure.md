# E closure | Subtracting the previous limit of walls

27 December 2026 • Codex via DeskConnect • logic-unity, OPEN-TARGETS §4

**Status.** Partial result on Ordinal.{0}. The equality S_E = C_E remains open. The companion file `CodexEClosureAbsorption.lean` proves the main bound in §§1–3 and the guard equivalence below. Sections 4–7 and the separate linked-target addendum are hand arguments for review. None of the Lean conclusions relies on those arguments.

**Verification.** The project launcher checked the standalone source against the project build on 27 December 2026, exit 0. The six axiom audits returned only `propext`, `Classical.choice` and `Quot.sound`. In the namespace `LogicUnity.CrossRepo.CodexEClosure`, see `Base.offset` for the row equivalence on the upper interval, `glue_pos` for restoring mixed rows, `Base.down_guard` and `Base.up_guard` for the transfers, and `gap_absorbs` and `gap_lower_bound` for the least failure. The mixed-row discussion below explains the proof. The Lean statement of `Base.offset` itself concerns rows wholly on the upper interval.

**Guard equivalence.** At the least failure, for every t ≤ m, G(m,L+t) ↔ G(m,t). The reverse implication is the lifting argument of §3. For the forward implication the only case requiring work is L < t < m. A missing guard gives a bounded positive map lowering t on any finite offset test, by `unguarded_bounded`. Reset 0 and restore the lower part by the identity. As L+m = m, this contradicts any guard at L+t. See `Base.guard_period` for the statement with general hypotheses.

**Result.** At the least self-guarded point m that is not a strong wall, let L be the start of the final interval without a strong wall through m, and let y be the first point not guarded through m. Then

    L + m = m,    L + y = y,    L·ω ≤ y < m < S_E.

In particular a gap cannot have a least such m within any finite number of copies of L. The longer induction aims to replace L·ω by L·ω^(ι+1), where ι indexes the blocks of the original structure before L. The argument does not identify ι with L.

## 1. Setup

Use E(X → Y) for a row of JointPins. Entries increase strictly in each list and Xᵢ ≤ Yᵢ. Write b,c for the last entries (left and right roofs), and call the other pairs proper. A response on any finite test below c is strictly increasing, takes values below b, fixes tested points below X₀, sends each tested proper Yᵢ to Xᵢ and preserves all E rows supported on the test. A positive map has just strict increase and row preservation. Write R(a,b) for the one-entry row (Reach), and G(m,t) for Guard m t. Thus some finite test in [0,m] containing t forces every positive map on it to have f(t) ≥ t. A strong wall m has G(m,t) for every t ≤ m.

Assume S_E < C_E. Use JointPinsClosureSelfGuardedWalls.first_self_guarded_non_strongWall_desert. We get 0 < L = ω^γ < y < m < S_E. Strong walls are cofinal below L. At every point below m, being self-guarded, being a wall and being a strong wall are equivalent. We have G(m,m), R(L,m), ¬R(L,m+1), ¬G(m,y), and G(m,t) for every t < y. In particular G(m,L). The latter also follows from JointPinsClosureWallLimit.guard_of_first_unreached.

Two conventions are used below.

* A wall w splits every row with c > w. Then b > w and every proper source ≤ w is fixed. A positive map on a test containing w and its guard can be replaced by the identity through w. Strict increase puts the remaining images above w. For mixed rows use Wall.exchange on the image, retaining the upper pairs and restoring the original lower prefix. For rows wholly below or at w use the original row. This replacement also works in a response when c > w, because the split property leaves the required low pins fixed. In particular one can reset 0 to 0. Tests may be enlarged by finitely many entries in the allowed domain.
* A proper pair s < t in a row of right roof c yields E([0,s,c] → [0,t,c]). Indeed s > 0 by the wall at 0. Keep that pair, require 0 as marker (test it and use the original fixed prefix or the fixed first pin at 0), and allow the larger left roof c. With a fixed first entry and positive width one may also decrease the right roof or increase the left roof while retaining shape, by restricting the tests or relaxing the bound.

## 2. Subtraction lemma

Let A > 0 have walls cofinal below it and R(A,M). For A ≤ c ≤ M every row of right roof c satisfies b ≥ A and all proper sources below A are fixed. This follows by splitting at cofinally many walls. Call the pairs starting at or above A upper pairs, including the roof. The following is an exact test for such rows, assuming shape and the preceding split conditions.

1. With just one upper pair, a nonempty lower prefix suffices. The same holds with no lower prefix if b = A. Use R(A,c) and its responses fixing all points below A.
2. Otherwise take the upper pairs, subtract A on the left (write z = A+r), and, if a lower prefix was present and the first upper source is strictly above A, prepend the fixed pair 0 → 0. The original row holds exactly when this resulting ordinary E row holds.

Here and below a row without a lower prefix of width zero with b > A uses rule 2. A proper source A is always fixed. In fact for an alleged target t > A test A and t. Its images would satisfy f(A) < f(t) = A and R(f(A),A), impossible by a wall between f(A) and A. The same argument gives f(A) ≥ A whenever a tested u ≥ A has f(u) ≥ A, by R(A,u). This uses u ≤ M.

**Proof by induction on the right offset v, where c = A+v.** At v = 0 only the first rule is needed. For the forward direction translate a finite offset test, including 0, by A. If the first original source exceeds A then A is fixed. Otherwise, in rule 2 there is an upper proper pair. Include its target to force f(A) ≥ A as just proved. Subtract A from all upper images. These images are below the left offset and strictly increasing.

To check positivity on the offsets, translate any supported ordinary E row up, apply the original response and read the image back by induction. Both the test row and the image have right offsets < v. The one exception in reading back, a one-entry row starting at offset 0, causes no loss. In the ordinary input that row is reflexive by the wall at 0. If the input starts at a positive offset, the image does too, since the test includes 0. Reset the image of offset 0 to 0 by the wall at 0. This supplies any new bottom marker and preserves all required pins. If the first offset source is positive and there is no marker, all required smaller offsets were already fixed by the original response.

Conversely, take the upper offsets of a finite test, include 0 when v > 0, and take an ordinary response fixing 0. Restore the lower part by the identity and use A+f(r) at A+r. Every proper source at offset 0 is fixed, so resetting 0 was legal. The bound, pins and fixed initial segment follow immediately. For positivity, rows wholly below A are unchanged. For each remaining row read its upper pairs by induction. The ordinary response preserves the resulting row, including any extra 0. The image has the same prefix convention, since 0 is fixed and positive offsets stay positive. Restore by induction. Rows with just the automatic upper pair in rule 1 stay automatic. This proves the lemma.

## 3. Guards and absorption

Let M = A+T in §2.

* G(M,M) implies G(T,T). Include A in the original guard and keep its upper offsets. If a positive map on these offsets lowers T, reset 0. All its values are then ≤ T. Restoring with the identity below A gives a positive map lowering M by the same row check as in §2.
* If G(M,A) and ¬R(A,M+1), then G(T,t) implies G(M,A+t). Take the translated test, add A and M and a witness for G(M,A). If a positive map lowers A+t then A ≤ f(A) ≤ M. From R(A,f(A)) and R(f(A),f(M)) we get f(M) ≤ M by terminality. Thus subtraction applies to every image. Translate ordinary test rows up and read their images back as above. This gives a positive map lowering t, impossible. The upper bound on f(M) matters because the row lemma only goes through M.

Apply this with A = L, M = m. If T = m−L < m, then T is self-guarded and hence a strong wall by minimality of m. Lifting its guard at y−L contradicts ¬G(m,y). Therefore T = m, since ordinal left subtraction never increases the argument. Now if y−L < y, G(m,y−L) lifts to the same contradiction. Hence L+m = m and L+y = y. Induction on n gives L·n ≤ y for every natural n and taking the supremum gives L·ω ≤ y.

## 4. Longer induction (proposal for independent checking)

The difficulty with repeating §2 at L·ω is the appearance of additional proper pins. The following argument keeps an explicit list of them. All bounds and statements in §§4–6 are conditional on the least failure in §1.

Partition [1,L) into intervals [qᵢ,dᵢ]. Start q₁ = 1. For qᵢ < L use the first wall dᵢ ≥ qᵢ+1, set qᵢ₊₁ = dᵢ+1, and take suprema at limits. Stop at the first ι with qι = L and use dι = m as a cap only. Indeed L is a limit, every step before L stays below it by cofinality, and the strictly increasing continuous enumeration must reach L. The index ι is a limit ≥ ω. A successor start is a wall by wall_succ and has dᵢ = qᵢ+1. A limit start has walls cofinal below it. It reaches its successor by sending the start above the finitely many tested lower points but still below the start. For this last assertion split at a wall above all those lower points. Every row using the start as right roof has the same left roof, by the split, and all lower pairs fixed.

At a limit start qᵢ < L, the last reach from qᵢ is dᵢ. Indeed a wall bounds the reach, and at a limit of reachable roofs every finite test fits below an earlier roof. Thus the first failure is a successor. By guard_of_first_unreached the preceding point is self-guarded, so it is a wall by minimality of m. No earlier wall can be crossed. For i = ι use §1. We never assert R(qᵢ,dᵢ) for a successor start.

Put Kα = L·ω^α, for 0 ≤ α ≤ ι. The induction statements at K = Kα are as follows.

1. K ≤ y, R(K,m), every proper source below K is fixed at right roofs in [K,m], and for b < K with any fixed lower prefix (possibly empty), truth is constant as the right roof varies in [K,m].
2. For b ≥ K use the test of §2 with A = K, except for the following additional rows. For each 1 ≤ i ≤ α, allow a sole proper upper pair

       s → K+qᵢ,    K ≤ s < K+qᵢ,    c = K+qᵢ+1,    s < b ≤ c.

   All lower pairs are fixed. If s > K a nonempty lower prefix is required. Of course c ≤ m is required. Call this extra possibility the marker at i. Its shortest form is E([K,K+1] → [K+qᵢ,K+qᵢ+1]).
3. G(m,K), and G(m,t) implies G(m,K+t) for t ≤ m. Also K+m = m and K+y = y, so K·ω ≤ y.

At α = 0 these are §§1–3. Fix α > 0 and suppose the statements established below it. Then K ≤ y follows by the preceding Kβ·ω bounds and continuity. Every point below K is guarded through m because every point below y is.

### Stripping smaller summands

By division by L and Cantor normal form each p < K is a finite sum of Kβ's with nonincreasing β < α, followed by a remainder r < L. For every such summand B, B+c = c when c ≥ K. Every earlier exceptional roof B+qⱼ+1 is strictly below K, since j ≤ β < ι and B+L < B·ω.

Project any movement of a proper source p < K to the row with bottom 0 and common roof c as in §1. Strip the leading summand B using the ordinary rule at B. While p > B the fixed marker 0 remains, both moving entries lose B and c is unchanged. At p = B a movement would move the ordinary 0. At p < L split at a wall. Thus all such proper pairs are fixed. For a lower left roof p < K with fixed lower prefix the same stripping gives constancy in c. A sole upper pair with a lower prefix is automatic at that step. Otherwise the translated prefix is independent of c. At remainder < L the split at earlier walls prevents a lower left roof. With empty prefix, R(p,c) holds precisely for nonempty sums with remainder zero, by the automatic case when the last summand is reached. Call such p roots. They are cofinal below K. Now R(K,m) follows by choosing a root above the tested points below K and using its reach to m.

At a root p with last summand Kβ the rule on [p,m] is exactly the rule at rank β, with origin p. To see this, strip all summands except the last. The first p-upper source is strictly above each origin being stripped. With two or more p-upper pairs, a lower prefix, if present, stays nonempty below the remaining origin. Either some of it remains or the inserted 0 takes its place. No earlier exceptional roof can occur, since at each stripping the roof is at least B+L, while qⱼ+1 < L. For the sole p-upper pair and a lower prefix use R(p,m). In particular every movement of a first source p has target p+qⱼ with j ≤ β and right roof p+qⱼ+1. The target cannot reach K, since its width-zero rule is ordinary and the wall dⱼ < L prevents crossing. Here p+L < K by ordinal normal form.

Roots with a suitably high last rank are available arbitrarily late. At α = β+1 take Kβ·n with positive finite n. At a limit α take Kβ for β cofinal below α. This accommodates any finite list of earlier marker indices.

## 5. Verification of the row rule at K

Write T = m−K. Induct on the right offset v ≤ T, using the entire row rule at all smaller offsets. Statement 1 of §4 already handles lower left roofs. Only the automatic cases arise at v = 0.

### Constructing the markers

At v = qᵢ+1 with i ≤ α consider any proposed marker of §4. Choose a root p < K above all tested lower points. Its last rank β < α can be chosen to support every earlier marker used on the finite test, because all such indices are < i. Fix the tested part below K and use

    K+r ↦ p+r  (r < qᵢ),     K+qᵢ ↦ s.

Here p+qᵢ ≤ p+L < K. This is increasing, bounded by b and respects the fixed initial segment, since s > K requires a lower prefix. For test rows of roof < K+qᵢ and at least K, upper rows are copied by the rule at p. Rows with left roof below K retain all their proper pairs and their right roof is only lowered, so use weakening or R.lower.

At roof K+qᵢ every proper pair is fixed. In the ordinary offsets this follows from the wall immediately before a successor start (including 0 before 1), or walls cofinal below a limit start. No earlier marker has exactly this roof. The same split forces the ordinary left roof to equal qᵢ. Thus if the left roof is ≥ K but strictly lower than K+qᵢ, only an automatic case is possible. For left roof K with no prefix use R(p,s). For left roof K+r with a lower prefix and no other upper pair, R(p,s) supplies the row with left roof p+r, since all tested lower entries are below p. Equal roofs with fixed pairs remain reflexive. This proves positivity, including at the last tested address.

### Necessity of the rule

Outside the automatic cases, the first source exceeds K or there is an upper proper pair. In the former case f(K) = K when tested. In the latter case test K and all upper targets. If some finite enlargement forces f(K) ≥ K, adjoin it to every test. Then subtract and reset as in §2. The extra markers do not impair that argument. An ordinary row translated up with no lower prefix starts strictly above K, has a fixed first pair at K, or is reflexive. Its image under a positive map with f(K) ≥ K cannot be an additional marker with no lower prefix, which must move its first source K. Thus all ordinary rows used for subtraction survive.

Suppose no finite enlargement forces this. We may require f(K) = p < K on any finite enlargement. For an upper proper target K+t the pin forces f(K+t) ≥ K, so t > 0. Transporting R(K,K+t) gives R(p,f(K+t)), hence p is a root by §4.

If qⱼ ≤ t ≤ dⱼ for j ≤ α and qⱼ+1 < v, include the shortest marker at j in the test. Its image moves p, and so must have right roof below K. If t = qⱼ this already contradicts f(K+t) ≥ K. For a successor start the only other possibility is t = qⱼ+1 and the same contradiction holds at the roof. For a limit start include R(K+qⱼ,K+t), which holds by the preceding offset rule. Its image would make the target of the movement from p reach at least K, excluded in §4. Consequently within the listed blocks only t = qᵢ, v = qᵢ+1 can survive. There can be no other proper upper pair in that case. A fixed pair would itself force f(K) ≥ K by monotonicity. A source > K needs a lower prefix, since otherwise f fixes K.

It remains to rule out t > dα when α < ι. Include the shortest marker at α, a finite self-guard of dα translated by K, and, for a limit start, R(K+qα,K+dα). All are available by induction since dα < t. The image of the marker has source p and target p+qⱼ for some j < α, with roof p+qⱼ+1. If there is no such j this is already impossible. For a successor start dα = qα+1, hence f(K+dα) ≤ p+dⱼ. For a limit start the transported reach gives the same bound by the ordinary width-zero rule at p and the wall dⱼ. On the translated guard subtract p from the outputs. This is positive for ordinary rows by the no-extra-marker observation above, now with input origin K and output origin p. It lowers dα to at most dⱼ, impossible. At α = ι, t > dι cannot occur.

### Sufficiency of ordinary rows

An ordinary offset response fixing 0 is lifted by the identity below K as in §2. Rows with lower left roof use constancy from §4. One must also preserve all earlier markers supported on the test. Here are the details.

If α < ι and v > dα, paste the identity through the ordinary wall dα using §1. This fixes all marker addresses. For v in a listed block [qᵢ,dᵢ], paste through a wall below qᵢ covering all tested smaller offsets, including the roofs of all earlier tested markers. For a successor start take its predecessor. For a limit start choose an earlier block end. If v ≤ qᵢ+1 this suffices. The remaining case is a limit start q = qᵢ and q+1 < v ≤ dᵢ, with the marker at i potentially present. Include q and q+1 in the offset test.

If the ordinary row has a proper source at least q, apply §2 inside [q,dᵢ]. In that chart the right offset exceeds 1 and there are at least two upper pairs, so the ordinary wall 1 permits a response pasted through 1. Restoring gives a response fixing through q+1. If the row has just its roof at or above q and no lower prefix, a left roof > q fixes through q, and q+1 can be fixed as well. Indeed for a positive left offset the ordinary width-zero rule at q and the wall 1 force left offset > 1. In all these cases every earlier marker and the current tested marker are fixed.

It remains to handle a sole upper pair with left roof q and right roof v, or with a nonempty lower prefix and arbitrary left roof ≥ q. In this sentence upper refers to the cut at q in the ordinary offsets. All lower proper pairs are fixed by the walls below q. We need the following finite compression.

**Compression at a limit start.** For a finite test below dᵢ containing q,q+1, R(q,dᵢ) gives a positive response g into q fixing the part below q. Include a block end dₖ < q above all originally tested smaller points. Then g(q) > dₖ. The whole upper image sits inside a single earlier block [qⱼ,dⱼ], by R(g(q),g(max)) and the wall at that block end. The start qⱼ is a limit, since a successor block consists of two walls and cannot contain a strict reach. Also qⱼ > dₖ.

Apply §2 at q and qⱼ. The map on upper offsets r ↦ g(q+r)−qⱼ is ordinary positive, by translating ordinary rows and reading back. Its values at 0 and 1 can be reset to 0 and 1. Indeed 1 maps to at least 1 by strict increase and the two tested points, so §1 applies. Leave later values unchanged. By §2 this still gives a positive map of the original test, since all fixed lower entries are below qⱼ and the automatic rows stay automatic. It sends q,q+1 exactly to qⱼ,qⱼ+1. After restoring K it sends the current marker to the earlier marker j. Its source is still below the new target because all tested smaller offsets were bounded by dₖ. A source equal to K stays K and any required lower prefix is unchanged. All earlier tested markers are fixed.

This compression gives the required ordinary response into q, hence into any permitted left roof in the remaining cases. The only lower entries it must fix are below q. This completes the induction on v.

## 6. Checking the guards at a higher origin

Keep K, T as in §5. We first show T ≥ dα.

* If T < qα, take any finite test through m including m. Copy every upper point K+r to p+r for a late root p < K supporting all tested markers, just as in the construction in §5. All their indices are < α. This lowers m and contradicts G(m,m).
* If T = qα, use that construction with the last point going to K. Its proof of positivity used rows only through K+qα, so does not require a row above m.
* If qα < T < dα, the start must be a limit. Apply the compression of §5 on the upper offsets through T, including qα and qα+1. It preserves the earlier markers and sends the last one to an earlier marker. After restoring K and fixing all points below K the map lowers m, again impossible.

We claim G(m,K). Include m,L,K and the guards of m and L. When a positive map lowers any designated point in [L,m], we have L ≤ f(L) ≤ m. Transport R(L,m) and use terminality as in §3. This gives f(m) ≤ m and hence f(m) = m. In particular, if f(K) = p < K, transport R(K,m) to get a root p. Include also the shortest marker at α, available since T ≥ dα. For α < ι add the translated guard of dα and the reach in the limit case as in §5. The very same contradiction dα ≤ dⱼ for j < α follows. For α = ι we have T = m and qι = L. Include R(K+L,m), which holds by the row rule and R(L,m). The image of the marker would give a movement from p whose target reaches m, excluded by §4.

Now G(T,T) holds. At α = ι it is G(m,m). At α < ι and T = dα use that wall. For T > dα, if the ordinary offsets admit a positive map lowering T on every finite test through T, include dα and its guard and paste the identity through dα. This fixes every additional marker. Restoring K on the upper interval and fixing the lower part gives a positive map lowering m on any prescribed test, impossible.

Finally G(T,t) implies G(m,K+t). Use the guard of K, the cap at m just proved for maps lowering a designated point, and the subtraction argument of §3. An ordinary row without lower prefix in this argument cannot acquire an extra marker, as shown in §5. Since K ≤ y and G(m,K), actually K < y. If T < m then T is strong, hence the guard at y−K lifts, impossible. Therefore T = m. If y−K < y its guard lifts too. This finishes §4(3), giving the proposed bound

    L·ω^(ι+1) ≤ y < m < S_E.

**Where the proof stops.** At rank ι the marker from Kι to Kι+L has a target that reaches m. At the next rank the lower-root argument would need to exclude such a target reaching the new origin. This precise exclusion fails. Neither absorption nor the displayed ordinal lower bound is a contradiction. The hand addendum `2026-12-27-0415-codex-e-linked-targets.md` studies the next short interval using two movements with linked targets.

## 7. Independent consequence of a gap for pointwise minima

This section does not require §§2–6. Use ℓ and h from CodexEGuard.gap in CodexEGuardGap and its Move witness. These belong to the final wall-free interval below S_E. They need not equal the local L and m of §1. We have R(ℓ,h), G(h,ℓ), walls cofinal below ℓ, and by Move.long in CodexEGuardChains arbitrarily long chains above ℓ at common roof h. Write

    P(a,b;s,t)  for  E([0,a,b] → [0,s,t]),
    M(c,x,z)    for  x < z and P(x,c;z,c).

Motions with the same roof compose by composing the two responses, using the image of the first test as the second test. Also M(c,x,z) gives P(x,x+1;z,z+1). Simply include z in any test through z. Its image is x and all smaller images are below x.

**Finite descent.** Fix a natural N ≥ 2. From a long enough chain and composition take M(h,x,z) with ℓ < x, x+N < z and z+N < h. Consider the rows

    P(x,x+N;z,z+j),   1 ≤ j ≤ N.

The first follows from the preceding unit row by relaxing the left bound. If all hold choose j = N. Otherwise choose j immediately before the first failure and take a finite test witnessing failure at j+1. All its points are ≤ z+j.

Respond to M(h,x,z) on 0, ℓ, the points x+i and z+i for 0 ≤ i ≤ N, and that failure test if needed. Then f(z+j) ≥ x+N. For j = N this follows by increase from f(z) = x. In the other case a smaller value would solve the failed test by restriction. Also f(ℓ) ≥ ℓ, since R(f(ℓ),x) cannot cross a wall below ℓ. Transporting the j-th row gives

    P(a,b;x,c),   ℓ < a,   a+N ≤ b < x,   x+N ≤ c < h,

where a = f(x), b = f(x+N), c = f(z+j). Relax the left roof to c to get M(c,a,x). For any u < ℓ apply R(ℓ,h) to a finite test containing this motion, u, 0 and the finitely many points witnessing a+N < x and x+N ≤ c. This fixes u and 0 and produces a motion M(c′,a′,x′) with

    u < a′,   a′+N < x′,   x′+N ≤ c′ < ℓ.

Thus a gap forces motions with arbitrarily large finite spacing cofinally below ℓ.

**One demand.** Use N = 3 in that reflection and rename the result M(h′,x,z). Now x+2 < z and z+2 < h′ < ℓ. Repeat the finite descent with N = 2, omitting ℓ. This gives V = P(a,b;x,c) with a+2 ≤ b < x and x+2 ≤ c < h′. From V by relaxation and the unit row obtain P(a,a+1;x,x+1). Compose with P(x,x+1;z,z+1) to get W = P(a,a+1;z,z+1). The composition uses the first response's image inside x+1 for the second test.

Both (0,a,b,x,c) and (0,a,a+1,z,z+1) realize the same increasing five-place demand P(1,2;3,4), with 0 as bottom. Their coordinatewise minimum would require

    P(a,a+1;x,min(c,z+1)).

Its test {x,x+1} must send x to a and x+1 strictly between a and a+1. This is impossible. The conclusion concerns closure under pointwise minima of realizations. It leaves open whether a different realization is least.

