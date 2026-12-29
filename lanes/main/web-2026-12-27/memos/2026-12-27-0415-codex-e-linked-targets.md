# E closure | Two linked targets beyond the first saturation

27 December 2026 • Codex via DeskConnect • hand addendum to 2026-12-27-0415-codex-e-closure.md

This is a continuation of the proposed induction in §§4–6 of the companion note, conditional on those arguments. It does not solve S_E = C_E. Keep the notation there and put

    B = Kι,    J = B·ω = L·ω^(ι+1).

Let a be the least index with qₐ+2 ≤ dₐ, and Q = qₐ. Such an index exists because dι = m ≥ L·ω and qι = L. Then Q is a limit start. All preceding blocks have length two. This choice matters. An argument using L in place of Q would have to deal with additional markers inside earlier long blocks.

The last marker at B has target B+L, which reaches m. Thus the single-target exclusion fails at J. Two targets suffice to make a further step. The proposed conclusions are

    G(m,J+t) for every t ≤ Q,    J+Q+ω ≤ y,
    R(J+Q,J+Q+2),    ¬R(J+Q,J+Q+4).

Here y denotes the first point unguarded through m in the least-failure setup of §1. The upper bound on the reach is specific to the offset Q. The reach from J itself still goes through m.

## 1. The short interval from J

We already have J ≤ y < m. At right roofs in [J,m] the stripping proof of §4 still applies. Indeed B+L+1 < J, so no exceptional roof meets J when stripping B. Proper sources below J are fixed. For left roofs below J and fixed lower prefix truth is constant there. The roots p < J reaching J are the nonempty sums of Kβ with β ≤ ι and no remainder. They reach m. By cofinality R(J,m).

In particular, for a row whose first pair moves a root p < J, its target must be p+qⱼ and its roof p+qⱼ+1, where j is at most the rank of the last summand of p. Strip all summands before the last. Since the first source exceeds the origin being stripped, the earlier exceptional rule cannot apply. For a root B·n, n a positive integer, the complete rank-ι rule with arbitrary lower prefix applies above it. When at least two upper pairs occur, the roof is beyond all earlier exceptional roofs after the corresponding peeling step. The sole upper pair with prefix uses R(B·n,m).

Two distinct targets of movements with the same first source p cannot be linked by reach in increasing order. Indeed for j < k ≤ ι the earlier dⱼ is a wall below qₖ. On subtracting the summands of p, R(p+qⱼ,p+qₖ) would give R(qⱼ,qₖ). Every one-entry row used here starts strictly above its current origin.

Through right offset Q+2 at J (restricted to roofs ≤ m), the row rule is the same as at rank ι. Here are the checks for reusing §5.

* Construct each marker i ≤ a by copying to p = B·n above the tested lower points. The rank at p supports all earlier markers.
* If a response with f(J) < J is kept in the necessity proof, a tested upper target with image ≥ J makes f(J) a root. For offsets t < Q, let [qᵢ,dᵢ] be its block, excluding t = 0 which is immediate. Since dᵢ = qᵢ+1, the tested target is either the target or the roof of that shortest marker. Whenever qᵢ+1 < v, including the marker makes its image a movement from a root with roof at least J, impossible. When qᵢ+1 = v the only possibility is the designated marker. This does not use the old exclusion of targets reaching J.
* For t = Q or Q+1 and roof offset Q+2, include the shortest marker at Q. Its image moves the root and has roof below J, contradicting that the tested upper target has image ≥ J. At roof offset Q+1 the case t = Q is precisely the marker under construction.
* The sufficiency proof by ordinary responses and compression does not use exclusion of targets reaching J. In particular at right offset Q+2 it uses the ordinary compression at Q, with only Q and Q+1 to match.

It follows that m ≥ J+Q+3. Otherwise copy any test through m including m by fixing tested points below J and sending J+r to p+r for a late p = B·n. The same row rule holds there, lower-left rows can be weakened and all images are below J. This contradicts G(m,m).

## 2. A second marker

Write z = J+Q. We have R(z,z+2) by the rule just proved, since R(Q,Q+2) holds. There are two rows

    E([J,J+1] → [z,z+1]),    E([J,J+1] → [z+2,z+3]).

The first is the listed marker. To construct the second choose p = B·n above all tested points below J. Fix those points, send J+r to p+r for r < Q, and send

    z ↦ p+L,    z+1 ↦ p+L+1,    z+2 ↦ J.

All images before the last are below J. For rows of roofs below z use the copy at p. At z and z+1 the ordinary offsets transfer from Q to L by §2 applied at both starts, with all lower offsets unchanged. A left offset below Q cannot reach this high by splitting at earlier walls. The automatic cases at J use R(p,m), and the additional marker at Q becomes the marker at L. Rows of left roof below J throughout use weakening as before.

At roof z+2 all proper pairs are fixed. Indeed in the ordinary offsets §2 at Q and the wall 1 force this, and there is no marker with that roof. In the ordinary case at Q, if there is a proper pair at or above Q or a one-entry row starting above Q, the same wall 1 forces equal roofs. Otherwise, a left roof smaller than the right one is automatic at J or at the cut z. At J use R(p,J). At z the new left roof is p+L or p+L+1, with all proper entries below p+L. Use R(p+L,J), which follows from the rank-ι rule at p and R(L,m). With no prefix the latter case only requires left roof p+L. This verifies positivity and proves the second row.

## 3. Using the linked targets

Include J,J+1,z,z+1,z+2,z+3 in a test. Every positive image contains two movements from f(J) whose distinct increasing targets are linked by R, by the rows in §2. Also include m,L and their guards. As in the companion note, if any designated point in [L,m] is lowered, f(m) = m.

First, f(J) cannot be below J. Otherwise R(J,m) makes f(J) a root below J and the two linked targets contradict §1. This proves G(m,J).

For 0 < t < Q take its earlier block [qᵢ,dᵢ]. If t is a wall use its self-guard in ordinary offsets. Otherwise t = qᵢ is a limit start and dᵢ = t+1 is strong. Take an ordinary guard for t through dᵢ and include R(J+t,J+dᵢ) in the translated test. In either case include J and its guard. If f lowers J+t, every image of the translated guard lies in [J,z). For the only possible extra point J+dᵢ this follows from the transported reach. A point strictly between J and z cannot reach z, by the width-zero rule through z and walls cofinal below Q. Subtract J on the outputs. This gives an ordinary positive map, since the extra markers without a lower prefix move the first source J, which the image of an ordinary translated row cannot do. We obtain a contradiction to the ordinary guard.

Finally suppose f(z) < z on the test of the first paragraph. Then f(J) = J. Indeed it cannot be below J, and a point in (J,z) cannot reach m. The linked reach forces f(z+2) < z as well. Each image movement with first source J and target w < z gives the short row E([J,J+1] → [w,w+1]) by including w in every response test and restricting. The short interval rule then forces w = J+qⱼ with j < a. Two such targets cannot be linked by reach, by the wall at the earlier block end. This proves G(m,z). The same contradiction with just the six listed points, since a response must fix J, rules out R(z,z+4).

All points below J were already guarded through m. Thus y > z and, since y is a limit, y ≥ z+ω.

**Remaining issue.** Beyond this interval the ordinary rule at J cannot persist unchanged. Whenever R(Q,Q+4) holds, it fails to translate, as the preceding six-point test shows. In general the two new linked targets must be accounted for when trying to lift later rows. This calculation stops short of proving that every interior point is guarded.
