# G32: lower bounds on the first canonical high overlap

Let ρ=ω^ω and χ=ω^(ω+ω). For a capped diagram order, write
Gap(a,γ) if every q<a satisfies q+γ≤a. The conclusions below are
checked in `ReflectionDiagramCriticalGap.lean`.

1. **Order alone.** If a capped elementary map fixes all ordinals
   below its first moved point u and moves u to v>u, then
   v≥u+ρ. For every finite n, the nth lower derivative of the
   trivial unary type holds at u; finite-type pullback with all
   earlier points fixed gives cofinal realizations of the previous
   type. The derivative is absolute between caps at that point
   because it only reads below it. Transport to v and sum the
   finite derivative gaps. No diagram row is used. Thus no map
   can overlap its first moved point at a source cap <u+ρ,
   regardless of how that cap was produced.

2. **High facts make the necessary gaps larger.** If both u and v
   are strictly below their respective caps, then Gap(u,χ) and
   Gap(v,χ). First clip at u and v to produce the actual
   one-source fact [u,u+1,v]/2; the ρ bound leaves room for the
   filler. This fact is visible in the target because v is below
   its cap. For any old q<u, pull the fact and q back together,
   obtaining [x,y,u]/2 with q<x<y<u. So u satisfies the unary
   formula saying it tops some one-source step-two triple.
   Whenever an ordinal tops such a triple it has Gap(_,ρ) by
   the first argument. Now take all finite lower derivatives
   of **this** unary property. At a point strictly inside the
   two caps, each derivative agrees on both views: all actual
   triples considered end at or below the point, and the top
   mask hides none of them. Transport the derivatives from u
   to v. Each nth derivative gives Gap(_,ρ·ω^n), hence χ.

3. **Suitable rows and common tails.** In an odd suitable row
   of width 2l+1 at step l≥2, the first pin a is sent to the
   shared middle b and both are interior to their respective
   caps. Consequently a>0, Gap(a,χ), and b≥a+χ. In particular
   a≥χ. For translated common tails of length τ and displacement
   ξ with 0<ξ<τ, any overlapping high map therefore needs
   ξ≥χ and τ>χ. This also applies when the source and target
   caps coincide. It rules out all shorter common-tail overlap
   attempts, not just a generic Skolem club argument.

The large gaps are necessary, not sufficient. A wide disjoint even
fact can have them while keeping the image of its head beyond the
source cap. None of these bounds gives a consistency lower bound
for any full-base or canonical clique assertion. The theorem applies
to the ordinary canonical diagram in Lean, and to the virtual
ground interpretation by collapsing the set-sized carrier and using
the finite-map game identification; the ordinal inequalities are
absolute. The separate question of constructing a genuine suitable
overlap, or an infinite canonical ternary clique, stays open.
