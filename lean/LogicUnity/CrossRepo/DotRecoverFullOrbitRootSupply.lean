import LogicUnity.CrossRepo.DotRecoverFullOrbitRoots
import LogicUnity.CrossRepo.DotRecoverFullFreshCountable

namespace LogicUnity.CrossRepo.DotRecoverFullOrbitRootSupply
open Function Ordinal Cardinal Order
open DotRecoverFullOreAge DotRecoverFullOrbitRoots DotRecoverFullFreshCountable
universe u
variable {o : Ordinal.{u}} {K : Type} [Nonempty K] [Countable K]
variable (A : Action K (Set.Iio o))
variable (comp : K→K→K)
variable (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))

/-- An orbit component is countable: for any pair of codes
there is at most one point sharing that indicated future image
with the fixed point. This does not assume that ranges have
computable intersections. -/
theorem connected_countable (x : Set.Iio o) :
    ({y : Set.Iio o | Connected A x y} : Set (Set.Iio o)).Countable := by
  classical
  let S := {y : Set.Iio o // Connected A x y}
  choose a b E using fun y : S=>y.prop
  have I : Injective (fun y : S=>(a y,b y)) := by
    intro y z H
    have P : a y=a z := congrArg Prod.fst H
    have Q : b y=b z := congrArg Prod.snd H
    have L : A.act (b y) y.val=A.act (b y) z.val := by rw [←E y,P,Q,E z]
    exact Subtype.ext ((A.strict (b y)).injective L)
  exact Set.countable_coe_iff.mp I.countable

include comp C in
/-- Least orbit representatives, rather than merely points
outside selected ranges, are cofinal in every large initial
ordinal cut. The proof excludes all connections to the lower
cutoff simultaneously by cardinality. -/
theorem root_cofinal {b : Ordinal.{u}} (B : b≤o) (I : IsInitial b)
    (P : IsSuccPrelimit b) (Large : ω<b) (c : Set.Iio b) :
    ∃ r : Set.Iio o,c.val<r.val ∧ r.val<b ∧ Root A r := by
  classical
  let d := max ω (Order.succ c.val)
  have D : d<b := max_lt Large (P.succ_lt c.prop)
  have U : ω≤d := le_max_left ..
  have Z : c.val<d := (lt_succ _).trans_le (le_max_right ..)
  let incB (x : Set.Iio b) : Set.Iio o := ⟨x.val,x.prop.trans_le B⟩
  let incD (x : Set.Iio d) : Set.Iio o := ⟨x.val,x.prop.trans (D.trans_le B)⟩
  let f (k : K×K) (y : Set.Iio d) : Set.Iio b :=
    if E : ∃ x : Set.Iio b,A.act k.1 (incB x)=A.act k.2 (incD y)
    then Classical.choose E else c
  have Hit (k : K×K) (x : Set.Iio b) (y : Set.Iio d)
      (E : A.act k.1 (incB x)=A.act k.2 (incD y)) : f k y=x := by
    have N : ∃ x : Set.Iio b,A.act k.1 (incB x)=A.act k.2 (incD y) := ⟨x,E⟩
    unfold f
    rw [dif_pos N]
    exact Subtype.ext (congrArg (fun z : Set.Iio o=>z.val) ((A.strict k.1).injective ((Classical.choose_spec N).trans E.symm)))
  obtain ⟨x,L,F⟩:=fresh_countable U I P D f c
  obtain ⟨r,R,E⟩:=root_exists A comp C (incB x)
  have M : r ≤ incB x := R _ (connected_symm A E)
  refine ⟨r,?_,(show r.val≤x.val from M).trans_lt x.prop,R⟩
  by_contra! H
  let y : Set.Iio d := ⟨r.val,H.trans_lt Z⟩
  obtain ⟨a,b',Eq⟩:=connected_symm A E
  have K : A.act a (incB x)=A.act b' (incD y) := Eq
  exact F (a,b') ⟨y,Hit (a,b') x y K⟩

#print axioms connected_countable
#print axioms root_cofinal
end LogicUnity.CrossRepo.DotRecoverFullOrbitRootSupply
