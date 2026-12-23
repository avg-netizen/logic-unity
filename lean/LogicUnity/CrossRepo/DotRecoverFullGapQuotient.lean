import LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid
namespace LogicUnity.CrossRepo.DotRecoverFullGapQuotient
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid
variable {K α : Type*} [LinearOrder α] [WellFoundedLT α]
variable (A : Action K α)

noncomputable def pre (a : K) : α→α :=
  ceiling (A.act a) (fun _=>(A.strict a).le_apply)

theorem pre_iff (a : K) (x y : α) :
    pre A a x≤y↔x≤A.act a y :=
  ceiling_iff _ _ (A.strict a).monotone _ _

theorem pre_act (a : K) (x : α) : pre A a (A.act a x)=x := by
  apply le_antisymm
  · exact (pre_iff A a _ _).mpr le_rfl
  · exact (A.strict a).le_iff_le.mp (ceiling_ge _ _ _)

/-- A second left adjoint: the lower image of an initial
ordinal interval. On limit ordinals this is the supremum of the
image below that limit, Jech and Laver's simple-ordinal operation. -/
noncomputable def lowerImage (a : K) (y : α) : α :=
  WellFounded.min wellFounded_lt {u | y≤pre A a u} ⟨A.act a y,by change y≤pre A a (A.act a y);rw [pre_act]⟩

theorem lower_mem (a : K) (y : α) : y≤pre A a (lowerImage A a y) :=
  WellFounded.min_mem wellFounded_lt {u | y≤pre A a u} _

theorem lower_iff (a : K) (y u : α) :
    lowerImage A a y≤u↔y≤pre A a u := by
  constructor
  · intro L
    exact (lower_mem A a y).trans (ceiling_mono _ _ (A.strict a).monotone L)
  · intro L
    exact le_of_not_gt (fun N=>WellFounded.not_lt_min wellFounded_lt {v | y≤pre A a v} L N)

theorem lower_bound (a : K) (x : α) : lowerImage A a x≤A.act a x :=
  (lower_iff A a _ _).mpr (by rw [pre_act])

theorem lower_strict (a : K) : StrictMono (lowerImage A a) := by
  intro x y L
  have G : A.act a x<lowerImage A a y := by
    by_contra! N
    have H := (lower_iff A a y (A.act a x)).mp N
    rw [pre_act] at H
    exact L.not_ge H
  exact (lower_bound A a x).trans_lt G

theorem lower_spec (a : K) (y u : α) :
    lowerImage A a y≤u↔∀ x<y,A.act a x<u := by
  rw [lower_iff]
  constructor
  · intro H x L
    exact lt_of_not_ge (fun N=>(L.trans_le H).not_ge ((pre_iff A a u x).mpr N))
  · intro H
    by_contra! N
    exact ((H (pre A a u) N).not_ge (ceiling_ge _ _ _))

/-- The braid-compatible range intersection law ensures that
application by a preserves not just the range of a, but its
COMPLEMENT exactly. The reverse direction is the nontrivial
elementary range-reflection theorem. -/
def ReflectsApplicationRange : Prop :=
  ∀ a b x,A.act a x∈Set.range (A.act (A.app a b))↔x∈Set.range (A.act b)

theorem preserves_range (R : ReflectsApplicationRange A) (a b : K) (x : α) :
    A.act (A.app a b) x∈Set.range (A.act a)↔x∈Set.range (A.act a) := by
  constructor
  · rintro ⟨y,E⟩
    obtain ⟨v,V⟩:=(R a b y).mp ⟨x,E.symm⟩
    exact ⟨v,(A.strict (A.app a b)).injective (by rw [A.braid,V,E])⟩
  · rintro ⟨y,rfl⟩
    exact ⟨A.act b y,(A.braid a b y).symm⟩

/-- On the complement of a's range, ordinary weak threshold
and strict inequality with an a-image coincide. -/
theorem outside_pre_iff (a : K) {x : α} (X : x∉Set.range (A.act a)) (y : α) :
    x<A.act a y↔pre A a x≤y := by
  rw [pre_iff]
  exact ⟨le_of_lt,fun H=>lt_of_le_of_ne H (fun E=>X ⟨y,E.symm⟩)⟩

/-- Main new gap law: the exact label of a range gap after
application is the LOWER image of its original gap label.
No assumption about the internal positions of omitted ordinals
is made. -/
theorem gap_action (T : TransportsThreshold A) (R : ReflectsApplicationRange A)
    (a b : K) {x : α} (X : x∉Set.range (A.act a)) :
    pre A a (A.act (A.app a b) x)=lowerImage A b (pre A a x) := by
  have N : A.act (A.app a b) x∉Set.range (A.act a) :=
    fun H=>X ((preserves_range A R a b x).mp H)
  have E (u : α) :
      pre A a (A.act (A.app a b) x)≤u ↔
        lowerImage A b (pre A a x)≤u := by
    rw [←outside_pre_iff A a N,lower_iff]
    have K : A.act (A.app a b) x<A.act a u ↔
        x<pre A (A.app a b) (A.act a u) := by
      simpa only [not_le] using (not_congr (pre_iff A (A.app a b) (A.act a u) x)).symm
    have P : pre A (A.app a b) (A.act a u)=A.act a (pre A b u) := (T a b u).symm
    rw [K,P]
    exact outside_pre_iff A a X _
  exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)

/-- Two omitted points with the same gap label stay in the
same gap under every left-applied code, so the quotient is
well-defined. The induced order on distinct gap labels is
strictly preserved. -/
theorem gap_compare (T : TransportsThreshold A) (R : ReflectsApplicationRange A)
    (a b : K) {x y : α} (X : x∉Set.range (A.act a)) (Y : y∉Set.range (A.act a)) :
    pre A a (A.act (A.app a b) x)<pre A a (A.act (A.app a b) y)↔pre A a x<pre A a y := by
  rw [gap_action A T R a b X,gap_action A T R a b Y,(lower_strict A b).lt_iff_lt]

theorem lower_comp (comp : K→K→K) (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (a b : K) (x : α) : lowerImage A (comp a b) x=lowerImage A a (lowerImage A b x) := by
  have P (u : α) : pre A (comp a b) u=pre A b (pre A a u) := by
    have E (v : α) : pre A (comp a b) u≤v↔pre A b (pre A a u)≤v := by
      rw [pre_iff,pre_iff,pre_iff,C]
    exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)
  have E (u : α) : lowerImage A (comp a b) x≤u↔lowerImage A a (lowerImage A b x)≤u := by
    rw [lower_iff,lower_iff,lower_iff,P]
  exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)

theorem lower_braid (comp : K→K→K) (C : ∀ a b x,A.act (comp a b) x=A.act a (A.act b x))
    (a b : K) (x : α) :
    lowerImage A (A.app a b) (lowerImage A a x)=lowerImage A a (lowerImage A b x) := by
  have E : A.act (comp (A.app a b) a)=A.act (comp a b) := by
    funext x;rw [C,C,A.braid]
  have P (u : α) : pre A (comp (A.app a b) a) u=pre A (comp a b) u := by
    have K (v : α) : pre A (comp (A.app a b) a) u≤v↔pre A (comp a b) u≤v := by rw [pre_iff,pre_iff,E]
    exact le_antisymm ((K _).mpr le_rfl) ((K _).mp le_rfl)
  have F : lowerImage A (comp (A.app a b) a) x=lowerImage A (comp a b) x := by
    have G (u : α) : lowerImage A (comp (A.app a b) a) x≤u↔lowerImage A (comp a b) x≤u := by rw [lower_iff,lower_iff,P]
    exact le_antisymm ((G _).mpr le_rfl) ((G _).mp le_rfl)
  simpa only [lower_comp A comp C] using F

#print axioms lower_strict
#print axioms preserves_range
#print axioms gap_action
#print axioms gap_compare
#print axioms lower_braid
end LogicUnity.CrossRepo.DotRecoverFullGapQuotient
