import LogicUnity.CrossRepo.JointPinsClosureRelativeEnd

/-!
# Marked proper outputs through the first relative threshold
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

variable {z' r' w' : Ω}

theorem RelativeEnd.up (D : RelativeEnd hreg q d a p c t δ z' r' b w' r) : b < r :=
  D.base.step.lt.trans_le D.low

theorem RelativeEnd.hold (D : RelativeEnd hreg q d a p c t δ z' r' b w' r)
    (e : E n x y) (k : r < y n) (v : y n < δ) (j : i < n)
    (g : d ≤ x i) (l : x i ≤ r)
    (M : Marked (Response n x y E E) (y n) d d) :
    x i = y i ∧ FixThrough d n x y := by
  classical
  have B := D.base.band
  have U := D.base.stuck
  have Z := (D.le hreg).trans_lt k
  rcases lt_or_ge (x i) a with L|L
  · exact B.first.hold hreg e Z.le v j g L M
  have Y := g.trans (e.shape.le _ j.le)
  have H := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans g) (l.trans D.upper)
  have W : FixThrough d n x y := by
    intro F low
    obtain ⟨A,V,T⟩ := D.guard hreg
    let G := insert d (insert a (insert (y i) (A ∪ F)))
    have D' : d ∈ G := by simp [G]
    have X : a ∈ G := by simp [G]
    have P : y i ∈ G := by simp [G]
    have I : F ⊆ G := fun _ m => by simp [G,m]
    obtain ⟨f,Q,R,fd⟩ := U.local_respond e v j Y H M G (by
      intro z m
      simp only [G,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|rfl|m|m
      exacts [D.base.first.1.trans Z,Z,e.shape.right _ _ j le_rfl,(V _ m).trans_lt k,low _ m])
    have fx := Q.pin _ j.le P
    have h := L.trans (e.shape.le _ j.le)
    have fa : f a ≤ c := by
      rcases h.eq_or_lt with z|z
      · exact ((congrArg f z).trans fx).le.trans
          (((e.shape.le _ j.le).trans_eq z.symm).trans ((D.base.start hreg).le.trans D.base.low))
      exact D.high _ (((R.mono _ X _ P z).trans_eq fx).trans_le l)
    have J : Reach (f d) (f (y i)) := R.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower Y H) (fun _ _ => ⟨D',P⟩)
    rw [fx] at J
    have W := fd.eq_or_lt.resolve_right (by
      intro s
      have w := le_of_not_gt fun z =>
        (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero
          _ s z (J.lower z.le L)
      exact ((T _ (fun _ m => by simp [G,m]) _ _ R (.inl fa)).2 w).not_ge
        ((show f d ≤ x i from J.shape.le 0 le_rfl).trans l))
    have S' := R.restrict I
    refine ⟨f,⟨S'.mono,fun _ m => Q.fix _ (I m),fun _ j m => Q.pin _ j (I m),
      S'.bound,S'.keep⟩,?_⟩
    intro z m u
    rcases u.eq_or_lt with rfl|u
    exacts [W.symm,S'.fix _ m u]
  refine ⟨?_,W⟩
  rcases le_or_gt (x i) c with z|z
  · have y' := W.pin_level e j B.level z
    rcases lt_or_ge (x i) z' with f|f
    · exact (B.finite_touch hreg U e v j L z
        ((D.base.layer.all _ f).resolve_left L.not_gt) M).1
    have T := B.post_promote hreg U D.base.prior D.base.first D.base.next D.base.layer.lt
      e v (D.base.past.trans ((D.up hreg).trans k)) j L (f.trans (e.shape.le _ j.le)) y' W
    exact D.quiet.fixed hreg D.level e j (D.base.layer.lt.trans_le f) l k T
  have X := D.short (z.trans_le l)
  have R : c ⋖ r := X.1 ▸ X.2 ▸ D.base.step
  have p := le_antisymm l (le_of_not_gt (R.2 z))
  exact le_antisymm (e.shape.le _ j.le) ((W.pin_level e j (B.level.next R) l).trans_eq p.symm)

/-- The reach condition is needed only for an image that can reach a point above the threshold. -/
def ReachesPast (r x : Ω) := ∃ z, r < z ∧ Reach x z

def EndGuard (d a b c r : Ω) (P : Ω → Prop) :=
  ∃ W : Finset Ω, (∀ z ∈ W, z ≤ r) ∧
    ∀ F, W ⊆ F → ∀ s f, PosCopy s d F f → f a ≤ c ∨ f b ≤ c →
      (f d = d → f a ≤ a) ∧ (a ≤ f d → P (f d) → r < f d)

/-- Data sufficient for restarting independently of how the end was found. -/
structure PreparedEnd (q d a p c t δ b w r : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  least : LeastObstructionBound δ
  first : Motion (o) p d a
  start : a < b
  step : b ⋖ w
  motion : Motion (o) w d b
  last : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b
  low : w ≤ r
  upper : r ≤ t
  short : c < r → b = c ∧ w = r
  level : PrefixLevel a r
  guard : EndGuard d a b c r (ReachesPast r)
  hold : ∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → r < y n → y n < δ →
    i < n → d ≤ x i → x i ≤ r → Marked (Response n x y E E) (y n) d d →
    x i = y i ∧ FixThrough d n x y

/-- Data sufficient for restarting independently of how the end was found. -/
structure ControlledEnd (q d a p c t δ b w r : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  prior : PriorPassages (fun _ _ => True) q d t δ
  least : LeastObstructionBound δ
  first : Motion (o) p d a
  start : a < b
  step : b ⋖ w
  motion : Motion (o) w d b
  last : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b
  low : w ≤ r
  upper : r ≤ t
  short : c < r → b = c ∧ w = r
  level : PrefixLevel a r
  guard : ∃ W : Finset Ω, (∀ z ∈ W, z ≤ r) ∧
    ∀ F, W ⊆ F → ∀ s f, PosCopy s d F f → f a ≤ c ∨ f b ≤ c →
      (f d = d → f a ≤ a) ∧ (a ≤ f d → r < f d)
  hold : ∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → r < y n → y n < δ →
    i < n → d ≤ x i → x i ≤ r → Marked (Response n x y E E) (y n) d d →
    x i = y i ∧ FixThrough d n x y

theorem ControlledEnd.guard_for (D : ControlledEnd hreg q d a p c t δ b w' r)
    (P : Ω → Prop) : EndGuard d a b c r P := by
  obtain ⟨W,N,J⟩ := D.guard
  refine ⟨W,N,?_⟩
  intro F I l f H m
  obtain ⟨A,T⟩ := J F I l f H m
  exact ⟨A,fun g _ => T g⟩

theorem ControlledEnd.prepare (D : ControlledEnd hreg q d a p c t δ b w' r) :
    PreparedEnd hreg q d a p c t δ b w' r :=
  ⟨D.band,D.stuck,D.least,D.first,D.start,D.step,D.motion,D.last,D.low,
    D.upper,D.short,D.level,D.guard_for hreg _,fun e k v j => D.hold e k v j⟩

theorem PriorPassages.forget {P : Ω → Ω → Prop} (K : PriorPassages P q d t δ) :
    PriorPassages (fun _ _ => True) q d t δ := by
  intro z l k R
  obtain ⟨a,r,w,V,_,N,W,Y⟩ := K _ l k R
  exact ⟨_,_,_,V,.inr trivial,N,W,Y⟩

theorem RelativeEnd.control (D : RelativeEnd hreg q d a p c t δ z' r' b w' r) :
    ControlledEnd hreg q d a p c t δ b w' r :=
  ⟨D.base.band,D.base.stuck,D.base.prior.forget,D.base.least,D.base.first,D.base.start hreg,
    D.base.step,D.base.motion,D.base.last,D.low,D.upper,D.short,D.level,D.guard hreg,
    fun e k v j => D.hold hreg e k v j⟩

theorem PreparedEnd.up (D : PreparedEnd hreg q d a p c t δ b w' r) : b < r :=
  D.step.lt.trans_le D.low

theorem PreparedEnd.le (D : PreparedEnd hreg q d a p c t δ b w' r) : a ≤ r :=
  (D.start.trans (D.up hreg)).le

theorem PreparedEnd.below (D : PreparedEnd hreg q d a p c t δ b w' r) : r < c := by
  by_contra! h
  have s := (D.start).trans (D.up hreg)
  have N : ¬AnyMotion (o) d r := by
    intro V
    rcases h.eq_or_lt with z|z
    · exact (D.up hreg).not_ge (D.last _ V z.ge)
    obtain ⟨_,T⟩ := V
    exact D.motion.1.ne (D.stuck.quiet_at hreg T D.upper _ _ _
      D.motion.2 (D.short z).2 1 (by decide) D.stuck.limit.1.le)
  have L : PrefixLevel d r := by
    rcases h.eq_or_lt with z|z
    · exact z.symm ▸ D.band.level
    have X := D.short z
    exact D.band.level.next (X.1 ▸ X.2 ▸ D.step)
  exact s.asymm (D.band.first.upper _ ⟨D.first.1.trans s,D.upper,L,N,
    fun _ _ _ e k v _ j => D.hold e k v j⟩)

theorem ControlledEnd.up (D : ControlledEnd hreg q d a p c t δ b w' r) : b < r :=
  (D.prepare hreg).up hreg

theorem ControlledEnd.le (D : ControlledEnd hreg q d a p c t δ b w' r) : a ≤ r :=
  (D.prepare hreg).le hreg

theorem ControlledEnd.below (D : ControlledEnd hreg q d a p c t δ b w' r) : r < c :=
  (D.prepare hreg).below hreg

theorem RelativeEnd.below (D : RelativeEnd hreg q d a p c t δ z' r' b w' r) : r < c :=
  (D.control hreg).below hreg

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.hold
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.below

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PreparedEnd.below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ControlledEnd.prepare
