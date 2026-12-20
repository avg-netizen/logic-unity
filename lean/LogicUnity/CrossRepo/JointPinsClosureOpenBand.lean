import LogicUnity.CrossRepo.JointPinsClosureBeforeCap

/-!
# Open intervals and promotion at a finite distance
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


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}

structure OpenActions (a v : Ω) : Prop where
  immediate : ∀ s x y, Motion a s x y → s < v → y ⋖ s
  stop : ShortMotions a v

theorem ClosedActions.open_actions (H : ClosedActions a w) (A : Age a w v) :
    OpenActions a v := by
  classical
  refine ⟨?_,H.short.transport A⟩
  intro s x y M g
  refine ⟨M.hi,?_⟩
  intro z i j
  let F : Finset Ω := {a,x,y,z,s}
  obtain ⟨f,Q⟩ := A.respond F (by
    intro u m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans (M.hi.trans g)),M.1.trans (M.hi.trans g),M.hi.trans g,j.trans g,g])
  have K : PosCopy w a F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have T : a ∈ F := by simp [F]
  have B : y ∈ F := by simp [F]
  have Z : z ∈ F := by simp [F]
  have I : s ∈ F := by simp [F]
  have R := M.map K T (by simp [F]) B I
  have E : f a = a := Q.pin 0 (by decide) T
  rw [E] at R
  exact (H.immediate _ _ _ R (K.bound _ I).le).2 (K.mono _ B _ Z i) (K.mono _ Z _ I j)

theorem OpenActions.endpoint (H : OpenActions a v) (N : ¬ClosedActions a v) :
    (∃ x y, Motion a v x y ∧ ¬y ⋖ v) ∨
    (∃ x y s, Motion a s x y ∧ y ⋖ s ∧ s ⋖ v ∧ Reach y v) := by
  by_contra! G
  refine N ⟨?_,?_⟩
  · intro s x y M l
    rcases l.eq_or_lt with rfl|l
    exacts [G.1 _ _ M,H.immediate _ _ _ M l]
  intro s x y z M g h R
  obtain rfl := h.eq_or_lt.resolve_right (fun k => H.stop _ _ _ _ M g k R)
  exact G.2 _ _ _ M (H.immediate _ _ _ M g)
    ⟨g,fun _ i j => H.stop _ _ _ _ M i j (R.lower (M.hi.trans i).le j.le)⟩ R

theorem ProperBand.finite_promote (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (e : E n x y) (V : y n < δ)
    (s : i < n) (L : FiniteLayer a (x i)) (H : y i ≤ c)
    (N : Marked (Response n x y E E) (y n) d d) : FixThrough a n x y := by
  classical
  obtain ⟨_,T⟩ := B.finite_touch hreg U e V s L.le ((e.shape.le _ s.le).trans H) L N
  obtain ⟨W,X,Q⟩ := B.new_mark hreg U e s L.le H N
  intro F low
  let R := insert d (F.filter (· < a))
  have m : R.Nonempty := Finset.insert_nonempty _ _
  have t' : R.max' m < a := (Finset.mem_insert.mp (R.max'_mem m)).elim
    (fun e => e.trans_lt B.first.lt) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b',g',w,C'⟩ := B.first.below _ t'
  have T' := JointPinsClosureStuckLimit.ProperCut.promote_quiet hreg C' U.toQuietBoundary
    (JointPinsClosureStuckLimit.ProperCut.restore_quiet hreg C' U
      ((e.shape.le _ le_rfl).trans V.le)) e V (w.trans (L.le.trans_lt (e.shape.left _ _ s le_rfl))) T
  let G := insert a (insert (y i) (W ∪ F))
  have A : a ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have K : F ⊆ G := fun _ i => by simp [G,i]
  have z := L.le.trans (e.shape.le _ s.le)
  have h := e.shape.right _ _ s le_rfl
  obtain ⟨f,P,J⟩ := T' G (by
    intro x m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|m|m
    exacts [z.trans_lt h,h,X _ m,low _ m])
  have I : Reach (f a) (f (y i)) := P.keep _ _ _ (Reach.lower B.top.1 z H)
    (fun _ _ => ⟨A,Y⟩)
  rw [P.pin _ s.le Y] at I
  have E := (Q _ _ P (fun _ m => by simp [G,m])).eq_or_lt.resolve_right fun m =>
    (L.lower m.le (I.shape.le _ le_rfl)).no_reach m
      ((show f a ≤ x i from I.shape.le 0 le_rfl).lt_of_ne (by
        intro t
        have y' := z.lt_of_ne (fun E => m.not_ge (t.le.trans ((e.shape.le _ s.le).trans_eq E.symm)))
        exact (P.mono _ A _ Y y').ne (t.trans (P.pin _ s.le Y).symm))) I
  have P' : PosCopy (x n) (x 0) G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have Z := P'.restrict K
  refine ⟨f,⟨Z.mono,Z.fix,fun _ k m => P.pin _ k (K m),Z.bound,Z.keep⟩,?_⟩
  intro x i h
  rcases h.eq_or_lt with rfl|h
  · exact E.symm
  exact J _ (K i) ((R.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,h⟩))).trans g'.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ClosedActions.open_actions
#print axioms LogicUnity.CrossRepo.JointPinsClosure.OpenActions.endpoint
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.finite_promote
