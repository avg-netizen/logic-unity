import LogicUnity.CrossRepo.JointPinsClosureLimitLast

/-!
# Separation inside a proper band for arbitrary prior passages

The reflected start equals the restart point because a higher
image would reach beyond its initial prefix level. In particular
no intermediate point above the start reaches a moving input.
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


variable {u : Ω} {P : Ω → Ω → Prop}

theorem ProperBand.separate (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (l : b < r) (T : Age a b r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,w⟩ := exists_covBy_of_noMaxOrder b
  have v := le_of_not_gt (w.2 l)
  let F : Finset Ω := {a,b,u,r}
  have g := T.lo.trans l
  obtain ⟨_,N'⟩ := N
  obtain ⟨A,R,f,J,_,_,z,h,_,Y,H,_,fr,S'⟩ := B.reflect hreg U K M N' g k F (by
    intro s m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [g.le,l.le,v,le_rfl])
  have X : a ∈ F := by simp [F]
  have W : b ∈ F := by simp [F]
  have Z : u ∈ F := by simp [F]
  have G : r ∈ F := by simp [F]
  obtain ⟨_,D⟩ := V
  have L := S' _ _ (D.trim w) v W Z
  have C' := J.restart.start
  have I := (H.mono _ X _ W T.lo).le.trans ((H.mono _ W _ Z w.lt).le.trans L)
  have E := h.eq_or_lt.resolve_right fun g => z.not_ge (C'.blocks (Y.param g) I)
  have D' := T.map H X W G
  rw [←E,fr] at D'
  exact z.not_ge (C'.blocks D' ((H.mono _ W _ Z w.lt).le.trans L))

theorem ProperBand.motion_clear (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (g : a < b) (l : b < r) (R : Reach b r) : False := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,w⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨_,N⟩ := N
  exact B.separate hreg U K M ⟨_,N⟩ k
    ⟨u,pull_reach hreg N R (M.1.trans g) w⟩ l (R.param g)

/-- A moving input in the band cannot be reached from strictly between
the first anchor and that input. -/
def SeparatedInputs (d a c : Ω) :=
  ∀ {b r}, AnyMotion (o) d r → r ≤ c → a < b → b < r → Reach b r → False

theorem ProperBand.separated (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) : SeparatedInputs hreg d a c :=
  fun N k g l => B.motion_clear hreg U K M N k g l

theorem ProperBand.separated_guard (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : SeparatedInputs hreg d a c)
    (M : Motion (o) p d a) (N : Motion (o) u d r) (k : r ≤ c)
    (g : a < r) (H : PosCopy b d F f) (O : o ∈ F) (D : d ∈ F) (A : a ∈ F)
    (R : r ∈ F) (W : u ∈ F) (l : f r ≤ c) :
    (f d = d → f a ≤ a) ∧ f d ≠ a ∧
      (r ≤ f r → a ≤ f d → r ≤ f d) := by
  have V := N.map H O D R W
  rw [H.fix _ O M.lo] at V
  have T : Reach (f a) (f r) := H.keep _ _ _ (Reach.lower B.top.1 g.le k)
    (fun _ _ => ⟨A,R⟩)
  have J (Z : AnyMotion (o) d (f r)) : f a ≤ a :=
    le_of_not_gt fun s => K Z l s (H.mono _ A _ R g) T
  have S' : f d ≠ a := by
    intro z
    rw [z] at V
    exact (z.symm.trans_lt (H.mono _ D _ A M.1)).not_ge
      (J (moves_chain hreg ⟨_,M⟩ ⟨_,V⟩))
  refine ⟨fun z => J ⟨_,z ▸ V⟩,S',?_⟩
  intro z h
  have P' : Reach (f d) (f r) := H.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower N.1.le (k.trans B.high)) (fun _ _ => ⟨D,R⟩)
  exact le_of_not_gt fun w =>
    K ⟨_,N⟩ k (h.lt_of_ne (Ne.symm S')) w (P'.lower w.le z)

theorem ProperBand.motion_guard (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) u d r) (k : r ≤ c)
    (g : a < r) (H : PosCopy b d F f) (O : o ∈ F) (D : d ∈ F) (A : a ∈ F)
    (R : r ∈ F) (W : u ∈ F) (l : f r ≤ c) :
    (f d = d → f a ≤ a) ∧ f d ≠ a ∧
      (r ≤ f r → a ≤ f d → r ≤ f d) :=
  B.separated_guard hreg U (B.separated hreg U K M) M N k g H O D A R W l

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.separate
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.motion_clear
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.motion_guard

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.separated
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.separated_guard
