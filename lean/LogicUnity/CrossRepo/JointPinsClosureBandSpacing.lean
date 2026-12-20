import LogicUnity.CrossRepo.JointPinsClosurePostGuard
import LogicUnity.CrossRepo.JointPinsClosurePull

/-!
# Separation below a conditional cutoff and a finite guard from two earlier inputs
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
variable {s' z' y' : Ω}

/-- No moving point strictly between two overlapping inputs. -/
def SpacedInputs (d a c : Ω) :=
  ∀ {u v j}, AnyMotion (o) d v → v ≤ c → a < u → u < v → Reach u v →
    u < j → j < v → ¬AnyMotion (o) d j

/-- An image bound at b suffices to prevent both ways of losing the anchor a. -/
def InputGuard (d a b r z : Ω) :=
  ∃ A : Finset Ω, (∀ j ∈ A, j ≤ r) ∧
    ∀ F, A ⊆ F → ∀ l f, PosCopy l d F f → f b ≤ z →
      (f d = d → f a ≤ a) ∧ f d ≠ a

theorem SeparatedInputs.spaced (K : SeparatedInputs hreg d a c) : SpacedInputs hreg d a c :=
  fun H k g l R => (K H k g l R).elim

theorem ProperBand.guard (B : ProperBand (o) d a p c t δ)
    (M : Motion (o) p d a) (N : Motion (o) w d u)
    (g : a < u) (k : u ≤ c)
    (T : ∃ A : Finset Ω, (∀ j ∈ A, j ≤ w) ∧
      ∀ F, A ⊆ F → ∀ l f, PosCopy l d F f → f (o) = (o) →
        f d = d ∨ f d = a → f u ≤ v → AnyMotion (o) d (f u) →
        a < f a → f a < f u → Reach (f a) (f u) → False) :
    InputGuard d a u w v := by
  classical
  obtain ⟨A,L,J⟩ := T
  let G := {o,d,a,u,w} ∪ A
  refine ⟨G,?_,?_⟩
  · intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,(N.1.trans N.hi).le,(g.trans N.hi).le,N.hi.le,le_rfl,L _ m]
  intro F I l f H h
  have O : o ∈ F := I (by simp [G])
  have D : d ∈ F := I (by simp [G])
  have X : a ∈ F := I (by simp [G])
  have Y : u ∈ F := I (by simp [G])
  have W : w ∈ F := I (by simp [G])
  have V := N.map H O D Y W
  have Z := H.fix _ O M.lo
  rw [Z] at V
  have R : Reach (f a) (f u) := H.keep _ _ _
    (Reach.lower B.top.1 g.le k) (fun _ _ => ⟨X,Y⟩)
  have P := J F (fun _ m => I (by simp [G,m])) l f H Z
  refine ⟨fun z => le_of_not_gt (fun s =>
    P (.inl z) h ⟨_,z ▸ V⟩ s (H.mono _ X _ Y g) R),?_⟩
  intro z
  rw [z] at V
  exact P (.inr z) h (moves_chain hreg ⟨_,M⟩ ⟨_,V⟩)
    (z.symm.trans_lt (H.mono _ D _ X M.1)) (H.mono _ X _ Y g) R

theorem ProperBand.guard_after (B : ProperBand (o) d a p c t δ)
    (M : Motion (o) p d a)
    (K : SpacedInputs hreg d a c)  (N : Motion (o) w d u) (k : u ≤ c)
    (P : Motion (o) r d b) (g : a < b) (h : b < u)
    (t' : r ≤ w) : InputGuard d a u w c := by
  classical
  refine B.guard hreg M N (g.trans h) k ⟨{o,d,a,b,r,u},?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [botElem_le hreg _,(N.1.trans N.hi).le,(g.trans (h.trans N.hi)).le,
      (h.trans N.hi).le,t',N.hi.le]
  intro F I s f H fo e m V fa l R
  have X : a ∈ F := I (by simp)
  have Y : b ∈ F := I (by simp)
  have Z : u ∈ F := I (by simp)
  have W := P.map H (I (by simp)) (I (by simp)) Y (I (by simp))
  rw [fo] at W
  apply K V m fa l R (H.mono _ X _ Y g) (H.mono _ Y _ Z h)
  rcases e with e|e
  · exact ⟨_,e ▸ W⟩
  rw [e] at W
  exact moves_chain hreg ⟨_,M⟩ ⟨_,W⟩

theorem ProperBand.guard_last (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (K : SpacedInputs hreg d a c)  (N : Motion (o) w d u) (g : a < u) (k : u ≤ c)
    (L : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ u) :
    InputGuard d a u w (min v c) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_cases T : ∃ b, a < b ∧ b < u ∧ AnyMotion (o) d b
  · obtain ⟨b,i,h,r,H⟩ := T
    obtain ⟨A,W,P⟩ := B.guard_after hreg M K N k H i h
      ((le_of_not_gt ((U.immediate hreg H).2 h)).trans N.hi.le)
    exact ⟨A,W,fun F I s f H l => P F I s f H (l.trans (min_le_right _ _))⟩
  refine B.guard hreg M N g k ⟨∅,by simp,?_⟩
  intro F I s f H _ _ m V fa l R
  obtain ⟨r,W⟩ := exists_covBy_of_noMaxOrder (f a)
  have G := L _ V (m.trans (min_le_left _ _))
  obtain ⟨_,V⟩ := V
  exact T ⟨_,fa,l.trans_le G,_,pull_reach hreg V R (M.1.trans fa) W⟩

theorem ProperBand.guard_final (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (K : SpacedInputs hreg d a c)  (N : Motion (o) w d u) (g : a < u) (k : u ≤ c)
    (L : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ u) :
    InputGuard d a u w c := by
  simpa using B.guard_last hreg U M K N g k L

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.guard_after
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.guard_last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.guard_final
