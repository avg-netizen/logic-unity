import LogicUnity.CrossRepo.JointPinsClosureSpacedPromote

/-!
# Uniqueness of reach predecessors suffices to control the anchor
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

/-- Each moving input has at most one strict predecessor in the open band
that reaches it. The predecessor need not be assumed to move. -/
def UniqueInputs (d a c : Ω) :=
  ∀ {u j v}, AnyMotion (o) d v → v ≤ c → a < u → u < v → Reach u v →
    a < j → j < v → Reach j v → j = u

theorem SpacedInputs.unique (T : SpacedInputs hreg d a c) (G : d < a) : UniqueInputs hreg d a c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rintro u j v ⟨l,M⟩ k g m R h s V
  obtain ⟨w,Q⟩ := exists_covBy_of_noMaxOrder u
  obtain ⟨r,H⟩ := exists_covBy_of_noMaxOrder j
  rcases lt_trichotomy j u with z|z|z
  · exact (T ⟨_,M⟩ k h s V z m ⟨_,pull_reach hreg M R
      (G.trans g) Q⟩).elim
  · exact z
  exact (T ⟨_,M⟩ k g m R z s ⟨_,pull_reach hreg M V
    (G.trans h) H⟩).elim

theorem ProperBand.pair_guard (B : ProperBand (o) d a p c t δ)
    (M : Motion (o) p d a) (K : UniqueInputs hreg d a c)
    (N : Motion (o) l d v) (g : a < u) (h : u < v) (k : v ≤ c) (R : Reach u v) :
    InputGuard d a v l c := by
  classical
  refine B.guard hreg M N (g.trans h) k ⟨{a,u,v},?_,?_⟩
  · intro z i
    simp only [Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl
    exacts [(g.trans (h.trans N.hi)).le,(h.trans N.hi).le,N.hi.le]
  intro F I s f H _ _ m V fa b Q
  have A : a ∈ F := I (by simp)
  have U : u ∈ F := I (by simp)
  have Z : v ∈ F := I (by simp)
  have L := H.mono _ A _ U g
  have T : Reach (f u) (f v) := H.keep _ _ _ R (fun _ _ => ⟨U,Z⟩)
  exact L.ne (K V m fa b Q (fa.trans L) (H.mono _ U _ Z h) T).symm

theorem InputGuard.extend (J : InputGuard d a b r c) (h : b ≤ u) (k : r ≤ w)
    (g : u ≤ w) : InputGuard d a u w c := by
  classical
  obtain ⟨A,L,Y⟩ := J
  refine ⟨insert b (insert u A),?_,?_⟩
  · intro z i
    rcases Finset.mem_insert.mp i with rfl|i
    · exact h.trans g
    rcases Finset.mem_insert.mp i with rfl|i
    exacts [g,(L _ i).trans k]
  intro F I s f H m
  have V : f b ≤ f u := h.eq_or_lt.elim (fun e => (congrArg f e).le)
    fun e => (H.mono _ (I (by simp)) _ (I (by simp)) e).le
  exact Y _ (fun _ i => I (by simp [i])) _ _ H (V.trans m)

theorem ProperBand.unique_last (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (K : UniqueInputs hreg d a c) (N : Motion (o) w d u) (g : a < u) (k : u ≤ c)
    (L : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ u) :
    InputGuard d a u w (min v c) := by
  by_cases G : SeparatedInputs hreg d a (min u c)
  · refine B.guard hreg M N g k ⟨∅,by simp,?_⟩
    intro F _ s f H _ _ m V fa l R
    exact G V (le_min (L _ V (m.trans (min_le_left _ _))) (m.trans (min_le_right _ _))) fa l R
  unfold SeparatedInputs at G
  push Not at G
  obtain ⟨x,y,⟨r,P⟩,m,h,l,R,_⟩ := G
  obtain ⟨A,Z,Y⟩ := (B.pair_guard hreg M K P h l (m.trans (min_le_right _ _)) R).extend
    (m.trans (min_le_left _ _)) (le_of_not_gt
      ((U.immediate hreg P).2 ((m.trans (min_le_left _ _)).trans_lt N.hi))) N.hi.le
  exact ⟨A,Z,fun _ I _ _ H l => Y _ I _ _ H (l.trans (min_le_right _ _))⟩

theorem ProperBand.unique_final (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (K : UniqueInputs hreg d a c) (N : Motion (o) w d u) (g : a < u) (k : u ≤ c)
    (L : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ u) :
    InputGuard d a u w c := by
  simpa using B.unique_last hreg U M K N g k L

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SpacedInputs.unique
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.pair_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputGuard.extend
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.unique_last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.unique_final
