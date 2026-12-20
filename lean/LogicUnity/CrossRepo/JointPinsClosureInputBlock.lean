import LogicUnity.CrossRepo.JointPinsClosureUniquePromote

/-!
# Ordered copies cannot lower a finite chain of moving inputs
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

/-- A finite test through the successor of j. It forces j not to move
down when d is fixed and u does not move down. -/
def InputBlock (d u j : Ω) :=
  ∃ A : Finset Ω, (∀ k, j < k → ∀ z ∈ A, z ≤ k) ∧
    ∀ F, A ⊆ F → ∀ l f, PosCopy l d F f → f d = d → u ≤ f u → j ≤ f j

theorem InputBlock.base (d u : Ω) : InputBlock d u u :=
  ⟨∅,by simp,fun _ _ _ _ _ _ => id⟩

theorem InputBlock.next (J : InputBlock d u j) (H : j ⋖ k) : InputBlock d u k := by
  classical
  obtain ⟨A,L,T⟩ := J
  refine ⟨insert j (insert k A),?_,?_⟩
  · intro b h z m
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    exacts [(H.lt.trans h).le,h.le,L b (H.lt.trans h) _ m]
  intro F I l f P X U
  exact le_of_not_gt (H.2 ((T F (fun _ m => I (by simp [m])) l f P X U).trans_lt
    (P.mono _ (I (by simp)) _ (I (by simp)) H.lt)))

theorem InputBlock.finite (J : InputBlock d u j) (H : FiniteLayer j k) :
    InputBlock d u k := by
  obtain ⟨m,T⟩ := H
  induction m generalizing k with
  | zero =>
    obtain rfl := iterSucc_zero.mp T
    exact J
  | succ m ih =>
    obtain ⟨_,T,G⟩ := T
    exact (ih T).next G

theorem InputBlock.mover (J : InputBlock d u j)
    (H : Motion (o) l d k) (L : j < k) (E : k ⋖ l)
    (N : ∀ z, j < z → z < k → ¬AnyMotion (o) d z) : InputBlock d u k := by
  classical
  obtain ⟨A,V,T⟩ := J
  let B := {o,d,j,k,l} ∪ A
  refine ⟨B,?_,?_⟩
  · intro b h z m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,(H.1.trans h).le,(L.trans h).le,h.le,
      le_of_not_gt (E.2 h),V b (L.trans h) _ m]
  intro F I s f P X U
  have G := T F (fun _ i => I (by simp [B,i])) s f P X U
  have O : o ∈ F := I (by simp [B])
  have D : d ∈ F := I (by simp [B])
  have K : k ∈ F := I (by simp [B])
  have M := H.map P O D K (I (by simp [B]))
  rw [P.fix _ O H.lo,X] at M
  exact le_of_not_gt fun h => N _ (G.trans_lt (P.mono _ (I (by simp [B])) _ K L)) h ⟨_,M⟩

theorem InputBlock.gate (J : InputBlock d u j) (g : d < u) (h : u ≤ j) (k : j ⋖ l) :
    PrefixLevel u l := by
  classical
  obtain ⟨A,L,T⟩ := J
  let B := {d,u,j,l} ∪ A
  refine ⟨B,?_,?_⟩
  · intro z m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl)|m
    exacts [(g.trans_le h).le.trans k.le,h.trans k.le,k.le,le_rfl,L _ k.lt _ m]
  intro F I b _ f P X
  have Q : PosCopy b d F f :=
    ⟨P.mono,fun _ m h => X _ m (h.trans g).le,P.bound,P.keep⟩
  have R := T _ (fun _ m => I (by simp [B,m])) _ _ Q
    (X _ (I (by simp [B])) g.le) (X _ (I (by simp [B])) le_rfl).ge
  exact le_of_not_gt (k.2 (R.trans_lt (P.mono _ (I (by simp [B])) _ (I (by simp [B])) k.lt)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputBlock.base
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputBlock.next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputBlock.finite
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputBlock.mover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputBlock.gate
