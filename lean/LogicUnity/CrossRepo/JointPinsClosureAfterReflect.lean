import LogicUnity.CrossRepo.JointPinsClosureAfterShort

/-!
# Reflection costs at most one step of the finite bound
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

theorem ProperBand.after_limit (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (h : r ≤ c)
    (V : AnyMotion (o) d b) (m : b < r) (g : a < b)
    (D : Motion a u w v) (s : w ≤ b ∨ Age a b w) (L : Span n u j)
    (z : j ≤ r) (A : Age a u j) (W : Finset Ω) (l : ∀ z ∈ W, z ≤ r) :
    ∃ R f, AfterBound n (f a) R ∧ PrefixLevel (f a) R ∧
      Motion (f a) (f u) (f w) (f v) ∧ Age (f a) (f u) R ∧
      Span n (f u) R ∧ f j = R ∧ f b < R ∧ f r = d ∧
      ∃ t, PosCopy t (o) W f ∧ f (o) = (o) ∧
      ∀ z s, Motion (o) s d z → s ≤ r → z ∈ W → s ∈ W → f s ≤ R := by
  classical
  obtain ⟨S',x,y⟩ := L.support
  let F : Finset Ω := {a,u,j} ∪ (S' ∪ W)
  have I := L.le.trans z
  obtain ⟨R,f,T,Q,D',X,e,t',t,H,f₀,J⟩ :=
    B.reflect_action hreg U K M N h V m g D s I F (by
      intro k i
      simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at i
      rcases i with (rfl|rfl|rfl)|i|i
      exacts [(g.trans m).le,I,z,(x _ i).trans z,l _ i])
  have A' := A.map H (by simp [F]) (by simp [F]) (by simp [F])
  have Y := y _ (fun _ i => by simp [F,i]) _ H.mono
  have U' := (Q.blocks A' X).eq_or_lt.resolve_right fun k => T _ _ _ _ D' Y k A'
  rw [U'] at A' Y
  have Z : W ⊆ F := fun _ i => by simp [F,i]
  exact ⟨_,_,T,Q,D',A',Y,U',e,t',t,H.restrict Z,f₀,
    fun _ _ P v i j => J _ _ P v (Z i) (Z j)⟩

theorem ProperBand.after_reflect (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages (AfterBound n) q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (h : r ≤ c)
    (V : AnyMotion (o) d b) (m : b < r) (g : a < b)
    (D : Motion a u w v) (s : w ≤ b ∨ Age a b w) (L : Span (n+1) u j)
    (z : j ≤ r) (A : Age a u j) : False := by
  classical
  obtain ⟨k,W,l⟩ := L
  let F : Finset Ω := {a,u,k,j}
  have X := l.le.trans z
  obtain ⟨R,f,_,Q,_,A',_,e,_,_,_,H,_,_⟩ :=
    B.after_limit hreg U K M N h V m g D s W X (age_part hreg A le_rfl W.le l.le)
      F (by
        intro x i
        simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
        rcases i with rfl|rfl|rfl|rfl
        exacts [(g.trans m).le,A.le.trans z,X,z])
  have Y : j ∈ F := by simp [F]
  exact (e.ge.trans_lt (H.mono _ (by simp [F]) _ Y l)).not_ge
    (Q.blocks (A.map H (by simp [F]) (by simp [F]) Y) A'.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.after_reflect
