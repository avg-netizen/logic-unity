import LogicUnity.CrossRepo.JointPinsClosureEdgeFailure

/-!
# A finite bound on the number of steps after an activated roof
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

def Span : ℕ → Ω → Ω → Prop
  | 0, s, t => s ≤ t
  | n+1, s, t => ∃ z, Span n s z ∧ z < t

omit [WellFoundedLT Ω] in
theorem Span.le (H : Span n a b) : a ≤ b := by
  induction n generalizing b with
  | zero => exact H
  | succ _ ih =>
    obtain ⟨z,G,L⟩ := H
    exact (ih G).trans L.le

omit [WellFoundedLT Ω] in
theorem Span.end_le (H : Span n a b) (g : b ≤ c) : Span n a c := by
  cases n with
  | zero => exact H.le.trans g
  | succ _ =>
    obtain ⟨z,G,L⟩ := H
    exact ⟨_,G,L.trans_le g⟩

omit [WellFoundedLT Ω] in
theorem Span.lower (H : Span n a b) (g : m ≤ n) : Span m a b := by
  induction n generalizing b with
  | zero => exact Nat.eq_zero_of_le_zero g ▸ H
  | succ n ih =>
    rcases g.eq_or_lt with e|l
    · exact e.symm ▸ H
    obtain ⟨z,G,L⟩ := H
    exact (ih G (Nat.le_of_lt_succ l)).end_le L.le

omit [WellFoundedLT Ω] in
theorem Span.length (H : Span n a b) (L : ¬Span (n+1) a b) : IterSucc n a b := by
  induction n generalizing b with
  | zero => exact H.le.eq_or_lt.resolve_right fun k => L ⟨a,le_rfl,k⟩
  | succ n ih =>
    obtain ⟨z,G,K⟩ := H
    exact ⟨z,ih G (fun W => L ⟨_,W,K⟩),K,fun t g h => L ⟨_,⟨_,G,g⟩,h⟩⟩

omit [WellFoundedLT Ω] in
theorem Span.support (H : Span n a b) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ b) ∧
      ∀ F, A ⊆ F → ∀ f : Ω → Ω, OrderOn F f → Span n (f a) (f b) := by
  classical
  induction n generalizing b with
  | zero =>
    refine ⟨{a,b},?_,?_⟩
    · intro z h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl
      exacts [H.le,le_rfl]
    intro F W f T
    exact H.le.eq_or_lt.elim (fun h => (congrArg f h).le)
      (fun h => (T _ (W (by simp)) _ (W (by simp)) h).le)
  | succ n ih =>
    obtain ⟨z,G,L⟩ := H
    obtain ⟨A,W,T⟩ := ih G
    refine ⟨insert z (insert b A),?_,?_⟩
    · intro y h
      simp only [Finset.mem_insert] at h
      rcases h with rfl|rfl|h
      exacts [L.le,le_rfl,(W _ h).trans L.le]
    intro F U f J
    exact ⟨_,T _ (fun _ i => U (by simp [i])) _ J,J _ (U (by simp)) _ (U (by simp)) L⟩

def AfterBound (n : ℕ) (a v : Ω) :=
  ∀ s x y k, Motion a s x y → Span n s k → k < v → Age a s k → False

theorem AfterBound.weaken (H : AfterBound m a v) (g : m ≤ n) :
    AfterBound n a v :=
  fun _ _ _ _ M s => H _ _ _ _ M (s.lower g)

theorem AfterBound.transport (D : AfterBound n a w) (A : Age a w v) :
    AfterBound n a v := by
  classical
  intro s x y k M h g T
  obtain ⟨L,B,J⟩ := h.support
  let F : Finset Ω := {a,x,y,s,k} ∪ L
  have p := h.le.trans_lt g
  obtain ⟨f,H⟩ := A.respond F (by
    intro u m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [T.lo.trans p,M.1.trans (M.hi.trans p),M.hi.trans p,p,g,(B _ m).trans_lt g])
  have Q : PosCopy w a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : s ∈ F := by simp [F]
  have K : k ∈ F := by simp [F]
  have G := M.map Q X (by simp [F]) (by simp [F]) Y
  have R := T.map Q X Y K
  have E : f a = a := H.pin 0 (by decide) X
  rw [E] at G R
  exact D _ _ _ _ G (J _ (fun _ i => by simp [F,i]) _ Q.mono) (Q.bound _ K) R

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Span.le
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Span.end_le
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Span.lower
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Span.length
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Span.support
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterBound.weaken
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterBound.transport
