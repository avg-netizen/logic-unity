import LogicUnity.CrossRepo.JointPinsClosureRestoreLast

/-!
# Finite successor intervals and predecessor tests

We will reset the entire interval of finite successors together.
A finite test can always be closed under immediate predecessors.
This lets each copy compare every finite gap from q.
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


open JointPinsFiniteGapRigidity
variable {F : Finset Ω} {f : Ω → Ω} {r : Ω}

def FiniteLayer (q a : Ω) := ∃ m, IterSucc m q a

def ClosePred (F : Finset Ω) := ∀ z ∈ F, ∀ b, b ⋖ z → b ∈ F

omit [WellFoundedLT Ω] in
theorem FiniteLayer.base (q : Ω) : FiniteLayer q q :=
  ⟨0,iterSucc_zero.mpr rfl⟩

omit [WellFoundedLT Ω] in
theorem FiniteLayer.le (D : FiniteLayer q a) : q ≤ a :=
  D.elim fun _ h => iterSucc_le h

omit [WellFoundedLT Ω] in
theorem FiniteLayer.next (D : FiniteLayer q a) (s : a ⋖ b) : FiniteLayer q b :=
  D.elim fun m h => ⟨m+1,a,h,s⟩

omit [WellFoundedLT Ω] in
theorem FiniteLayer.lower (D : FiniteLayer q a) (l : q ≤ b) (u : b ≤ a) :
    FiniteLayer q b := by
  obtain ⟨m,d⟩ := D
  induction m generalizing a with
  | zero =>
    obtain rfl := iterSucc_zero.mp d
    exact le_antisymm l u ▸ FiniteLayer.base q
  | succ m ih =>
    rcases u.eq_or_lt with rfl|u
    · exact ⟨_,d⟩
    obtain ⟨r,j,s⟩ := d
    exact ih (s.le_of_lt u) j

omit [WellFoundedLT Ω] in
theorem ClosePred.interval (C' : ClosePred F) (D : FiniteLayer q a) (A : a ∈ F)
    (l : q ≤ b) (u : b ≤ a) : b ∈ F := by
  obtain ⟨m,d⟩ := D
  induction m generalizing a with
  | zero =>
    obtain rfl := iterSucc_zero.mp d
    exact (le_antisymm l u) ▸ A
  | succ m ih =>
    rcases u.eq_or_lt with rfl|u
    · exact A
    obtain ⟨r,j,s⟩ := d
    exact ih (C' _ A _ s) (s.le_of_lt u) j

omit [WellFoundedLT Ω] in
theorem ClosePred.lower (C' : ClosePred F) (D : FiniteLayer q a) (A : a ∈ F)
    (M : OrderOn F f) (Q : f q = q) : a ≤ f a :=
  D.elim fun _ h => through_steps h M (fun _ j k => C'.interval D A j k) Q.ge

theorem close_single (a : Ω) :
    ∃ F : Finset Ω, a ∈ F ∧ ClosePred F ∧ ∀ z ∈ F, z ≤ a := by
  classical
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases H : ∃ b, b ⋖ a
    · obtain ⟨b,s⟩ := H
      obtain ⟨B,K,D,L⟩ := ih _ s.lt
      refine ⟨insert a B,Finset.mem_insert_self _ _,?_,?_⟩
      · intro z m u k
        rcases Finset.mem_insert.mp m with rfl|m
        · have h := le_antisymm (s.le_of_lt k.lt) (k.le_of_lt s.lt)
          exact Finset.mem_insert_of_mem (h.symm ▸ K)
        exact Finset.mem_insert_of_mem (D _ m _ k)
      intro z m
      exact (Finset.mem_insert.mp m).elim (fun h => h.le) (fun m => (L _ m).trans s.le)
    refine ⟨{a},by simp,?_,by simp⟩
    intro z m u k
    obtain rfl := Finset.mem_singleton.mp m
    exact (H ⟨u,k⟩).elim

theorem close_test (F : Finset Ω) :
    ∃ G : Finset Ω, F ⊆ G ∧ ClosePred G ∧ ∀ z ∈ G, ∃ u ∈ F, z ≤ u := by
  classical
  choose A B L D using close_single (Ω:=Ω)
  refine ⟨F.biUnion A,fun z m => Finset.mem_biUnion.mpr ⟨z,m,B z⟩,?_,?_⟩
  · intro z m u k
    obtain ⟨w,j,r⟩ := Finset.mem_biUnion.mp m
    exact Finset.mem_biUnion.mpr ⟨w,j,L _ z r _ k⟩
  intro z m
  obtain ⟨w,j,r⟩ := Finset.mem_biUnion.mp m
  exact ⟨w,j,D _ z r⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.close_test
