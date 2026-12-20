import LogicUnity.CrossRepo.JointPinsClosureInterval

/-!
# Arbitrarily long motion chains in every left neighbourhood

A stage-one motion gives a level and a nonzero limit strictly below
that level. In every left neighbourhood of the limit there are
arbitrarily long chains of motions at the same level. The proof
guards a pinned point below the neighbourhood during the usual
chain construction, then moves the entire chain below the limit.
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


def Moves (z t : Ω) (n : ℕ) (x : ℕ → Ω) : Prop :=
  ∀ i j, i < j → j ≤ n → Motion z t (x j) (x i)

theorem Moves.start (M : Moves d t n x) {i : ℕ} (j : i ≤ n) : x i ≤ x 0 := by
  rcases Nat.eq_zero_or_pos i with rfl|r
  · exact le_rfl
  exact (M 0 i r j).1.le

theorem Moves.prepend (M : Moves d t n x) (h : Motion d t (x 0) q) :
    Moves d t (n+1) (cons q x) := by
  rintro (_|i) (_|j) u v
  · omega
  · rcases Nat.eq_zero_or_pos j with rfl|r
    · exact h
    exact (M _ _ r (Nat.le_of_succ_le_succ v)).trans h
  · omega
  exact M _ _ (by omega) (by omega)

theorem Moves.map (M : Moves d t n x) {F : Finset Ω} {f : Ω → Ω}
    (V : PosCopy a b F f) (w : d ∈ F) (u : t ∈ F) (v : ∀ i ≤ n, x i ∈ F) :
    Moves (f d) (f t) n (f ∘ x) :=
  fun i j r s => (M i j r s).map V w (v _ s) (v _ (r.le.trans s)) u

theorem moves_above (M : Motion (o) S p q) (U : EndAt p t)
    (l : d < p) (P : PinnedBelowBelow S d) (n : ℕ) :
    ∃ x : ℕ → Ω, x 0 = p ∧ (∀ i ≤ n, d < x i) ∧ Moves (o) t n x := by
  classical
  have ts := U.below hreg
  induction n with
  | zero => exact ⟨fun _ => p,rfl,fun _ _ => l,by intro i j b h; omega⟩
  | succ n ih =>
    obtain ⟨x,e,g,T⟩ := ih
    have H := M.at_end hreg U ts
    have R := T.prepend (q:=q) (by rwa [e])
    let X := cons q x
    have v : ∀ i ≤ n+1, d < X i := by
      rintro (_|i) j
      · exact l.trans M.1
      exact g _ (Nat.le_of_succ_le_succ j)
    obtain ⟨A,m,b,h⟩ := pin_test (d:=(o)) P
    let F := insert (o) (insert t (A ∪ (Finset.range (n+2)).image X))
    have W (i) (j : i ≤ n+1) : X i ∈ F := by
      have r := Finset.mem_image_of_mem X (Finset.mem_range.mpr (Nat.lt_succ_of_le j))
      simp [F,r]
    have J : A ⊆ F := fun z u => by simp [F,u]
    obtain ⟨f,G,fo,fq,ft⟩ := M.fixed hreg U ts (F:=F) (by
      intro z w
      simp only [F,Finset.mem_insert,Finset.mem_union] at w
      rcases w with rfl|rfl|w|w
      · exact (M.lo.trans M.1).trans M.hi
      · exact ts
      · exact b _ w
      obtain ⟨i,r,rfl⟩ := Finset.mem_image.mp w
      exact (R.start (Nat.le_of_lt_succ (Finset.mem_range.mp r))).trans_lt M.hi)
    have r := R.map G (by simp [F]) (by simp [F]) W
    rw [fo,ft] at r
    exact ⟨f ∘ X,fq,fun _ j =>
      (h _ J f G).trans_lt (G.mono _ (J m) _ (W _ j) (v _ j)),r⟩

theorem moves_below (M : Motion (o) S p q) (U : EndAt p t)
    (I : OpenInterval S b c) (bp : b ≤ p) (pc : p < c)
    (l : d < b) (n : ℕ) : ∃ x : ℕ → Ω,
      (∀ i ≤ n, d < x i ∧ x i < b) ∧ Moves (o) t n x := by
  classical
  obtain ⟨v,dv,vb,P⟩ := I.left _ l
  obtain ⟨x,rfl,h,R⟩ := moves_above hreg M U (vb.trans_le bp) P n
  let A := insert (o) (insert t (insert v ((Finset.range (n+1)).image x)))
  have W (i) (j : i ≤ n) : x i ∈ A := by
    have r := Finset.mem_image_of_mem x (Finset.mem_range.mpr (Nat.lt_succ_of_le j))
    simp [A,r]
  have J : v ∈ A := by simp [A]
  have K : t ∈ A := by simp [A]
  have B : o ∈ A := by simp [A]
  have T : PinnedBelowBelow S t := by
    obtain ⟨_,_,g⟩ := U.2.1
    exact leastTop_pinnedBelowBelow g (U.below hreg)
  have pts := M.1.trans M.hi
  obtain ⟨f,G,L,Z⟩ := squeeze_with_pins hreg I.void (W 0 (Nat.zero_le _)) pc
    (by
      intro z w
      simp only [A,Finset.mem_insert] at w
      rcases w with rfl|rfl|rfl|w
      · exact M.lo.trans pts
      · exact U.below hreg
      · exact (vb.trans_le bp).trans pts
      obtain ⟨i,r,rfl⟩ := Finset.mem_image.mp w
      exact (R.start (Nat.le_of_lt_succ (Finset.mem_range.mp r))).trans_lt pts)
    {v,t} (by
      intro z w
      simp only [Finset.mem_insert,Finset.mem_singleton] at w
      rcases w with rfl|rfl
      exacts [P,T])
  have Q := (U.age hreg M.lo).map G B (W 0 (Nat.zero_le _)) K
  have ft := le_antisymm (Q.blocks U.2.1 (L.le.trans (bp.trans U.1))) (Z t (by simp))
  have Y := R.map G B K W
  rw [ft] at Y
  refine ⟨f ∘ x,fun i j => ⟨(dv.trans (Z v (by simp))).trans_lt
    (G.mono _ J _ (W _ j) (h i j)),(Y.start j).trans_lt L⟩,?_⟩
  intro i j r s
  have m := Y _ _ r s
  exact ⟨m.1,E_lower_param (botElem_le hreg _) m.2⟩

theorem gap_local_chains (gap : S < C) :
    ∃ b t, o < b ∧ b < t ∧ t < S ∧ EndAt b t ∧ PinNet S b ∧
      (∀ d < b, ∃ r, d < r ∧ r < b) ∧
      ∀ d < b, ∀ n, ∃ x : ℕ → Ω,
        (∀ i ≤ n, d < x i ∧ x i < b) ∧ Moves (o) t n x := by
  obtain ⟨p,q,m⟩ := gap_motion hreg gap
  obtain ⟨b,c,j,k,I⟩ := open_interval hreg m
  obtain ⟨t,U⟩ := endpoint hreg (m.1.trans m.hi)
  have u := m.end_lt U
  have E' : EndAt b t := by
    refine ⟨j.trans U.1,U.2.1,fun r h z => ?_⟩
    rcases le_or_gt p r with l|l
    · exact U.2.2 r h l
    obtain ⟨_,_,P⟩ := h
    exact (I.void r z (l.trans (m.1.trans k))
      (leastTop_pinnedBelowBelow P (l.trans (m.1.trans m.hi)))).elim
  exact ⟨b,t,I.positive hreg,j.trans_lt (m.1.trans u),U.below hreg,E',I.left,
    fun _ g => I.limit hreg g,fun _ g n => moves_below hreg m U I j (m.1.trans k) g n⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.moves_below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.gap_local_chains
