import LogicUnity.CrossRepo.JointPinsRoom

/-!
# Absorbing all rows with a fixed low part

In a finite test fix all entries below stage one and put all other
entries in a full chart. A failed test must use a mixed row in which
a low coordinate actually moves. Each row can have its own width.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}

variable {A : Finset Ω} {g : Ω → Ω} (u : Supply Ω)

/-- Make every entry above the cut land on the chart, without putting any
entry already below the cut onto that chart. -/
structure HighCopy (s : Ω) (A : Finset Ω) (g : Ω → Ω) : Prop where
  mono : ∀ p ∈ A, ∀ q ∈ A, p < q → g p < g q
  fix : ∀ p ∈ A, p < s → g p = p
  bound : ∀ p ∈ A, g p < s
  realizes : ∀ (n : ℕ) (x y : ℕ → Ω), Shape n x y →
    (∀ i ≤ n, x i ∈ A ∧ y i ∈ A ∧ s ≤ x i) → E n (g ∘ x) (g ∘ y)

include u in
theorem high (A : Finset Ω) : ∃ g, HighCopy S A g := by
  classical
  let B := A.filter (· < S)
  have ex : ∃ p < S, ∀ z ∈ A, z < S → z ≤ p := by
    rcases B.eq_empty_or_nonempty with e|l
    · refine ⟨botElem hreg,stageOne_ne_bot hreg,?_⟩
      intro z a b
      have f : z ∈ B := Finset.mem_filter.mpr ⟨a,b⟩
      rw [e] at f
      simp at f
    exact ⟨B.max' l,(Finset.mem_filter.mp (B.max'_mem l)).2,fun z a b =>
      Finset.le_max' B z (Finset.mem_filter.mpr ⟨a,b⟩)⟩
  obtain ⟨p,b,l⟩ := ex
  obtain ⟨m,w,hm,hw,first,last⟩ := room hreg u b A.card
  let ix : Ω → Fin (m+1) := fun x =>
    ⟨(A.filter (· < x)).card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hm)⟩
  have io {x y} (a : x ∈ A) (e : x < y) : ix x < ix y := by
    apply Finset.card_lt_card
    refine ⟨fun _ z => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp z).1,
       (Finset.mem_filter.mp z).2.trans e⟩,?_⟩
    intro d
    have q := Finset.mem_filter.mp (d (Finset.mem_filter.mpr ⟨a,e⟩))
    exact lt_irrefl _ q.2
  let g : Ω → Ω := fun x => if x < S then x else w (ix x)
  have on {x} (h : S ≤ x) : g x = w (ix x) := if_neg h.not_gt
  have fix {x} (h : x < S) : g x = x := if_pos h
  have mono : ∀ z ∈ A, ∀ r ∈ A, z < r → g z < g r := by
    intro z a r _ e
    rcases lt_or_ge r S with L|L
    · rwa [fix L,fix (e.trans L)]
    rw [on L]
    rcases lt_or_ge z S with z'|z'
    · rw [fix z']
      exact (l z a z').trans_lt (first.trans_le (hw.1.monotone (Fin.zero_le _)))
    rw [on z']
    exact hw.1 (io a e)
  refine ⟨g,mono,fun _ _ e => fix e,?_,?_⟩
  · intro z _
    rcases lt_or_ge z S with L|L
    · rwa [fix L]
    rw [on L]
    exact (hw.1.monotone (Fin.le_last _)).trans_lt last
  intro n x y sh f
  apply in_chart hw
  · refine ⟨fun i j ij r => mono _ (f i (by omega)).1 _ (f j r).1 (sh.left _ _ ij r),
      fun i j ij r => mono _ (f i (by omega)).2.1 _ (f j r).2.1 (sh.right _ _ ij r),?_⟩
    intro i h
    exact (sh.le i h).eq_or_lt.elim (fun e => (congrArg g e).le)
      (fun e => (mono _ (f i h).1 _ (f i h).2.1 e).le)
  intro i h
  exact ⟨⟨_,(on (f i h).2.2).symm⟩,⟨_,(on ((f i h).2.2.trans (sh.le i h))).symm⟩⟩

theorem HighCopy.keeps (r : HighCopy S A g) (e : E n x y)
    (f : ∀ i ≤ n, x i ∈ A ∧ y i ∈ A)
    (l : S ≤ y n → ∀ i < n, y i < S → x i = y i) : E n (g ∘ x) (g ∘ y) := by
  have cross := fun i (hi : i ≤ n) => JointPinsStageTwoTest.E_lt_stageOne_iff hreg e hi
  rcases lt_or_ge (y n) S with L|L
  · have z (i) (h : i ≤ n) : y i < S :=
      (h.eq_or_lt.elim (fun d => (congrArg y d).le) (fun d => (e.shape.right _ _ d le_rfl).le)).trans_lt L
    exact e.congr (fun i h => (r.fix _ (f i h).1 ((cross i h).mpr (z i h))).symm)
      (fun i h => (r.fix _ (f i h).2 (z i h)).symm)
  have nd : ∃ j, S ≤ y j := ⟨n,L⟩
  let s := Nat.find nd
  have sn : s ≤ n := Nat.find_min' nd L
  have lo (i) (h : i < s) : y i < S := lt_of_not_ge (Nat.find_min nd h)
  have hi (i) (h : s ≤ i) (b : i ≤ n) : S ≤ x i := by
    apply le_of_not_gt
    intro q
    have a : S ≤ y s := Nat.find_spec nd
    have b' : y s ≤ y i := h.eq_or_lt.elim (fun e => (congrArg y e).le)
      (fun h => (e.shape.right _ _ h b).le)
    exact ((cross _ b).mp q).not_ge (a.trans b')
  rw [←Nat.add_sub_of_le sn]
  refine E_param_iter s (n-s) _ _ (fun i a => congrArg g (l L i (by omega) (lo i a)))
    (fun i j a b => r.mono _ (f i (by omega)).1 _ (f j (by omega)).1
      (e.shape.left _ _ a (by omega)))
    (fun i a => r.mono _ (f i (by omega)).1 _ (f s sn).1 (e.shape.left _ _ a sn)) ?_
  apply r.realizes _ (fun i => x (i+s)) (fun i => y (i+s))
  · exact ⟨fun i j a b => e.shape.left _ _ (by omega) (by omega),
      fun i j a b => e.shape.right _ _ (by omega) (by omega),
      fun i b => e.shape.le _ (by omega)⟩
  intro i h
  exact ⟨(f _ (by omega : i+s ≤ n)).1,(f _ (by omega : i+s ≤ n)).2,
    hi _ (by omega) (by omega)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.HighCopy.keeps
