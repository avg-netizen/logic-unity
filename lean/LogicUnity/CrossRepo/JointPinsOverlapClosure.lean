import LogicUnity.CrossRepo.JointPinsFirstCut

/-!
# Full parameter closure for overlapping rows of the joint-pin relation

A row overlaps when x(i+1) ≤ y(i) at each step. All the E tests in
its definition are still those of the original all-width relation.
Only which rows a finite diagram records is restricted.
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
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}


variable {R : Tests Ω}

def paste (a : Ω) (f : Ω → Ω) (p : Ω) := if p < a then p else f p

def Splits (R : Tests Ω) :=
  ∀ {a : Ω} {F : Finset Ω} {f : Ω → Ω}, NoCross a →
    R.keep (F.filter (a ≤ ·)) f → R.keep F (paste a f)

theorem close_split (hreg : OmegaRegular Ω) {R : Tests Ω} (h : First R a) (r : Splits R) :
    Closes R a := by
  classical
  intro F
  let L := F.filter (· < a)
  let G := F.filter (a ≤ ·)
  have hL : ∃ p < a, ∀ x ∈ L, x ≤ p := by
    rcases L.eq_empty_or_nonempty with v|v
    · exact ⟨botElem hreg,h.positive hreg,by simp [v]⟩
    exact ⟨L.max' v,(Finset.mem_filter.mp (L.max'_mem v)).2,
      fun x j => Finset.le_max' _ x j⟩
  obtain ⟨p,pa,l⟩ := hL
  obtain ⟨f,w,t⟩ := h.above (F:=G) pa (fun _ i => (Finset.mem_filter.mp i).2)
  have hi {y} (v : y ∈ F) (s : a ≤ y) : y ∈ G := Finset.mem_filter.mpr ⟨v,s⟩
  refine ⟨paste a f,⟨?_,?_,r h.no_cross w.keep⟩,fun _ _ u => if_pos u⟩
  · intro x i y j xy
    unfold paste
    split_ifs with m n n
    · exact xy
    · exact (l _ (Finset.mem_filter.mpr ⟨i,m⟩)).trans_lt (t _ (hi j (le_of_not_gt n)))
    · exact (m (xy.trans n)).elim
    exact w.mono _ (hi i (le_of_not_gt m)) _ (hi j (le_of_not_gt n)) xy
  intro x i
  unfold paste
  split_ifs with v
  · exact v
  exact w.bound _ (hi i (le_of_not_gt v))

def Overlap (n : ℕ) (x y : ℕ → Ω) := ∀ i < n, x (i+1) ≤ y i

theorem Overlap.low (t : Overlap n x y) (e : E n x y) (v : NoCross a) (b : x 0 < a) :
    ∀ i ≤ n, x i < a ∧ y i < a := by
  intro i l
  induction i with
  | zero => exact ⟨b,v _ _ _ e _ l b⟩
  | succ i k =>
    have q := (t i l).trans_lt (k (Nat.le_of_succ_le l)).2
    exact ⟨q,v _ _ _ e _ l q⟩

theorem row_high (e : E n x y) (b : a ≤ x 0) :
    ∀ i ≤ n, a ≤ x i ∧ a ≤ y i := by
  intro i j
  have q := b.trans ((Nat.zero_le i).eq_or_lt.elim
    (fun h => (congrArg x h).le) (fun h => (e.shape.left _ _ h j).le))
  exact ⟨q,q.trans (e.shape.le i j)⟩

def overlapTests (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] : Tests Ω where
  keep F f := ∀ n x y, E n x y → Overlap n x y → On F n x y →
    E n (f ∘ x) (f ∘ y) ∧ Overlap n (f ∘ x) (f ∘ y)
  restrict sub h n x y e o' s :=
    h n x y e o' (fun i j => ⟨sub (s _ j).1,sub (s _ j).2⟩)
  comp := by
    intro F f g h d n x y e t s
    obtain ⟨u,v⟩ := h _ _ _ e t s
    exact d _ _ _ u v (fun i j =>
      ⟨Finset.mem_image_of_mem _ (s i j).1,Finset.mem_image_of_mem _ (s i j).2⟩)
  of_E := by
    intro F f m b n x y e t s
    refine ⟨b _ _ _ e s,?_⟩
    intro i j
    exact (t i j).eq_or_lt.elim (fun q => (congrArg f q).le)
      (fun q => (m _ (s _ j).1 _ (s _ j.le).2 q).le)

theorem overlap_split : Splits (overlapTests Ω) := by
  intro a F f v u n x y e t s
  rcases lt_or_ge (x 0) a with b|b
  · have q := t.low e v b
    have l (i) (j : i ≤ n) : (paste a f ∘ x) i = x i := if_pos (q i j).1
    have r (i) (j : i ≤ n) : (paste a f ∘ y) i = y i := if_pos (q i j).2
    exact ⟨e.congr (fun i j => (l i j).symm) (fun i j => (r i j).symm),
      fun i j => (l _ j).le.trans ((t _ j).trans (r _ j.le).ge)⟩
  have q := row_high e b
  obtain ⟨w,k⟩ := u n x y e t (fun i j =>
    ⟨Finset.mem_filter.mpr ⟨(s i j).1,(q i j).1⟩,Finset.mem_filter.mpr ⟨(s i j).2,(q i j).2⟩⟩)
  have l (i) (j : i ≤ n) : (paste a f ∘ x) i = (f ∘ x) i := if_neg (q i j).1.not_gt
  have r (i) (j : i ≤ n) : (paste a f ∘ y) i = (f ∘ y) i := if_neg (q i j).2.not_gt
  exact ⟨w.congr (fun i j => (l i j).symm) (fun i j => (r i j).symm),
    fun i j => (l _ j).le.trans ((k _ j).trans (r _ j.le).ge)⟩

theorem overlap_closure (hreg : OmegaRegular Ω) :
    ∃ a, First (overlapTests Ω) a ∧ Closes (overlapTests Ω) a ∧
      IsLeast {b | Closes (overlapTests Ω) b} a ∧ a ≤ (iterCore hreg 1).val := by
  obtain ⟨a,h⟩ := first_exists hreg (overlapTests Ω)
  have c := close_split hreg h overlap_split
  exact ⟨a,h,c,⟨c,fun _ d => h.2 (Closes.enough d)⟩,h.le_stage hreg⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.close_split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Overlap.low
#print axioms LogicUnity.CrossRepo.JointPinsRoom.row_high
#print axioms LogicUnity.CrossRepo.JointPinsRoom.overlap_split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.overlap_closure
