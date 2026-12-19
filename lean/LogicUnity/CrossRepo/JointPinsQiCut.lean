import LogicUnity.CrossRepo.JointPinsOverlapClosure

/-!
# The first stage for the positive Qi rows is already their core

This uses JointPins.Act on strictly increasing lists, exactly the
order convention used in certificates. It is a reduct of the
original E structure. Nothing in the recursion for E changes.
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


variable {xs : List Ω} {l : ℕ}

omit [WellFoundedLT Ω] in
theorem inc_map (h : xs.Pairwise (· < ·)) (s : ∀ x ∈ xs, x ∈ F)
    (m : ∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q) :
    (xs.map f).Pairwise (· < ·) := by
  rw [List.pairwise_map,List.pairwise_iff_getElem]
  intro i j a b r
  exact m _ (s _ (List.getElem_mem a)) _ (s _ (List.getElem_mem b))
    (List.pairwise_iff_getElem.mp h i j a b r)

omit [WellFoundedLT Ω] in
theorem inc_range {N : ℕ}
    (h : ((List.range N).map x).Pairwise (· < ·)) {i j : ℕ}
    (l : i < j) (r : j < N) : x i < x j := by
  have u := List.pairwise_iff_getElem.mp (List.pairwise_map.mp h)
    i j (by simpa using l.trans r) (by simpa using r) l
  simpa using u

omit [WellFoundedLT Ω] in
theorem act_overlap (s : ((List.range (n+l+1)).map x).Pairwise (· < ·)) (v : 0 < l) :
    Overlap n x (fun i => x (i+l)) := by
  intro i t
  have b : i+1 ≤ i+l := by omega
  exact b.eq_or_lt.elim (fun r => (congrArg x r).le) fun r => (inc_range s r (by omega)).le

theorem act_sides (k : NoCross a) (t : xs.Pairwise (· < ·)) (e : JointPins.Act xs l) :
    (∀ p ∈ xs, p < a) ∨ (∀ p ∈ xs, a ≤ p) := by
  obtain ⟨v,n,x,rfl,w⟩ := e
  rcases lt_or_ge (x 0) a with r|r
  · left
    have s : x (n+l) < a := ((act_overlap t v).low w k r n le_rfl).2
    intro p j
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp j
    have b := Nat.le_of_lt_succ (List.mem_range.mp u)
    exact b.eq_or_lt.elim (fun z => (congrArg x z).trans_lt s)
      (fun z => (inc_range t z (Nat.lt_succ_self _)).trans s)
  right
  intro p j
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp j
  exact (Nat.zero_le i).eq_or_lt.elim (fun z => r.trans_eq (congrArg x z))
    (fun z => r.trans (inc_range t z (List.mem_range.mp u)).le)

def qiTests (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] : Tests Ω where
  keep F f := ∀ xs l, xs.Pairwise (· < ·) → JointPins.Act xs l →
    (∀ p ∈ xs, p ∈ F) → (xs.map f).Pairwise (· < ·) ∧ JointPins.Act (xs.map f) l
  restrict sub h xs l t e s := h xs l t e (fun _ i => sub (s _ i))
  comp := by
    intro F f g h v xs l t e s
    obtain ⟨u,w⟩ := h xs l t e s
    rw [←List.map_map]
    apply v _ _ u w
    intro p i
    obtain ⟨q,j,rfl⟩ := List.mem_map.mp i
    exact Finset.mem_image_of_mem _ (s _ j)
  of_E := by
    intro F f m k xs l t e s
    exact ⟨inc_map t s m,act_map k e s⟩

theorem qi_split : Splits (qiTests Ω) := by
  intro a F f v t xs l r e s
  rcases act_sides v r e with b|b
  · have u : xs.map (paste a f) = xs :=
      (List.map_congr_left (g:=id) (fun p j => if_pos (b p j))).trans (List.map_id _)
    rw [u]
    exact ⟨r,e⟩
  have u : xs.map (paste a f) = xs.map f :=
    List.map_congr_left (fun p j => if_neg (b p j).not_gt)
  rw [u]
  exact t xs l r e (fun p j => Finset.mem_filter.mpr ⟨s p j,b p j⟩)

theorem Placement.qi (v : Placement (overlapTests Ω) a F f) :
    Placement (qiTests Ω) a F f := by
  refine ⟨v.mono,v.bound,?_⟩
  intro xs l r e s
  refine ⟨inc_map r s v.mono,?_⟩
  obtain ⟨u,n,x,rfl,k⟩ := e
  have m (i) (j : i < n+l+1) : x i ∈ F :=
    s _ (List.mem_map.mpr ⟨i,List.mem_range.mpr j,rfl⟩)
  exact ⟨u,n,f ∘ x,List.map_map ..,(v.keep _ _ _ k (act_overlap r u)
    (fun i j => ⟨m i (by omega),m (i+l) (by omega)⟩)).1⟩

theorem qi_le_overlap (h : First (qiTests Ω) a) (v : First (overlapTests Ω) b) : a ≤ b := by
  apply h.2
  intro F
  obtain ⟨g,t⟩ := v.1 F
  exact ⟨g,t.qi⟩

theorem qi_closure (hreg : OmegaRegular Ω) :
    ∃ a, First (qiTests Ω) a ∧ Closes (qiTests Ω) a ∧
      IsLeast {b | Closes (qiTests Ω) b} a ∧ a ≤ (iterCore hreg 1).val := by
  obtain ⟨a,h⟩ := first_exists hreg (qiTests Ω)
  have c := close_split hreg h qi_split
  exact ⟨a,h,c,⟨c,fun _ d => h.2 (Closes.enough d)⟩,h.le_stage hreg⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.inc_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.inc_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.act_overlap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.act_sides
#print axioms LogicUnity.CrossRepo.JointPinsRoom.qi_split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Placement.qi
#print axioms LogicUnity.CrossRepo.JointPinsRoom.qi_le_overlap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.qi_closure
