import LogicUnity.CrossRepo.DotWitnessReverseLeast
import LogicUnity.CrossRepo.RealizeCompletionRaise

namespace LogicUnity.CrossRepo.DotWitnessReverseRoofDuel

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RealizeQiUniversality RealizeAbstractTables 
open RealizeTapeRecognition RealizeTapePointwise RealizeCompletion RoadmapFront
open DotWitnessReverseLeast

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {H : Leveled} {P : Pat} {k : ℕ} {is us : List ℕ} {p q : ℕ}

def roof (is : List ℕ) (p : ℕ) : List ℕ := is ++ [p]

theorem roof_compare (is : List ℕ) (L : p ≤ q) : roof is p ⊑ roof is q := by
  induction is with
  | nil => exact .cons L .nil
  | cons _ _ ih => exact .cons le_rfl ih

theorem read_roof (I : is.length = k+2) : read (roof is p) (k+2) = p := by
  have B : k+2 < (roof is p).length := by simp [roof,I]
  rw [read_pos B]
  simp [roof,List.getElem_append_right,I]

/-- With no following rows or labels, every increase of the last
coordinate preserves every already feasible reply exactly. -/
theorem terminal_raise_to (s : Step P k) (I : is.length = k+2)
    (X : Admitted P (roof is p)) (F : s.Feasible H (roof is p) us) (L : p ≤ q) :
    Admitted P (roof is q) ∧ s.Feasible H (roof is q) us := by
  rcases L.eq_or_lt with rfl | L
  · exact ⟨X,F⟩
  let E := initial H
  obtain ⟨v,C,Q⟩ := jump H L
  let g := term E (root H) v
  have Cg : E.crit g = p := C
  have Qg : E.act g p = q := Q
  have First (x : ℕ) (M : x ∈ is) : x < p :=
    (List.pairwise_append.mp X.sorted).2.2 _ M _ (List.mem_singleton_self _)
  have Same : is.map (E.act g) = is :=
    (List.map_congr_left (g := id) fun x M => E.crit_fix g x (Cg.symm ▸ First x M)).trans
      (List.map_id is)
  have Map : (roof is p).map (E.act g) = roof is q := by
    simp only [roof,List.map_append,List.map_cons,List.map_nil,Same,Qg]
  have Z := map_admitted X g
  have G := s.keep_replies X F g (Cg.trans (read_roof I).symm)
  exact ⟨Map ▸ Z,Map ▸ G⟩

def Pair (H : Leveled) (P : Pat) (k : ℕ) (s : Step P k) (is : List ℕ) (p r : ℕ) : Prop :=
  Admitted P (roof is p) ∧ s.Feasible H (roof is p) [r]

/-- Compare only the least old roof and the least reply over all roofs.
If the latter first appears strictly above the former, and the old
prefix cannot decrease in the dominance box, reverse projection
fails. The feasible completed chart with that least reply exists;
no universal obstruction across every exact old reply fiber is needed. -/
theorem fails_at_two_roofs (s : Step P k)
    (OldMin : ∀ p', Admitted P (roof is p') → p ≤ p')
    {r : ℕ} (X : Pair H P k s is q r) (Y : Admitted P (roof is p))
    (MinReply : ∀ p' r', Pair H P k s is p' r' → r ≤ r')
    (Missing : ¬ s.Feasible H (roof is p) [r])
    (Locked : ∀ ys, Admitted P ys → ys ⊑ roof is q → ∃ p', ys = roof is p') :
    ¬ Descends H P k := by
  apply failure_from_least_in_box s X.1 Y
  · intro y Y' L
    obtain ⟨p',rfl⟩ := Locked y Y' L
    exact roof_compare is (OldMin _ Y')
  · exact X.2
  · intro v V L
    have Len : v.length = 1 := V.len.trans X.2.len.symm
    obtain ⟨r',rfl⟩ := List.length_eq_one_iff.mp Len
    have upper : r' ≤ r := by
      have A := (List.forall₂_iff_get.mp L).2 0 (by simp) (by simp)
      exact A
    have eq : r'=r := le_antisymm upper (MinReply p r' ⟨Y,V⟩)
    exact Missing (eq ▸ V)

/-- If the best reply is available at the least roof, it dominates
the fibers at every roof in this face, without assuming other
coordinates are individually minimized. -/
theorem best_reply_at_first_roof_dominates (s : Step P k)
    (OldMin : ∀ p', Admitted P (roof is p') → p ≤ p')
    {r : ℕ} (Z : Pair H P k s is p r)
    (MinReply : ∀ p' r', Pair H P k s is p' r' → r ≤ r')
    (One : (ask P k).length = 1)
    (Q : Admitted P (roof is q)) (G : s.Feasible H (roof is q) us) :
    splice P k (roof is p) [r] ⊑ splice P k (roof is q) us := by
  obtain ⟨r',rfl⟩ := List.length_eq_one_iff.mp (G.len.trans One)
  have T := (s.compare (s.lift Z.1 Z.2).length (s.lift Q G).length).mpr
  apply T
  rw [s.project_splice Z.1.length,s.project_splice Q.length,
    s.replies_splice _ Z.2.len,s.replies_splice _ G.len]
  exact ⟨roof_compare is (OldMin q Q),.cons (MinReply q r' ⟨Q,G⟩) .nil⟩

#print axioms terminal_raise_to
#print axioms fails_at_two_roofs
#print axioms best_reply_at_first_roof_dominates

end LogicUnity.CrossRepo.DotWitnessReverseRoofDuel
