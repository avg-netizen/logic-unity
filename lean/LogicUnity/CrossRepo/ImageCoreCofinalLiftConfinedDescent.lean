import LogicUnity.CrossRepo.ImageCoreCofinalLiftConfinedReflection

/-!
# The terminal type at the next cut contains all later types

There is no hypothesis on the later roof. The same conclusion
holds at every subsequent p with floors fixing d through all
the intervening points. Thus a unit loss at the first cut
gives this downward transfer at all its finite successors.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


variable (reg : Reg Ω)
local notation "T" => stepUp reg d

theorem NextCut.descends (s : NextCut d x) (xp : x ≤ p)
    (fl : ∀ t, x ≤ t → t < p → Floor T z t) : DescendsTo d x z p := by
  induction p using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h p ih =>
    intro y py yz xs l lo v
    rcases py.eq_or_lt with rfl|lt
    · exact v
    by_cases e : ∀ a ∈ xs, T ≤ a
    · exact (s.transfer reg xp py (xp.trans_lt lt) yz fl
        (fun _ i j => ih _ j i (fun _ a b => fl _ a (b.trans j)))).down
        s.right xp (fun _ i => ⟨e _ i,(lo _ i).2⟩) v
    rcases lt_or_ge (xs ++ [y]).length (l+2) with n|n
    · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
        (shape_smaller (fact_shape v) (fun _ i => (lo _ i).2.trans_le xp))
    push Not at e
    obtain ⟨a,i,at'⟩ := e
    have da := (lo _ i).1.eq_of_not_lt fun o => (cov_step reg d).2 o at'
    obtain ⟨k,u,rfl⟩ := List.mem_iff_getElem.mp i
    have ll : l < xs.length := by simp at n;omega
    have first : xs[0] = d :=
      le_antisymm ((low_of_at (List.pairwise_append.mp (fact_shape v).1).1 u
        (Nat.zero_le _) le_rfl).trans da.ge) (lo _ (List.getElem_mem _)).1
    have sp := Cut.sparse s.left
    rw [← first] at sp
    have z := (sparse_row v n List.getLast?_concat
      (by rwa [List.getElem_append_left (show 0 < xs.length by omega)])).2
    rw [List.getElem_append_left ll] at z
    exact (z.2 ((lo _ (List.getElem_mem ll)).2.trans_le xp) lt).elim

include reg in
theorem NextCut.down (s : NextCut d x) (xy : x ≤ y)
    (lo : ∀ a ∈ xs, d ≤ a ∧ a < x) (v : Fact (xs ++ [y]) l) : Fact (xs ++ [x]) l :=
  s.descends reg le_rfl (fun _ i j => (j.not_ge i).elim) _ xy le_rfl _ _ lo v

theorem UnitLoss.floor (v : UnitLoss reg a p) (z : Ω) : Floor a z p := by
  obtain ⟨F,l,i,k⟩ := v.guard reg
  exact ⟨F,l,i,fun _ w _ => k _ w⟩

theorem NextCut.later (s : NextCut d x) (u : UnitLoss reg T x)
    (l : x ≤ p) (k : p ≤ crest reg x) : DescendsTo d x z p :=
  s.descends reg l (fun _ i j => (u.floor reg z).before_crest reg i (j.trans_le k))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.descends
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.down
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.later
