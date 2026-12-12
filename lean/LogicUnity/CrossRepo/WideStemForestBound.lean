import LogicUnity.CrossRepo.WideStemForestRank
import LogicUnity.CrossRepo.RawRankBound

/-! All the ordered-forest reductions consume raw states
but do not add to a common bound on the Qi ranks. -/
namespace LogicUnity.CrossRepo.WideStemForest

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideOuterHeadBody WideOuterHeadRank RawBLPWellFormed
open LogicUnity.CrossRepo.RawLiteralReach RawMacroLeaves RawRankBound

theorem bounded_forest {h d : ℕ} {β : Ordinal.{0}} (C : Body h d) {root : Pat} (v : Valid root)
    (baseRanks : ∀ D : Body h d,C.reads D→Reaches root D.prefix→Bounded β D.prefix) :
    ∀ W (D : Body h d),C.reads D→
      (Reaches root (closed D W)→Bounded β (closed D W)) ∧
      ∀ F : Focus,W=F.plug (Wood.leaf 0)→Reaches root (marked D F)→Bounded β (marked D F) := by
  let R := InvImage (fun x y : Ordinal.{0}=>x<y) value
  have wf : WellFounded R := InvImage.wf value Ordinal.lt_wf
  intro W
  induction W using wf.induction with
  | h W ih =>
    intro D tracked
    have gates (F : Focus) (shape : W=F.plug (Wood.leaf 0)) (path : Reaches root (marked D F)) :
        Bounded β (marked D F) := by
      apply bound_openings (marked_limit D F)
      intro m
      cases F with
      | root L =>
        obtain ⟨U,read,e⟩ := root_gate D L (reaches_valid path v) m
        have got := path.trans (Reaches.openAt (marked_limit D (.root L)) e)
        have keeps := Body.reads_trans tracked read
        have less : R L W := by
          rw [shape]
          exact leaf_strict L
        exact ⟨_,e,(ih L less U keeps).1 got⟩
      | child outer k K =>
        have e := internal_gate D outer k K m
        have got := path.trans (Reaches.openAt (marked_limit D (.child outer k K)) e)
        let L := outer.plug (Wood.nil.rep k K (2^(m+1)))
        have less : R L W := by
          rw [shape]
          exact focus_strict outer (gate_payment .nil k K _)
        exact ⟨_,e,(ih L less D tracked).1 got⟩
    refine ⟨?_,gates⟩
    intro path
    by_cases nil : W=.nil
    · subst W
      have state : closed D .nil=D.prefix := by simp [closed,emit]
      rw [state] at path ⊢
      exact baseRanks D tracked path
    · obtain ⟨F,k,e⟩ := leaf_focus W nil
      rw [e] at path ⊢
      cases k with
      | zero =>
        have r := first_close D F
        exact replay_bound r (gates F e (path.trans (replay_reaches r)))
      | succ k =>
        have r := stem_close D F k
        let K := F.plug (.snoc .nil k (Wood.leaf k))
        have less : R K W := by
          rw [e]
          exact focus_strict F (stem_payment .nil k)
        exact replay_bound r ((ih K less D tracked).1 (path.trans (replay_reaches r)))

theorem bounded_marked {h d : ℕ} {β : Ordinal.{0}} (C : Body h d) (F : Focus)
    (v : Valid (marked C F))
    (baseRanks : ∀ D : Body h d,C.reads D→Reaches (marked C F) D.prefix→Bounded β D.prefix) :
    Bounded β (marked C F) :=
  (bounded_forest C v baseRanks _ C C.reads_rfl).2 F rfl (.refl _)

end LogicUnity.CrossRepo.WideStemForest
