import LogicUnity.CrossRepo.ForeignItemsLimits
import LogicUnity.CrossRepo.ForeignItemsMoves
import LogicUnity.CrossRepo.ForeignItemsValue

namespace LogicUnity.CrossRepo.ForeignItems
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (emptyRegs)

/-- Evaluation after any stable ranked prefix. -/
theorem rank_append {R : Pat} {β : O} (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) β)
    (t : Roots) : HasRankRaw ((Cursor.mk R emptyRegs).read t) (β+t.eval.val) := by
  let c : Cursor := ⟨R,emptyRegs⟩
  have hc : Placed .roots .nil c := by
    refine ⟨?_,by simp,by simp,by simp,by simp⟩
    have h3 := c.start_ge
    change 0 < c.start ∧ 0 < c.start ∧ 0 < c.start ∧ 0 < c.start
    omega
  have plain : Term.Plain .roots := by
    simp [Term.Plain, LogicUnity.Lanes.AstraA3.Term.Plain]
  suffices H : ∀ α : O, ∀ n : ℕ, ∀ t : Roots, t.eval.val = α → t.delay 0 = n →
      HasRankRaw (c.read t) (β+t.eval.val) from H _ _ _ rfl rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hv hd
      rcases Term.classify .nil x with rfl | ⟨i,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
      · rw [Cursor.read_nil]; simpa only [Term.eval,add_zero,c,Cursor.front] using hr
      · have val := Term.node_leaf_val i
        have lt : i.eval.val < α := hv ▸ val ▸ lt_add_one _
        have rank := ihα _ lt _ i rfl rfl
        rw [val,← add_assoc,Cursor.read_leaf]
        apply HasRankRaw.succ
        · change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
          rw [case_node,if_pos rfl]
        · rwa [List.dropLast_concat]
      · obtain ⟨hk,hM⟩ := hm.raw hc hs
        have eq := hm.agree.1 plain
        have less : u.delay 0 < n := by have e := hm.decreases; change u.delay 0+1 = x.delay 0 at e; omega
        have rank := ihn _ less u (eq.symm.trans hv) rfl
        rw [eq]; exact .trans hk hM rank
      · obtain ⟨n,Q,hM,hk,hE⟩ := hl.raw c hc hs
        have conv := hl.converges.1 plain
        have total := conv.map (isNormal_add_right β)
        apply rank_of_moves hM
        rw [← total.2]
        exact .lim _ _ hk (fun m => hE (m+1)) (fun m => ihα _ (hv ▸ conv.1 (m+1)) _ _ rfl rfl)

/-- Exact raw rank including foreign atoms captured and relocated through units,
markers, and copy requests in every syntactically permitted position. -/
theorem Term.rank (t : Roots) : HasRankRaw t.rows t.eval.val := by
  have H := rank_append (R := []) (β := 0) (stable_of_local (by decide)) (.zero rfl) t
  simpa [Term.rows,Cursor.read,Cursor.extra,Cursor.start,Cursor.front,base] using H

theorem Term.rank_iff (t : Roots) (α : O) : HasRankRaw t.rows α ↔ α = t.eval.val :=
  ⟨fun h => hasRankRaw_unique h t.rank,fun h => h ▸ t.rank⟩

end LogicUnity.CrossRepo.ForeignItems

#print axioms LogicUnity.CrossRepo.ForeignItems.rank_append
#print axioms LogicUnity.CrossRepo.ForeignItems.Term.rank_iff

