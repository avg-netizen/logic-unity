import LogicUnity.CrossRepo.DeepRequestsMoves
import LogicUnity.CrossRepo.DeepRequestsLimits
import LogicUnity.CrossRepo.DeepRequestsDelay

/-! The exact rank theorem of the request grammar, relative to a valuation
(generated from `DeepItemsRank`). Any valuation of scoped root terms satisfying the
four local laws (empty, leaf, move, limit) is the raw rank. The rank is unique, so
at most one lawful valuation exists on scoped terms. Exhibiting one is the value
conjecture of A-R994 section 4; it is not done here. -/
namespace LogicUnity.CrossRepo.DeepRequests
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (emptyRegs Approaches)

/-- No frame level is in scope at the roots. -/
def Top : ℕ → Prop := fun _ => False

/-- The local laws that pin a valuation of root terms to the raw rank. -/
structure Lawful (V : Roots → Ordinal.{0}) : Prop where
  nil : V .nil = 0
  leaf : ∀ i : Roots, i.Ok Top 0 → V (.node i .nil) = V i + 1
  move : ∀ t u : Roots, Term.Move [] none t u → t.Ok Top 0 → V u = V t
  lim : ∀ (t : Roots) (f : ℕ → Roots), Term.Lim t f → t.Ok Top 0 →
    Approaches (fun m => V (f m)) (V t)

/-- Evaluation after any stable ranked prefix. -/
theorem rank_append {V : Roots → Ordinal.{0}} (hV : Lawful V) {R : Pat} {β : Ordinal.{0}}
    (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) β)
    (t : Roots) (ht : t.Ok Top 0) : HasRankRaw ((Cursor.mk R emptyRegs []).read t) (β+V t) := by
  let c : Cursor := ⟨R,emptyRegs,[]⟩
  have hb : c.Bounded := by
    have h3 := c.start_ge
    refine ⟨?_,by simp [c]⟩
    change 0 < c.start ∧ 0 < c.start ∧ 0 < c.start ∧ 0 < c.start
    omega
  have hc : Placed .roots [] none Top c :=
    ⟨⟨hb,by simp [c],by simp,fun _ => rfl,by simp,by simp,by simp⟩,rfl,
      fun r h => by simp at h,fun _ h => h.elim,by simp,by simp,by simp⟩
  have hctx : Ctx .roots [] none Top := Ctx.root
  suffices H : ∀ α : Ordinal.{0}, ∀ n : ℕ, ∀ t : Roots, t.Ok Top 0 → V t = α →
      t.delay [] none = n → HasRankRaw (c.read t) (β+V t) from H _ _ _ ht rfl rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hx hv hd
      rcases Term.classify (fs := []) (own := none) x hx (fun r h => h.elim) (by simp) with
        rfl | ⟨i,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
      · rw [Cursor.read_nil,hV.nil,add_zero]; exact hr
      · have hi : i.Ok Top 0 := hx.1
        have val := hV.leaf i hi
        have lt : V i < α := hv ▸ val ▸ lt_add_one _
        have rank := ihα _ lt _ i hi rfl rfl
        rw [val,← add_assoc,Cursor.read_leaf]
        apply HasRankRaw.succ
        · change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
          rw [case_node,if_pos rfl]
        · rwa [List.dropLast_concat]
      · obtain ⟨k,_,hM⟩ := hm.raw hc hx hs
        have eq := hV.move x u hm hx
        have less : u.delay [] none < n := by
          have e := hm.decreases hctx hx
          simp only [delays,List.foldl_nil] at e
          omega
        have rank := ihn _ less u (hm.ok hctx hx) (eq.trans hv) rfl
        rw [← eq]; exact rank_of_moves hM rank
      · obtain ⟨hk,hE⟩ := hl.raw c hb
        have conv := hV.lim x f hl hx
        have total := conv.map (isNormal_add_right β)
        rw [← total.2]
        exact .lim _ _ hk (fun m => hE (m+1))
          (fun m => ihα _ (hv ▸ conv.1 (m+1)) _ _ (hl.ok hx (m+1)) rfl rfl)

/-- **Exact rank theorem, relative to a lawful valuation.** -/
theorem Term.rank {V : Roots → Ordinal.{0}} (hV : Lawful V) (t : Roots) (ht : t.Ok Top 0) :
    HasRankRaw t.rows (V t) := by
  have H := rank_append hV (R := []) (β := 0) (stable_of_local (by decide)) (.zero rfl) t ht
  simpa [Term.rows,Cursor.read,Cursor.extra,Cursor.start,Cursor.front,base] using H

theorem Term.rank_iff {V : Roots → Ordinal.{0}} (hV : Lawful V) (t : Roots) (ht : t.Ok Top 0)
    (α : Ordinal.{0}) : HasRankRaw t.rows α ↔ α = V t :=
  ⟨fun h => hasRankRaw_unique h (t.rank hV ht),fun h => h ▸ t.rank hV ht⟩

/-- Two lawful valuations agree on every scoped root term. -/
theorem Lawful.unique {V W : Roots → Ordinal.{0}} (hV : Lawful V) (hW : Lawful W) (t : Roots)
    (ht : t.Ok Top 0) : V t = W t :=
  hasRankRaw_unique (t.rank hV ht) (t.rank hW ht)

end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Term.rank
#print axioms LogicUnity.CrossRepo.DeepRequests.Lawful.unique
