import LogicUnity.CrossRepo.DeepRequestsBlock

/-! One-sided rank theorems for the request grammar (note
`I1-GAIN2-BOUND-draft.md`).

`DeepRequestsRank` pins a *lawful* valuation (empty, leaf, move and limit laws with
equality and strict convergence) to the raw rank. Here each law is split into its two
inequalities.

* `SubLawful P V`: on a class `P` of root terms closed under moves, limit children and
  leaf predecessors, `V nil = 0`, a leaf adds at most 1, a move does not decrease `V`,
  and the value of a limit is at most the supremum of the values of its children (the
  children may overshoot). Then `V t ≤ rank t` (`Term.rank_ge`), so
  `V blockRoot ≤ gain 2` (`Block.ge_of_subLawful`).
* `SupLawful P V`: the reverse inequalities. Then `rank t ≤ V t` (`Term.rank_le`).

The proof is by induction on the derivation of the raw rank, not on `V`: a sub-lawful
valuation may assign a limit child a value above its parent, so `V` is not a
termination measure. -/
namespace LogicUnity.CrossRepo.DeepRequests
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (emptyRegs Approaches)

/-- The four laws as lower-bound inequalities, on a class `P` of scoped root terms. -/
structure SubLawful (P : Roots → Prop) (V : Roots → Ordinal.{0}) : Prop where
  move_mem : ∀ t u : Roots, P t → Term.Move [] none t u → t.Ok Top 0 → P u
  lim_mem : ∀ (t : Roots) (f : ℕ → Roots), P t → Term.Lim t f → t.Ok Top 0 → ∀ m, P (f m)
  leaf_mem : ∀ i : Roots, P (.node i .nil) → P i
  nil : V .nil = 0
  leaf : ∀ i : Roots, P (.node i .nil) → i.Ok Top 0 → V (.node i .nil) ≤ V i + 1
  move : ∀ t u : Roots, P t → Term.Move [] none t u → t.Ok Top 0 → V t ≤ V u
  lim : ∀ (t : Roots) (f : ℕ → Roots), P t → Term.Lim t f → t.Ok Top 0 →
    V t ≤ ⨆ m : ℕ, V (f (m+1))

/-- The four laws as upper-bound inequalities. -/
structure SupLawful (P : Roots → Prop) (V : Roots → Ordinal.{0}) : Prop where
  move_mem : ∀ t u : Roots, P t → Term.Move [] none t u → t.Ok Top 0 → P u
  lim_mem : ∀ (t : Roots) (f : ℕ → Roots), P t → Term.Lim t f → t.Ok Top 0 → ∀ m, P (f m)
  leaf_mem : ∀ i : Roots, P (.node i .nil) → P i
  nil : V .nil = 0
  leaf : ∀ i : Roots, P (.node i .nil) → i.Ok Top 0 → V i + 1 ≤ V (.node i .nil)
  move : ∀ t u : Roots, P t → Term.Move [] none t u → t.Ok Top 0 → V u ≤ V t
  lim : ∀ (t : Roots) (f : ℕ → Roots), P t → Term.Lim t f → t.Ok Top 0 →
    (⨆ m : ℕ, V (f (m+1))) ≤ V t

/-- A lawful valuation is sub- and sup-lawful on every class closed under the steps. -/
theorem Lawful.subLawful {V : Roots → Ordinal.{0}} (hV : Lawful V) :
    SubLawful (fun t => t.Ok Top 0) V where
  move_mem _ _ ht h _ := h.ok Ctx.root ht
  lim_mem _ _ ht h _ m := h.ok ht m
  leaf_mem _ h := h.1
  nil := hV.nil
  leaf i _ hi := (hV.leaf i hi).le
  move t u _ h ht := (hV.move t u h ht).ge
  lim t f _ h ht := (hV.lim t f h ht).2.ge

private theorem moves_succ_case {n : ℕ} {p q : Pat} (h : moves (n+1) p = some q) :
    Raw.case p = .M := by
  simp only [moves] at h
  split at h
  · assumption
  · contradiction

private theorem moves_succ_next {n : ℕ} {p q r : Pat} (h : moves (n+1) p = some q)
    (hM : M p = some r) : moves n r = some q := by
  simp only [moves] at h
  split at h
  · rw [hM] at h; exact h
  · contradiction

private theorem moves_case {n : ℕ} {p q : Pat} (h : moves n p = some q) (hc : Raw.case p ≠ .M) :
    p = q := by
  cases n with
  | zero => exact Option.some.inj h
  | succ n => exact (hc (moves_succ_case h)).elim

/-- The actual ranks propagate forward along M calls. -/
theorem rank_moves {p q : Pat} {n : ℕ} {α : Ordinal.{0}} (h : moves n p = some q)
    (hp : HasRankRaw p α) : HasRankRaw q α := by
  induction n generalizing p with
  | zero => exact Option.some.inj h ▸ hp
  | succ n ih =>
    have hc := moves_succ_case h
    cases hp with
    | zero h' => rw [hc] at h'; cases h'
    | del h' _ => rw [hc] at h'; cases h'
    | succ h' _ => rw [hc] at h'; cases h'
    | lim _ _ h' _ _ => rw [hc] at h'; cases h'
    | trans _ hM hq => exact ih (moves_succ_next h hM) hq

section
variable {P : Roots → Prop} {V : Roots → Ordinal.{0}} {R : Pat} {β : Ordinal.{0}}

private theorem setup (R : Pat) :
    (Cursor.mk R emptyRegs []).Bounded ∧ Placed .roots [] none Top (Cursor.mk R emptyRegs []) := by
  let c : Cursor := ⟨R,emptyRegs,[]⟩
  have hb : c.Bounded := by
    have h3 := c.start_ge
    refine ⟨?_,by simp [c]⟩
    change 0 < c.start ∧ 0 < c.start ∧ 0 < c.start ∧ 0 < c.start
    omega
  exact ⟨hb,⟨⟨hb,by simp,by simp,fun _ => rfl,by simp,by simp,by simp⟩,rfl,
      fun r h => by simp at h,fun _ h => h.elim,by simp,by simp,by simp⟩⟩

/-- **Lower bound after a stable ranked prefix.** -/
theorem rank_ge_append (hV : SubLawful P V) (hs : Stable (base ++ R))
    (hr : HasRankRaw (base ++ R) β) :
    ∀ (p : Pat) (γ : Ordinal.{0}), HasRankRaw p γ → HasRankRaw p γ →
      ∀ (n : ℕ) (t : Roots), P t → t.Ok Top 0 →
        moves n p = some ((Cursor.mk R emptyRegs []).read t) → β + V t ≤ γ := by
  let c : Cursor := ⟨R,emptyRegs,[]⟩
  obtain ⟨hb,hc⟩ := setup R
  have hctx : Ctx .roots [] none Top := Ctx.root
  -- the empty term: the rank is that of the prefix
  have nilCase : ∀ (p : Pat) (γ : Ordinal.{0}) (n : ℕ), HasRankRaw p γ →
      moves n p = some (c.read (.nil : Roots)) → β + V .nil ≤ γ := by
    intro p γ n h hm
    rw [Cursor.read_nil] at hm
    have e := hasRankRaw_unique h (rank_of_moves hm hr)
    rw [hV.nil,add_zero,e]
  intro p γ h1
  induction h1 with
  | @zero p hk =>
    intro h2 n t hP ht hm
    rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
    · exact nilCase _ _ _ h2 hm
    · have e := moves_case hm (by rw [hk]; decide)
      have hc' : Raw.case (c.read (Term.node i .nil)) = .successor := by
        rw [Cursor.read_leaf]
        change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
        rw [case_node,if_pos rfl]
      rw [← e,hk] at hc'; cases hc'
    · have e := moves_case hm (by rw [hk]; decide)
      obtain ⟨k,kpos,hM⟩ := hmv.raw hc ht hs
      obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      have := moves_succ_case hM
      rw [← e,hk] at this; cases this
    · have e := moves_case hm (by rw [hk]; decide)
      have := (hl.raw c hb).1
      rw [← e,hk] at this; cases this
  | @del p α hk _ _ =>
    intro h2 n t hP ht hm
    rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
    · exact nilCase _ _ _ h2 hm
    · have e := moves_case hm (by rw [hk]; decide)
      have hc' : Raw.case (c.read (Term.node i .nil)) = .successor := by
        rw [Cursor.read_leaf]
        change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
        rw [case_node,if_pos rfl]
      rw [← e,hk] at hc'; cases hc'
    · have e := moves_case hm (by rw [hk]; decide)
      obtain ⟨k,kpos,hM⟩ := hmv.raw hc ht hs
      obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      have := moves_succ_case hM
      rw [← e,hk] at this; cases this
    · have e := moves_case hm (by rw [hk]; decide)
      have := (hl.raw c hb).1
      rw [← e,hk] at this; cases this
  | @succ p α hk hd ih =>
    intro h2 n t hP ht hm
    rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
    · exact nilCase _ _ _ h2 hm
    · have e := moves_case hm (by rw [hk]; decide)
      have hi : i.Ok Top 0 := ht.1
      have drop : p.dropLast = c.read i := by
        rw [e,Cursor.read_leaf,List.dropLast_concat]
      have below := ih hd 0 i (hV.leaf_mem i hP) hi (by rw [drop]; rfl)
      calc β + V (.node i .nil) ≤ β + (V i + 1) := add_le_add_right (hV.leaf i hP hi) β
        _ = β + V i + 1 := (add_assoc _ _ _).symm
        _ ≤ α + 1 := add_le_add_left below 1
    · have e := moves_case hm (by rw [hk]; decide)
      obtain ⟨k,kpos,hM⟩ := hmv.raw hc ht hs
      obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      have := moves_succ_case hM
      rw [← e,hk] at this; cases this
    · have e := moves_case hm (by rw [hk]; decide)
      have := (hl.raw c hb).1
      rw [← e,hk] at this; cases this
  | @lim p F q hk hE hq ih =>
    intro h2 n t hP ht hm
    rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
    · exact nilCase _ _ _ h2 hm
    · have e := moves_case hm (by rw [hk]; decide)
      have hc' : Raw.case (c.read (Term.node i .nil)) = .successor := by
        rw [Cursor.read_leaf]
        change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
        rw [case_node,if_pos rfl]
      rw [← e,hk] at hc'; cases hc'
    · have e := moves_case hm (by rw [hk]; decide)
      obtain ⟨k,kpos,hM⟩ := hmv.raw hc ht hs
      obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      have := moves_succ_case hM
      rw [← e,hk] at this; cases this
    · have e := moves_case hm (by rw [hk]; decide)
      have hE' := (hl.raw c hb).2
      have child : ∀ m, β + V (f (m+1)) ≤ F m := by
        intro m
        have qm : q m = c.read (f (m+1)) := by
          have h1 := hE m
          rw [e,hE' (m+1)] at h1
          exact (Option.some.inj h1).symm
        exact ih m (hq m) 0 (f (m+1)) (hV.lim_mem t f hP hl ht (m+1)) (hl.ok ht (m+1))
          (by rw [qm]; rfl)
      calc β + V t ≤ β + ⨆ m : ℕ, V (f (m+1)) := add_le_add_right (hV.lim t f hP hl ht) β
        _ = ⨆ m : ℕ, (β + V (f (m+1))) :=
          (isNormal_add_right β).map_iSup Ordinal.bddAbove_of_small
        _ ≤ ⨆ m, F m := Ordinal.iSup_le fun m => (child m).trans (Ordinal.le_iSup F m)
  | @trans p q' α hk hM hq ih =>
    intro h2 n t hP ht hm
    cases n with
    | succ n => exact ih hq n t hP ht (moves_succ_next hm hM)
    | zero =>
      have e : p = c.read t := Option.some.inj hm
      rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
        rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
      · exact nilCase _ _ _ h2 hm
      · have hc' : Raw.case (c.read (Term.node i .nil)) = .successor := by
          rw [Cursor.read_leaf]
          change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
          rw [case_node,if_pos rfl]
        rw [← e,hk] at hc'; cases hc'
      · obtain ⟨k,kpos,hMv⟩ := hmv.raw hc ht hs
        obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
        rw [← e] at hMv
        have next := moves_succ_next hMv hM
        have hu := ih hq k' u (hV.move_mem t u hP hmv ht) (hmv.ok hctx ht) next
        exact (add_le_add_right (hV.move t u hP hmv ht) β).trans hu
      · have := (hl.raw c hb).1
        rw [← e,hk] at this; cases this

/-- **Upper bound after a stable ranked prefix.** -/
theorem rank_le_append (hV : SupLawful P V) (hs : Stable (base ++ R))
    (hr : HasRankRaw (base ++ R) β) :
    ∀ (p : Pat) (γ : Ordinal.{0}), HasRankRaw p γ → HasRankRaw p γ →
      ∀ (n : ℕ) (t : Roots), P t → t.Ok Top 0 →
        moves n p = some ((Cursor.mk R emptyRegs []).read t) → γ ≤ β + V t := by
  let c : Cursor := ⟨R,emptyRegs,[]⟩
  obtain ⟨hb,hc⟩ := setup R
  have hctx : Ctx .roots [] none Top := Ctx.root
  have nilCase : ∀ (p : Pat) (γ : Ordinal.{0}) (n : ℕ), HasRankRaw p γ →
      moves n p = some (c.read (.nil : Roots)) → γ ≤ β + V .nil := by
    intro p γ n h hm
    rw [Cursor.read_nil] at hm
    have e := hasRankRaw_unique h (rank_of_moves hm hr)
    rw [hV.nil,add_zero,e]
  intro p γ h1
  induction h1 with
  | @zero p hk =>
    intro h2 n t hP ht hm
    rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
    · exact nilCase _ _ _ h2 hm
    · have e := moves_case hm (by rw [hk]; decide)
      have hc' : Raw.case (c.read (Term.node i .nil)) = .successor := by
        rw [Cursor.read_leaf]
        change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
        rw [case_node,if_pos rfl]
      rw [← e,hk] at hc'; cases hc'
    · have e := moves_case hm (by rw [hk]; decide)
      obtain ⟨k,kpos,hM⟩ := hmv.raw hc ht hs
      obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      have := moves_succ_case hM
      rw [← e,hk] at this; cases this
    · have e := moves_case hm (by rw [hk]; decide)
      have := (hl.raw c hb).1
      rw [← e,hk] at this; cases this
  | @del p α hk _ _ =>
    intro h2 n t hP ht hm
    rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
    · exact nilCase _ _ _ h2 hm
    · have e := moves_case hm (by rw [hk]; decide)
      have hc' : Raw.case (c.read (Term.node i .nil)) = .successor := by
        rw [Cursor.read_leaf]
        change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
        rw [case_node,if_pos rfl]
      rw [← e,hk] at hc'; cases hc'
    · have e := moves_case hm (by rw [hk]; decide)
      obtain ⟨k,kpos,hM⟩ := hmv.raw hc ht hs
      obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      have := moves_succ_case hM
      rw [← e,hk] at this; cases this
    · have e := moves_case hm (by rw [hk]; decide)
      have := (hl.raw c hb).1
      rw [← e,hk] at this; cases this
  | @succ p α hk hd ih =>
    intro h2 n t hP ht hm
    rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
    · exact nilCase _ _ _ h2 hm
    · have e := moves_case hm (by rw [hk]; decide)
      have hi : i.Ok Top 0 := ht.1
      have drop : p.dropLast = c.read i := by
        rw [e,Cursor.read_leaf,List.dropLast_concat]
      have above := ih hd 0 i (hV.leaf_mem i hP) hi (by rw [drop]; rfl)
      calc α + 1 ≤ β + V i + 1 := add_le_add_left above 1
        _ = β + (V i + 1) := add_assoc _ _ _
        _ ≤ β + V (.node i .nil) := add_le_add_right (hV.leaf i hP hi) β
    · have e := moves_case hm (by rw [hk]; decide)
      obtain ⟨k,kpos,hM⟩ := hmv.raw hc ht hs
      obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      have := moves_succ_case hM
      rw [← e,hk] at this; cases this
    · have e := moves_case hm (by rw [hk]; decide)
      have := (hl.raw c hb).1
      rw [← e,hk] at this; cases this
  | @lim p F q hk hE hq ih =>
    intro h2 n t hP ht hm
    rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
    · exact nilCase _ _ _ h2 hm
    · have e := moves_case hm (by rw [hk]; decide)
      have hc' : Raw.case (c.read (Term.node i .nil)) = .successor := by
        rw [Cursor.read_leaf]
        change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
        rw [case_node,if_pos rfl]
      rw [← e,hk] at hc'; cases hc'
    · have e := moves_case hm (by rw [hk]; decide)
      obtain ⟨k,kpos,hM⟩ := hmv.raw hc ht hs
      obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
      have := moves_succ_case hM
      rw [← e,hk] at this; cases this
    · have e := moves_case hm (by rw [hk]; decide)
      have hE' := (hl.raw c hb).2
      have child : ∀ m, F m ≤ β + V (f (m+1)) := by
        intro m
        have qm : q m = c.read (f (m+1)) := by
          have h1 := hE m
          rw [e,hE' (m+1)] at h1
          exact (Option.some.inj h1).symm
        exact ih m (hq m) 0 (f (m+1)) (hV.lim_mem t f hP hl ht (m+1)) (hl.ok ht (m+1))
          (by rw [qm]; rfl)
      calc (⨆ m, F m) ≤ ⨆ m : ℕ, (β + V (f (m+1))) :=
          Ordinal.iSup_le fun m => (child m).trans
            (Ordinal.le_iSup (fun m : ℕ => β + V (f (m+1))) m)
        _ = β + ⨆ m : ℕ, V (f (m+1)) :=
          ((isNormal_add_right β).map_iSup Ordinal.bddAbove_of_small).symm
        _ ≤ β + V t := add_le_add_right (hV.lim t f hP hl ht) β
  | @trans p q' α hk hM hq ih =>
    intro h2 n t hP ht hm
    cases n with
    | succ n => exact ih hq n t hP ht (moves_succ_next hm hM)
    | zero =>
      have e : p = c.read t := Option.some.inj hm
      rcases Term.classify (fs := []) (own := none) t ht (fun r h => h.elim) (by simp) with
        rfl | ⟨i,rfl⟩ | ⟨u,hmv⟩ | ⟨f,hl⟩
      · exact nilCase _ _ _ h2 hm
      · have hc' : Raw.case (c.read (Term.node i .nil)) = .successor := by
          rw [Cursor.read_leaf]
          change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
          rw [case_node,if_pos rfl]
        rw [← e,hk] at hc'; cases hc'
      · obtain ⟨k,kpos,hMv⟩ := hmv.raw hc ht hs
        obtain ⟨k',rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by omega⟩
        rw [← e] at hMv
        have next := moves_succ_next hMv hM
        have hu := ih hq k' u (hV.move_mem t u hP hmv ht) (hmv.ok hctx ht) next
        exact hu.trans (add_le_add_right (hV.move t u hP hmv ht) β)
      · have := (hl.raw c hb).1
        rw [← e,hk] at this; cases this

end

/-- **A sub-lawful valuation is a lower bound for the raw rank.** -/
theorem Term.rank_ge {P : Roots → Prop} {V : Roots → Ordinal.{0}} (hV : SubLawful P V)
    (t : Roots) (ht : t.Ok Top 0) (hP : P t) {α : Ordinal.{0}} (h : HasRankRaw t.rows α) :
    V t ≤ α := by
  have H := rank_ge_append hV (R := []) (β := 0) (stable_of_local (by decide)) (.zero rfl)
    _ _ h h 0 t hP ht (by
      simp [Term.rows,Cursor.read,Cursor.extra,Cursor.start,Cursor.front,base,moves])
  simpa using H

/-- **A sup-lawful valuation is an upper bound for the raw rank.** -/
theorem Term.rank_le {P : Roots → Prop} {V : Roots → Ordinal.{0}} (hV : SupLawful P V)
    (t : Roots) (ht : t.Ok Top 0) (hP : P t) {α : Ordinal.{0}} (h : HasRankRaw t.rows α) :
    α ≤ V t := by
  have H := rank_le_append hV (R := []) (β := 0) (stable_of_local (by decide)) (.zero rfl)
    _ _ h h 0 t hP ht (by
      simp [Term.rows,Cursor.read,Cursor.extra,Cursor.start,Cursor.front,base,moves])
  simpa using H

namespace Block

/-- The rows of `block` carry the rank `gain 2`. -/
theorem blockRoot_rank : HasRankRaw blockRoot.rows (BOCutSeries.gain 2) := by
  rw [blockRoot_rows]
  exact rank_moves ParamChildBlock.opening (BOGainLimit.compact_rank 1)

/-- **Gain 2 is at least the value of `block` under any sub-lawful valuation.** -/
theorem ge_of_subLawful {P : Roots → Prop} {V : Roots → Ordinal.{0}} (hV : SubLawful P V)
    (hP : P blockRoot) : V blockRoot ≤ BOCutSeries.gain 2 :=
  blockRoot.rank_ge hV blockRoot_ok hP blockRoot_rank

/-- **Gain 2 is at most the value of `block` under any sup-lawful valuation.** -/
theorem le_of_supLawful {P : Roots → Prop} {V : Roots → Ordinal.{0}} (hV : SupLawful P V)
    (hP : P blockRoot) : BOCutSeries.gain 2 ≤ V blockRoot :=
  blockRoot.rank_le hV blockRoot_ok hP blockRoot_rank

end Block
end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Term.rank_ge
#print axioms LogicUnity.CrossRepo.DeepRequests.Term.rank_le
#print axioms LogicUnity.CrossRepo.DeepRequests.Block.ge_of_subLawful
#print axioms LogicUnity.CrossRepo.DeepRequests.Block.le_of_supLawful
