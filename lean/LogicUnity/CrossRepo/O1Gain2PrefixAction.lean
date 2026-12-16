import LogicUnity.CrossRepo.Gain2KPrimeProduct

/-! Root prefixes act by addition. Raw accessibility also controls the zero-index steps. -/
namespace LogicUnity.CrossRepo.O1Gain2PrefixAction
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableFrontier RawCallOrder
open LogicUnity.CrossRepo.RawNumericLeaves (value_eq value_rank)
open LogicUnity.CrossRepo.DeepRequests (Term Roots Top Cursor SubLawful)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0)
open LogicUnity.CrossRepo.Gain2KPrimeProduct

private abbrev O := Ordinal.{0}

theorem setup : Cursor.root.Bounded ∧ DeepRequests.Placed .roots [] none Top Cursor.root := by
  have hb : Cursor.root.Bounded := by
    have h3 := Cursor.root.start_ge
    refine ⟨?_,by simp [Cursor.root]⟩
    change 0 < Cursor.root.start ∧ 0 < Cursor.root.start ∧ 0 < Cursor.root.start ∧
      0 < Cursor.root.start
    omega
  exact ⟨hb,⟨⟨hb,by simp [Cursor.root],by simp,fun _ => rfl,by simp,by simp,by simp⟩,rfl,
      fun r h => by simp at h,fun _ h => h.elim,by simp,by simp,by simp⟩⟩

theorem rank_supLawful : DeepRequests.SupLawful Good r where
  move_mem _ _ g h _ := (g.down (.single (.move h))).1
  lim_mem _ _ g h _ m := (g.down (.single (.lim m h))).1
  leaf_mem _ g := g.prefix
  nil := rank_subLawful.nil
  move _ _ g h _ := (g.down (.single (.move h))).2
  leaf i g _ := by
    obtain ⟨_,e,h⟩ := Gain2KPrimeRetained.rank_succ_of_root_leaf (value_rank g.ranked)
    exact (congrArg (· + 1) (value_eq h)).le.trans e.ge
  lim _ _ g h _ := Ordinal.iSup_le fun m => (g.down (.single (.lim (m+1) h))).2

/-- Exact root action, not just a lower estimate. -/
theorem root_action {R : Pat} {α γ : O} (hs : Stable (base ++ R))
    (hr : HasRankRaw (base ++ R) α) {u : Roots} (g : Good u)
    (h : HasRankRaw ((Cursor.mk R LogicUnity.Lanes.AstraA3.emptyRegs []).read u) γ) :
    γ = α + r u :=
  le_antisymm (DeepRequests.rank_le_append rank_supLawful hs hr _ _ h h 0 u g g.ok rfl)
    (DeepRequests.rank_ge_append rank_subLawful hs hr _ _ h h 0 u trivial g.ok rfl)

theorem append_eq {t : Roots} {k : Term .kids} (gt : Good t) (g : Good (.node .nil k))
    (h : RawMacroLeaves.Ranked (Term.node t k).rows) :
    r (.node t k) = r t + r (.node .nil k) := by
  have e := DeepRequests.Block.rows_eq t
  have hp : HasRankRaw (base ++ Cursor.root.extra t.word) (r t) := by
    rw [← show t.rows = base ++ Cursor.root.extra t.word from e]; exact value_rank gt.ranked
  apply root_action (show Stable (base ++ Cursor.root.extra t.word) from
    (show t.rows = base ++ Cursor.root.extra t.word from e) ▸ gt.stable) hp g
  rw [← append_rows]; exact value_rank h

abbrev Below := TransGen (StepR rawStep)

private theorem moves_below {n : ℕ} {p q : Pat} (hn : 0 < n) (h : moves n p = some q) : Below q p := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    simp only [moves] at h
    split at h
    · rename_i hc
      obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp h
      have s : StepR rawStep x p := ⟨0, by simp [rawStep,hc,hx]⟩
      cases n with
      | zero => exact Option.some.inj he ▸ TransGen.single s
      | succ n => exact (ih (by omega) he).tail s
    · contradiction

theorem drop_below {t : Roots} (g : Good t) (size : 2 < t.rows.length) :
    Below t.rows.dropLast t.rows := by
  rw [List.dropLast_eq_take]
  exact RawStablePrefixAccess.complete_proper_prefix_strict g.valid g.stable g.ranked
    (by omega) (by omega)

theorem step_below {t u : Roots} (g : Good t) (d : Step0 t u) : Below u.rows t.rows := by
  cases d with
  | move h =>
    obtain ⟨n,hp,hm⟩ := h.raw setup.2 g.ok (stable_of_local (by decide))
    rw [← DeepRequests.Block.rows_eq, ← DeepRequests.Block.rows_eq] at hm
    exact moves_below hp hm
  | @lim f m h =>
    obtain ⟨hk,he⟩ := h.raw Cursor.root setup.1
    rw [← DeepRequests.Block.rows_eq] at hk
    have e := he m
    rw [← DeepRequests.Block.rows_eq, ← DeepRequests.Block.rows_eq] at e
    cases m with
    | succ j => exact .single ⟨j, by simp [rawStep,hk,e]⟩
    | zero =>
      rw [Gain2StrictPrefix.E_zero] at e
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp e
      rw [← eq]
      exact drop_below g (case_nonzero_size g.valid (by rw [hk]; decide))

theorem down_below {t u : Roots} (g : Good t) (d : TransGen Step0 t u) : Below u.rows t.rows := by
  induction d with
  | single h => exact step_below g h
  | tail p h ih => exact (step_below (g.down p.to_reflTransGen).1 h).trans ih

#print axioms root_action
#print axioms append_eq
#print axioms down_below

/-- Soundness of weak simulation with silent steps, including index zero.
No rankedness assumption on the target is needed. -/
theorem simulate {R : Roots → Roots → Prop}
    (leaf : ∀ {a i}, R a (.node i .nil) → ∃ j, a = .node j .nil ∧ R j i)
    (step : ∀ {a b b'}, R a b → Step0 b b' → ∃ a', TransGen Step0 a a' ∧ R a' b')
    {P : Roots → Prop} {V : Roots → O} (law : SubLawful P V)
    {a b : Roots} (g : Good a) (rel : R a b) (p : P b) (ok : b.Ok Top 0) : V b ≤ r a := by
  have acc := (raw_calls_accessible (value_rank g.ranked)).transGen
  suffices ∀ x : Pat, Acc Below x → ∀ a b : Roots, a.rows = x → Good a → R a b → P b →
      b.Ok Top 0 → V b ≤ r a from this _ acc a b rfl g rel p ok
  intro x hx
  induction hx with
  | intro x _ ih =>
    intro a b eq ga h hp ho
    subst x
    have take : ∀ b', Step0 b b' → P b' → b'.Ok Top 0 → V b' ≤ r a := by
      intro b' d p' o'
      obtain ⟨a',da,h'⟩ := step h d
      obtain ⟨g',le⟩ := ga.down da.to_reflTransGen
      exact (ih _ (down_below ga da) a' b' rfl g' h' p' o').trans le
    rcases Term.classify (fs := []) (own := none) b ho (fun _ h => h.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
    · rw [law.nil]; exact zero_le
    · obtain ⟨j,rfl,rj⟩ := leaf h
      have dj : Below j.rows (Term.node j .nil).rows := by
        have eq : (Term.node j .nil).rows.dropLast = j.rows := by
          rw [DeepRequests.Block.rows_eq,DeepRequests.Block.rows_eq,Cursor.read_leaf]
          exact List.dropLast_concat
        have size : 2 < (Term.node j .nil).rows.length := by
          rw [DeepRequests.Block.rows_eq, Cursor.read_leaf, ← DeepRequests.Block.rows_eq]; simp [Term.rows,base]
        simpa only [eq] using drop_below ga size
      exact (law.leaf i hp ho.1).trans ((add_le_add (ih _ dj j i rfl ga.prefix rj
        (law.leaf_mem i hp) ho.1) le_rfl).trans (rank_supLawful.leaf j ga ga.ok.1))
    · exact (law.move b u hp hm ho).trans (take _ (.move hm) (law.move_mem _ _ hp hm ho)
        (hm.ok DeepRequests.Ctx.root ho))
    · exact (law.lim b f hp hl ho).trans (Ordinal.iSup_le fun m => take _ (.lim (m+1) hl)
        (law.lim_mem b f hp hl ho _) (hl.ok ho _))

#print axioms rank_supLawful
#print axioms simulate
end LogicUnity.CrossRepo.O1Gain2PrefixAction
