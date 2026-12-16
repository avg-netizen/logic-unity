import LogicUnity.CrossRepo.Gain2KPrimeRetained

/-! Multiplicative rank bounds from repeating a retained K′ prefix at both node levels. -/

namespace LogicUnity.CrossRepo.Gain2KPrimeProduct

open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (emptyRegs)
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableFrontier
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RawNumericLeaves (value value_eq value_rank)
open LogicUnity.CrossRepo.DeepRequests (Term Items Roots Top Cursor SubLawful)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0 desc0_inv)
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot KP_lim desc_KP KP_ok)
open LogicUnity.CrossRepo.Gain2KPrimeLower (child)
open LogicUnity.CrossRepo.Gain2KPrimeRetained
open LogicUnity.CrossRepo.Gain2CalibNest (nestValue Domega_le_nest)

private abbrev O := Ordinal.{0}
private abbrev Kids := Term .kids

noncomputable def r (t : Roots) : O := value t.rows

private theorem unranked {t : Roots} (h : ¬ Ranked t.rows) : r t = 0 := by
  classical
  simp only [r, value, dif_neg h]

private theorem limit_eq {t : Roots} {f : ℕ → Roots}
    (h : Ranked t.rows) (hl : Term.Lim t f) : r t = ⨆ m : ℕ, r (f (m+1)) := by
  have hb : Cursor.root.Bounded := by
    have h3 := Cursor.root.start_ge
    refine ⟨?_,by simp [Cursor.root]⟩
    change 0 < Cursor.root.start ∧ 0 < Cursor.root.start ∧ 0 < Cursor.root.start ∧
      0 < Cursor.root.start
    omega
  obtain ⟨hk,hE⟩ := hl.raw Cursor.root hb
  rw [← DeepRequests.Block.rows_eq] at hk
  refine value_eq (.lim _ (fun m => (f (m+1)).rows) hk ?_ ?_)
  · intro m
    rw [DeepRequests.Block.rows_eq, DeepRequests.Block.rows_eq]
    exact hE (m+1)
  · intro m
    obtain ⟨β,_,hr⟩ := Gain2CalibrationStrict.rank_lim hl (value_rank h) m
    exact value_rank ⟨β,hr⟩

/-- The actual raw rank, extended by zero off its domain, satisfies the lower
valuation laws. In particular a suffix can contribute its full standalone rank. -/
theorem rank_subLawful : SubLawful (fun _ => True) r where
  move_mem _ _ _ _ _ := trivial
  lim_mem _ _ _ _ _ _ := trivial
  leaf_mem _ _ := trivial
  nil := value_eq (.zero rfl)
  leaf i _ _ := by
    by_cases h : Ranked (Term.node i .nil).rows
    · obtain ⟨α,e,hr⟩ := rank_succ_of_root_leaf (value_rank h)
      exact le_of_eq (e.trans (congrArg (· + 1) (value_eq hr).symm))
    · rw [unranked h]; exact zero_le
  move t u _ hm ok := by
    by_cases h : Ranked t.rows
    · exact (value_eq (Gain2CalibrationStrict.rank_move hm ok (value_rank h))).ge
    · rw [unranked h]; exact zero_le
  lim t f _ hl _ := by
    by_cases h : Ranked t.rows
    · exact (limit_eq h hl).le
    · rw [unranked h]; exact zero_le

theorem append_rows (t : Roots) (k : Kids) :
    (Term.node t k).rows =
    (Cursor.mk (Cursor.root.extra t.word) emptyRegs []).read (Term.node .nil k : Roots) := by
  rw [DeepRequests.Block.rows_eq, Cursor.read_node, Cursor.read_node]
  congr 1
  simp [Cursor.enter, Cursor.addr, Cursor.extra, Cursor.start, Cursor.front,
    Cursor.root, Term.word, DeepRequests.FWord.empty, t.word.len, base, Nat.add_comm]
  rw [show 1 + (1 + (1 + t.word.size)) = 3 + t.word.size by omega]
  exact ⟨rfl,rfl,rfl⟩

theorem append_rank {t : Roots} {k : Kids} (ht : Stable t.rows) (hr : Ranked t.rows)
    (ok : k.Ok Top 0) (h : Ranked (Term.node t k).rows) :
    r t + r (.node .nil k) ≤ r (.node t k) := by
  let R := Cursor.root.extra t.word
  have e : t.rows = base ++ R := DeepRequests.Block.rows_eq t
  have hs : Stable (base ++ R) := e ▸ ht
  have hp : HasRankRaw (base ++ R) (r t) := by rw [← e]; exact value_rank hr
  exact DeepRequests.rank_ge_append rank_subLawful hs hp _ _ (value_rank h) (value_rank h)
    0 (.node .nil k) trivial ⟨trivial,ok⟩ (congrArg some (append_rows t k))

structure Good (t : Roots) : Prop where
  ok : t.Ok Top 0
  valid : Valid t.rows
  stable : Stable t.rows
  ranked : Ranked t.rows

theorem Good.down {t u : Roots} (g : Good t) (h : ReflTransGen Step0 t u) :
    Good u ∧ r u ≤ r t := by
  obtain ⟨ok,v,s,α,le,hr⟩ := desc0_inv h g.ok g.valid g.stable (value_rank g.ranked)
  exact ⟨⟨ok,v,s,α,hr⟩,(value_eq hr).le.trans le⟩

theorem Good.prefix {t : Roots} {k : Kids} (g : Good (.node t k)) : Good t := by
  have pre : t.rows <+: (Term.node t k).rows := by
    rw [Term.rows,Term.rows,Term.word]
    exact ⟨_,List.append_assoc ..⟩
  have two : 2 ≤ t.rows.length := by simp [Term.rows,base]
  obtain ⟨α,_,hr⟩ := Gain2StrictPrefix.prefix_rank_le g.valid g.stable (value_rank g.ranked) pre two
  exact ⟨g.ok.1,g.valid.prefix (List.prefix_of_prefix_length_le g.valid.starts pre
    (by simp [base,two])) pre,stable_prefix g.valid g.stable pre,α,hr⟩

def copies (k : Kids) (n : ℕ) : Roots := Term.rep (fun t => .node t k) n .nil

theorem copies_le (k : Kids) : ∀ n, Good (copies k n) →
    r (.node .nil k) * (n : O) ≤ r (copies k n)
  | 0, _ => by rw [Nat.cast_zero,mul_zero]; exact zero_le
  | n+1, g => by
    have e : copies k (n+1) = .node (copies k n) k := Term.rep_succ ..
    rw [e] at g ⊢
    have p := g.prefix
    rw [Nat.cast_succ,mul_add_one]
    exact (add_le_add (copies_le k n p) le_rfl).trans
      (append_rank p.stable p.ranked g.ok.2 g.ranked)

private theorem mul_omega_le {a b : O} (h : ∀ n : ℕ, a * (2^n : ℕ) ≤ b) :
    a * ω ≤ b := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨c,hc,lt⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hx
  obtain ⟨n,rfl⟩ := lt_omega0.1 hc
  exact lt.trans_le ((mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr Nat.lt_two_pow_self.le) zero_le).trans (h n))

/-- A node ending with an empty child generates arbitrarily many copies. -/
theorem repeat_bound {k : Kids} (g : Good (.node .nil (.node k .nil))) :
    r (.node .nil k) * ω ≤ r (.node .nil (.node k .nil)) := by
  apply mul_omega_le
  intro n
  have d : Step0 (.node .nil (.node k .nil)) (copies k (2^n)) :=
    ZCtx.root.lm n (Term.Lim.nodeLeaf (z := .roots) .nil k)
  obtain ⟨p,h⟩ := g.down (.single d)
  exact (copies_le k _ p).trans h

def groupKids (n m : ℕ) : Kids := Term.rep (fun k => .node k (iterLx n)) m .nil

def groupRoot (n m : ℕ) : Roots := .node .nil (groupKids n m)

theorem group_one (n : ℕ) : groupRoot n 1 = child n := rfl

theorem group_step (n m : ℕ) :
    ReflTransGen Step0 (groupRoot n (m+1)) (.node .nil (.node (groupKids n m) .nil)) := by
  have e : groupKids n (m+1) = .node (groupKids n m) (iterLx n) := Term.rep_succ ..
  rw [groupRoot,e]
  exact red_node_iter n rfl (ZCtx.root.node .nil) (groupKids n m)

theorem group_bound (n : ℕ) : ∀ m : ℕ, Good (groupRoot n (m+1)) →
    r (child n) * ω ^ m ≤ r (groupRoot n (m+1))
  | 0, g => by rw [pow_zero,mul_one,group_one]
  | m+1, g => by
    obtain ⟨p,h⟩ := g.down (group_step n (m+1))
    obtain ⟨q,_⟩ := p.down (.single (ZCtx.root.lm 0 (Term.Lim.nodeLeaf (z := .roots) .nil (groupKids n (m+1)))))
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_left (group_bound n m q) ω).trans ((repeat_bound p).trans h)

theorem child_group (n m : ℕ) :
    ReflTransGen Step0 (child (n+1)) (groupRoot n (2^m)) := by
  have d : ReflTransGen Step0 (child (n+1)) (.node .nil (.node .nil (.node (iterLx n) .nil))) := by
    rw [child_eq_iterLx,iterLx_succ]
    exact red_unit_Lx n ((ZCtx.root.node .nil).node .nil) rfl
  exact d.tail ((ZCtx.root.node .nil).lm m (Term.Lim.nodeLeaf (z := .kids) .nil (iterLx n)))

/-- Dyadic multiplicities suffice even after reserving one copy. -/
private theorem powers {a b x : O} (hx : 1 < x)
    (h : ∀ j k : ℕ, 2^j = k+1 → a * x ^ k ≤ b) :
    a * x ^ ω ≤ b := by
  apply le_of_not_gt
  intro bad
  obtain ⟨c,hc,lt⟩ := (lt_mul_iff_of_isSuccLimit (isSuccLimit_opow hx isSuccLimit_omega0)).1 bad
  obtain ⟨i,hi,l⟩ := (lt_opow_of_isSuccLimit (zero_lt_one.trans hx).ne' isSuccLimit_omega0).1 hc
  obtain ⟨m,rfl⟩ := lt_omega0.1 hi
  have hm : m < 2^m := Nat.lt_two_pow_self
  have e : 2^m = (2^m-1)+1 := by omega
  have p : (m : O) ≤ ((2^m-1 : ℕ) : O) := Nat.cast_le.mpr (by omega)
  have v := l.trans_le (opow_le_opow_right (zero_lt_one.trans hx) p)
  rw [opow_natCast] at v
  exact lt.not_ge ((mul_le_mul' le_rfl v.le).trans (h m _ e))

/-- One more Lx adds an arbitrarily long list of groups, each contributing
another multiplication on the right by ω. -/
theorem child_growth (n : ℕ) (g : Good (child (n+1))) :
    r (child n) * ω ^ ω ≤ r (child (n+1)) := by
  apply powers one_lt_omega0
  intro j k e
  have d := child_group n j
  rw [e] at d
  obtain ⟨p,h⟩ := g.down d
  exact (group_bound n k p).trans h

local notation "N" => (⨆ m, nestValue m)

theorem child_lower : ∀ n : ℕ, Good (child (n+1)) →
    N * (ω ^ ω) ^ n ≤ r (child (n+1))
  | 0, g => by
    rw [pow_zero,mul_one]
    simpa only [Nat.cast_zero,add_zero,r] using child_rank_ge_add 0 g.valid g.stable (value_rank g.ranked)
  | n+1, g => by
    have p : Good (child (n+1)) := by
      obtain ⟨v,s,α,_,hr⟩ := child_prev_ranked (n+1) g.valid g.stable (value_rank g.ranked)
      exact ⟨child_ok _,v,s,α,hr⟩
    rw [pow_succ,← mul_assoc]
    exact (mul_le_mul_left (child_lower n p) _).trans (child_growth (n+1) g)

/-- The two independent repetition indices give ω^(ω²) in the parent. -/
theorem parent_product :
    ∃ α ≤ BOCutSeries.gain 2, HasRankRaw KPRoot.rows α ∧ N * ω ^ (ω ^ 2) ≤ α := by
  obtain ⟨_,v,s,α,hα,hr⟩ := desc0_inv desc_KP DeepRequests.Block.blockRoot_ok
    Gain2Strict.c0_valid Gain2Strict.c0_stable DeepRequests.Block.blockRoot_rank
  have g : Good KPRoot := ⟨KP_ok,v,s,α,hr⟩
  refine ⟨α,hα,hr,?_⟩
  rw [pow_two,opow_mul]
  have hω : (1 : O) < ω ^ ω := one_lt_omega0.trans_le (right_le_opow _ one_lt_omega0)
  apply powers hω
  intro j k e
  have d : Step0 KPRoot (child (2^j)) := .lim j KP_lim
  rw [e] at d
  obtain ⟨p,h⟩ := g.down (.single d)
  exact (child_lower k p).trans (h.trans (value_eq hr).le)

theorem nest_product_le_gain_two : N * ω ^ (ω ^ 2) ≤ BOCutSeries.gain 2 := by
  obtain ⟨_,h,_,p⟩ := parent_product
  exact p.trans h

theorem Domega_product_le_gain_two :
    DepthHierarchy.D ω TransfiniteClosedTypes.f0 0 * ω ^ (ω ^ 2) ≤ BOCutSeries.gain 2 :=
  (mul_le_mul_left Domega_le_nest _).trans nest_product_le_gain_two

/-- Strict improvement over the additive retained-copy bound. -/
theorem additive_lt_product : N + ω < N * ω ^ (ω ^ 2) := by
  have pos : 0 < N := ((Gain2CalibPsi.w_pos.trans Gain2KPrimeLower.w_lt_ptOmegaValue).trans
    Gain2CalibNest.ptOmegaValue_lt_nest).trans_le (Ordinal.le_iSup nestValue 2)
  have le : (ω : O) ≤ N * ω := by
    simpa only [one_mul] using mul_le_mul_left (Order.one_le_iff_pos.2 pos) ω
  have sq : (1 : O) < ω ^ 2 := by
    rw [pow_two]
    exact one_lt_omega0.trans_le (by
      simpa only [one_mul] using mul_le_mul_left (one_lt_omega0.le : (1 : O) ≤ ω) ω)
  calc
    N + ω ≤ N + N * ω := add_le_add le_rfl le
    _ = N * ω := by rw [← mul_one_add,one_add_omega0]
    _ < N * ω ^ (ω ^ 2) := (mul_lt_mul_iff_of_pos_left pos).2 (by
      simpa only [opow_one] using (opow_lt_opow_iff_right one_lt_omega0).2 sq)

#print axioms additive_lt_product
#print axioms rank_subLawful
#print axioms append_rank
#print axioms child_growth
#print axioms parent_product
#print axioms nest_product_le_gain_two
#print axioms Domega_product_le_gain_two
end LogicUnity.CrossRepo.Gain2KPrimeProduct
