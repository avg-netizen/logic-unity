import LogicUnity.CrossRepo.RoadWeakBaseNtyIso

/-!
# WEAK BASE: the restriction table for closed sets, with well-orders of the form ω^Y only

In every model of RCA₀:

* `one_om`, `one_sq`, `one_nat`: 1 + X ≅ X for X = ω·m with m ≥ 1, ω², ω.
* Λ = ω^(ω+1), as ω to the power "the numbers with 0 as greatest element" (`ΛD`, `ΛL`). **`lam_iso`**: ω^ω·ω ≅ ω^(ω+1).
* **`nm_om`**: N(ω·m) ≅ ω^(ω^(ω+1)·m) for each m ≥ 1 of the model; **`nm_sq`**: N(ω²) ≅ ω^(ω^(ω+1)·ω); **`nm_nat`**: N(ω) ≅ ω^(ω^(ω+1)).
* **`resC_iff`, `resC_std`, `resC_all`**: the restriction theorem for the closed sets with these conditions. `res_iff'`, `res_all'`: the conditions without closed sets in the same form, with ω in the place of ω^(ω+1).

All isomorphisms are functions of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Nty
open LogicUnity.CrossRepo.WeakBase Res Rea Ret Clr
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### One more point in front -/

/-- 0 goes to (0, 0), (0, s) + 1 to (0, s + 1), the rest stays. -/
theorem one_gen {D : Set 𝔐.N} (l : Lin D (L2 𝔐)) (e : ∀ x, x ∈ D → x = pair (fst x) (snd x)) (h0 : ∀ s, pair 0 s ∈ D) : ∃ F, Iso (OD D) (OL (L2 𝔐)) D (L2 𝔐) F := by
  classical
  let g (a : 𝔐.N) : 𝔐.N := if a = 0 then pair 0 0 else if fst (sb a 1) = 0 then pair 0 (snd (sb a 1) + 1) else sb a 1
  have g0 : g 0 = pair 0 0 := if_pos rfl
  have g1 (s : 𝔐.N) : g (pair 0 s + 1) = pair 0 (s + 1) := by
    simp only [g]; rw [if_neg (succ_ne_zero _), sb_of (add_comm _ _), fst_pair, snd_pair, if_pos rfl]
  have g2 {x : 𝔐.N} (h : ¬ fst x = 0) : g (x + 1) = x := by
    simp only [g]; rw [if_neg (succ_ne_zero _), sb_of (add_comm _ _), if_neg h]
  have c {x : 𝔐.N} (hx : x ∈ D) : (∃ s, x = pair 0 s) ∨ ¬ fst x = 0 := by
    by_cases h : fst x = 0
    · exact .inl ⟨snd x, h ▸ e x hx⟩
    · exact .inr h
  refine iso_mk (od_lin l) l (g := g) (by simp only [g]; rdd [fn_sb.app2]) (fun a h => ?_) (fun y hy => ?_) fun a b ha hb q => ?_
  · rcases h with rfl | ⟨x, -, rfl, hx⟩
    · rw [g0]; exact h0 0
    · rcases c hx with ⟨s, rfl⟩ | h
      · rw [g1]; exact h0 _
      · rw [g2 h]; exact hx
  · rcases c hy with ⟨s, rfl⟩ | h
    · rcases zero_or_succ s with rfl | ⟨t, rfl⟩
      · exact ⟨0, .inl rfl, g0⟩
      · exact ⟨_, od_succ (h0 t), g1 t⟩
    · exact ⟨_, od_succ hy, g2 h⟩
  · rw [ol] at q
    rcases hb with rfl | ⟨y, -, rfl, hy⟩
    · exact absurd q (olt_zero _)
    rcases ha with rfl | ⟨x, -, rfl, hx⟩
    · rw [g0]
      rcases c hy with ⟨s, rfl⟩ | h
      · rw [g1]; exact l2_pair.mpr (.inr ⟨rfl, pos_iff_ne_zero.mpr (succ_ne_zero _)⟩)
      · rw [g2 h, l2, fst_pair]; exact .inl (pos_iff_ne_zero.mpr h)
    · have q := olt_succ.mp q
      rcases c hx with ⟨s, rfl⟩ | h <;> rcases c hy with ⟨t, rfl⟩ | h'
      · rw [g1, g1]; exact l2_pair.mpr (.inr ⟨rfl, by simpa [l2_pair] using q⟩)
      · rw [g1, g2 h', l2, fst_pair]; exact .inl (pos_iff_ne_zero.mpr h')
      · rw [l2, fst_pair, snd_pair] at q
        rcases q with q | q
        exacts [absurd q (not_lt_zero _), absurd q.1 h]
      · rw [g2 h, g2 h']; exact q
theorem one_om {m : 𝔐.N} (m0 : 0 < m) : ∃ F, Iso (OD (EM 𝔐 m)) (OL (L2 𝔐)) (EM 𝔐 m) (L2 𝔐) F := one_gen (em_lin m) (fun _ h => h.1) fun _ => em_pair m0
theorem one_sq : ∃ F, Iso (OD (E2 𝔐)) (OL (L2 𝔐)) (E2 𝔐) (L2 𝔐) F := one_gen e2_lin (fun _ h => h.1) fun _ => e2_pair _ _
theorem one_nat : ∃ F, Iso (OD (Set.univ : Set 𝔐.N)) (OL (NLt 𝔐)) Set.univ (NLt 𝔐) F := by
  refine iso_mk (od_lin nlt_lin) nlt_lin (g := fun x => x) (by rdd) (fun _ _ => trivial) (fun y _ => ⟨y, ?_, rfl⟩) fun x y _ _ q => ?_
  · rcases zero_or_succ y with rfl | ⟨z, rfl⟩
    exacts [.inl rfl, od_succ trivial]
  · rw [ol] at q; rw [nlt]
    rcases zero_or_succ y with rfl | ⟨b, rfl⟩
    · exact absurd q (olt_zero _)
    rcases zero_or_succ x with rfl | ⟨a, rfl⟩
    · exact pos_iff_ne_zero.mpr (succ_ne_zero _)
    · exact (add_lt_add_iff_right _).mpr (nlt.mp (olt_succ.mp q))

/-! ### ω^(ω+1) -/

variable (𝔐) in
/-- The order ω + 1 on all numbers: 0 is the greatest, the others keep their order. -/
def TpL : Set 𝔐.N := relSet fun x y => ¬ x = 0 ∧ (y = 0 ∨ x < y)
theorem tpl {x y : 𝔐.N} : Less (TpL 𝔐) x y ↔ ¬ x = 0 ∧ (y = 0 ∨ x < y) := mem_relSet
theorem tp_lin : Lin (Set.univ : Set 𝔐.N) (TpL 𝔐) where
  dom := nlt_lin.dom
  graph := relSet_mem (by bdd)
  irr x _ := by rw [tpl]; exact fun h => h.2.elim h.1 (RCA0.irrefl _)
  tr x y z _ _ _ a b := by
    rw [tpl] at a b ⊢
    exact ⟨a.1, b.2.imp id fun q => (a.2.resolve_left b.1).trans q⟩
  tot x y _ _ := by
    rw [tpl, tpl]
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · exact .inr (.inl (hx.trans hy.symm))
    · exact .inr (.inr ⟨hy, .inl hx⟩)
    · exact .inl ⟨hx, .inl hy⟩
    · exact (lt_trichotomy x y).imp (fun q => ⟨hx, .inr q⟩) (.imp id fun q => ⟨hy, .inr q⟩)
variable (𝔐) in
/-- Λ = ω^(ω+1). -/
abbrev ΛD : Set 𝔐.N := Pw Set.univ (TpL 𝔐)
variable (𝔐) in
abbrev ΛL : Set 𝔐.N := LexL (TpL 𝔐)
theorem lam_lin : Lin (ΛD 𝔐) (ΛL 𝔐) := pw_lin tp_lin

/-- s times the top element, then the entries of q, each plus 1. -/
noncomputable def jo (s q : 𝔐.N) : 𝔐.N := mkS (s + len q) fun i => open Classical in if i < s then 0 else ent q (sb i s) + 1
theorem fn_jo : Fn fun v : Fin 2 → 𝔐.N => jo (v 0) (v 1) :=
  Fn.mkS (B := fun v : Fin 2 → 𝔐.N => v 0 + len (v 1)) (g := fun v i => open Classical in if i < v 0 then 0 else ent (v 1) (sb i (v 0)) + 1) (by rdd) (by rdd [fn_sb.app2])
theorem jo_spec (s q : 𝔐.N) : IsSeq (jo s q) ∧ len (jo s q) = s + len q ∧ (∀ i, i < s → ent (jo s q) i = 0) ∧ ∀ i, i < len q → ent (jo s q) (s + i) = ent q i + 1 := by
  classical
  have h := mkS_spec (g := fun i => if i < s then 0 else ent q (sb i s) + 1) (by rdd [fn_sb.app2]) (s + len q)
  refine ⟨h.1, h.2.1, fun i hi => ?_, fun i hi => ?_⟩
  · exact (h.2.2 i (hi.trans_le le_self_add)).trans (if_pos hi)
  · refine (h.2.2 _ (add_lt_add_right hi s)).trans ?_
    rw [if_neg (not_lt.mpr le_self_add), sb_left]
theorem jo_mem {s q : 𝔐.N} (hq : q ∈ WD 𝔐) : jo s q ∈ ΛD 𝔐 := by
  obtain ⟨a, b, c, d⟩ := jo_spec s q
  refine ⟨a, fun _ _ => trivial, fun i hi j hj r => ?_⟩
  rw [tpl] at r
  rcases lt_or_ge j s with h | h
  · exact r.1 (c j h)
  · obtain ⟨j, rfl⟩ := le_iff_exists_add.mp h
    obtain ⟨i, rfl⟩ := le_iff_exists_add.mp (h.trans hj.le)
    have hi : i < len q := (add_lt_add_iff_left _).mp (b ▸ hi)
    have hj : j < i := (add_lt_add_iff_left _).mp hj
    rw [d i hi, d j (hj.trans hi)] at r
    exact hq.2.2 i hi j hj (nlt.mpr ((add_lt_add_iff_right _).mp (r.2.resolve_left (succ_ne_zero _))))
theorem jo_onto {y : 𝔐.N} (hy : y ∈ ΛD 𝔐) : ∃ s q, q ∈ WD 𝔐 ∧ jo s q = y := by
  obtain ⟨s, hs, ms⟩ := sig_least (P := fun k => k = len y ∨ (k < len y ∧ ¬ ent y k = 0)) (Sig0.sig1 (by bdd [Fn0.len, Fn0.ent])) (.inl rfl)
  have sl : s ≤ len y := hs.elim le_of_eq fun h => h.1.le
  have up (i) (hi : i < s) : ent y i = 0 := by by_contra c; exact ms i hi (.inr ⟨hi.trans_le sl, c⟩)
  have dn (i) (hi : i < len y) (q : s ≤ i) : ¬ ent y i = 0 := by
    have h := hs.resolve_left fun e => absurd (q.trans_lt hi) (e ▸ RCA0.irrefl _)
    rcases q.lt_or_eq with q | rfl
    · exact fun e => hy.2.2 i hi s q (tpl.mpr ⟨h.2, .inl e⟩)
    · exact h.2
  obtain ⟨n, e⟩ := le_iff_exists_add.mp sl
  obtain ⟨q1, q2, q3⟩ := mkS_spec (g := fun i => sb (ent y (s + i)) 1) (by rdd [fn_sb.app2]) n
  generalize mkS n (fun i => sb (ent y (s + i)) 1) = q at q1 q2 q3
  have q4 (i) (hi : i < n) : ent q i + 1 = ent y (s + i) := by
    rw [q3 i hi]
    obtain ⟨z, hz⟩ := (zero_or_succ (ent y (s + i))).resolve_left (dn _ (e ▸ add_lt_add_right hi s) le_self_add)
    rw [hz, sb_of (add_comm _ _)]
  refine ⟨s, q, ⟨q1, fun _ _ => trivial, fun i hi j hj r => ?_⟩, ?_⟩
  · have hi := q2 ▸ hi
    refine hy.2.2 (s + i) (e ▸ add_lt_add_right hi s) (s + j) (add_lt_add_right hj s) (tpl.mpr ?_)
    rw [← q4 i hi, ← q4 j (hj.trans hi)]
    exact ⟨succ_ne_zero _, .inr ((add_lt_add_iff_right _).mpr (nlt.mp r))⟩
  · obtain ⟨a, b, c, d⟩ := jo_spec s q
    refine seq_ext a hy.1 (by rw [b, q2, e]) fun i hi => ?_
    rcases lt_or_ge i s with h | h
    · rw [c i h, up i h]
    · obtain ⟨i, rfl⟩ := le_iff_exists_add.mp h
      have hi : i < len q := (add_lt_add_iff_left _).mp (b ▸ hi)
      rw [d i hi, q4 i (q2 ▸ hi)]
theorem jo_mono {s q s' q' : 𝔐.N} (h : s < s' ∨ s = s' ∧ Less (WL 𝔐) q q') : Less (ΛL 𝔐) (jo s q) (jo s' q') := by
  obtain ⟨-, b, c, d⟩ := jo_spec s q
  obtain ⟨-, b', c', d'⟩ := jo_spec s' q'
  rw [lexL]
  rcases h with h | ⟨rfl, h⟩
  · refine ⟨s, by rw [b']; exact h.trans_le le_self_add, by rw [b]; exact le_self_add, fun i hi => by rw [c i hi, c' i (hi.trans h)], ?_⟩
    rcases (_root_.zero_le (a := len q)).eq_or_lt with e | e
    · exact .inl (by rw [b, ← e, _root_.add_zero])
    · refine .inr ⟨by rw [b]; exact lt_add_of_pos_right s e, tpl.mpr ⟨?_, .inl (c' s h)⟩⟩
      have := d 0 e
      rw [_root_.add_zero] at this; rw [this]; exact succ_ne_zero _
  · obtain ⟨k, k1, k2, k3, k4⟩ := lexL.mp h
    refine ⟨s + k, by rw [b']; exact add_lt_add_right k1 s, by rw [b]; exact add_le_add_right k2 s, fun i hi => ?_, ?_⟩
    · rcases lt_or_ge i s with h | h
      · rw [c i h, c' i h]
      · obtain ⟨i, rfl⟩ := le_iff_exists_add.mp h
        have hi : i < k := (add_lt_add_iff_left _).mp hi
        rw [d i (hi.trans_le k2), d' i (hi.trans k1), k3 i hi]
    · rcases k4 with e | ⟨e, l⟩
      · exact .inl (by rw [b, e])
      · refine .inr ⟨by rw [b]; exact add_lt_add_right e s, ?_⟩
        rw [d k e, d' k k1]
        exact tpl.mpr ⟨succ_ne_zero _, .inr ((add_lt_add_iff_right _).mpr (nlt.mp l))⟩

/-- **ω^ω·ω ≅ ω^(ω+1).** -/
theorem lam_iso : ∃ F, Iso (PrD Set.univ (WD 𝔐)) (PrL (NLt 𝔐) (WL 𝔐)) (ΛD 𝔐) (ΛL 𝔐) F := by
  refine iso_mk (prd_lin nlt_lin w_lin) lam_lin (g := fun p => jo (fst p) (snd p)) (by rdd [fn_jo.app2]) (fun p h => jo_mem h.2.2) (fun y hy => ?_) fun p q _ _ r => jo_mono ((prl.mp r).imp nlt.mp id)
  obtain ⟨s, q, hq, e⟩ := jo_onto hy
  exact ⟨pair s q, prd_pair trivial hq, by rw [fst_pair, snd_pair]; exact e⟩

/-! ### The names over ω·m, ω², ω -/

variable (𝔐) in
/-- The numbers below m. -/
def Bl (m : 𝔐.N) : Set 𝔐.N := {u | u < m}
theorem bl_lin (m : 𝔐.N) : Lin (Bl 𝔐 m) (NLt 𝔐) := nlt_lin.sub (set0 (by bdd)) fun _ _ => trivial

/-- ω^ω·(ω·B) ≅ ω^(ω+1)·B for a set B of numbers. -/
theorem lam_mul {D B : Set 𝔐.N} (l : Lin D (L2 𝔐)) (lB : Lin B (NLt 𝔐)) (hD : ∀ x, x ∈ D ↔ x = pair (fst x) (snd x) ∧ fst x ∈ B) :
    ∃ F, Iso (PrD D (WD 𝔐)) (PrL (L2 𝔐) (WL 𝔐)) (PrD B (ΛD 𝔐)) (PrL (NLt 𝔐) (ΛL 𝔐)) F := by
  refine iso_mk (prd_lin l w_lin) (prd_lin lB lam_lin) (g := fun p => pair (fst (fst p)) (jo (snd (fst p)) (snd p))) (by rdd [fn_jo.app2]) (fun p h => prd_pair ((hD _).mp h.2.1).2 (jo_mem h.2.2)) (fun y hy => ?_) fun p q _ _ r => ?_
  · obtain ⟨s, q, hq, e⟩ := jo_onto hy.2.2
    refine ⟨pair (pair (fst y) s) q, prd_pair ((hD _).mpr ⟨by rw [fst_pair, snd_pair], by rw [fst_pair]; exact hy.2.1⟩) hq, ?_⟩
    simp only [fst_pair, snd_pair]; rw [e]; exact hy.1.symm
  · rw [prl_pair, nlt]
    rw [prl, l2] at r
    rcases r with (r | ⟨r, r'⟩) | ⟨r, r'⟩
    · exact .inl r
    · exact .inr ⟨r, jo_mono (.inl r')⟩
    · exact .inr ⟨by rw [r], jo_mono (.inr ⟨by rw [r], r'⟩)⟩

/-- **N(ω·m) ≅ ω^(ω^(ω+1)·m)**, for each m ≥ 1 of the model. -/
theorem nm_om {m : 𝔐.N} (m0 : 0 < m) : ∃ F, Iso (NmD (EM 𝔐 m) (L2 𝔐)) (NmL (L2 𝔐)) (Pw (PrD (Bl 𝔐 m) (ΛD 𝔐)) (PrL (NLt 𝔐) (ΛL 𝔐))) (LexL (PrL (NLt 𝔐) (ΛL 𝔐))) F := by
  have l := em_lin (𝔐 := 𝔐) m
  obtain ⟨_, h⟩ := one_om m0
  obtain ⟨_, h⟩ := nm_shift l l h
  obtain ⟨_, k⟩ := lam_mul l (bl_lin m) fun _ => Iff.rfl
  obtain ⟨_, k⟩ := pw_iso (prd_lin l w_lin) (prd_lin (bl_lin m) lam_lin) k
  exact Iso.trans (names_lin l) (pw_lin (prd_lin (bl_lin m) lam_lin)) h k
/-- **N(ω²) ≅ ω^(ω^(ω+1)·ω).** -/
theorem nm_sq : ∃ F, Iso (NmD (E2 𝔐) (L2 𝔐)) (NmL (L2 𝔐)) (Pw (PrD Set.univ (ΛD 𝔐)) (PrL (NLt 𝔐) (ΛL 𝔐))) (LexL (PrL (NLt 𝔐) (ΛL 𝔐))) F := by
  have l := e2_lin (𝔐 := 𝔐)
  obtain ⟨_, h⟩ := one_sq (𝔐 := 𝔐)
  obtain ⟨_, h⟩ := nm_shift l l h
  obtain ⟨_, k⟩ := lam_mul l nlt_lin fun _ => ⟨fun h => ⟨h.1, trivial⟩, fun h => ⟨h.1, trivial, trivial⟩⟩
  obtain ⟨_, k⟩ := pw_iso (prd_lin l w_lin) (prd_lin nlt_lin lam_lin) k
  exact Iso.trans (names_lin l) (pw_lin (prd_lin nlt_lin lam_lin)) h k
/-- **N(ω) ≅ ω^(ω^(ω+1)).** -/
theorem nm_nat : ∃ F, Iso (NmD (Set.univ : Set 𝔐.N) (NLt 𝔐)) (NmL (NLt 𝔐)) (Pw (ΛD 𝔐) (ΛL 𝔐)) (LexL (ΛL 𝔐)) F := by
  obtain ⟨_, h⟩ := one_nat (𝔐 := 𝔐)
  obtain ⟨_, h⟩ := nm_shift nlt_lin nlt_lin h
  obtain ⟨_, k⟩ := lam_iso (𝔐 := 𝔐)
  obtain ⟨_, k⟩ := pw_iso (prd_lin nlt_lin w_lin) lam_lin k
  exact Iso.trans (names_lin nlt_lin) (pw_lin lam_lin) h k

/-! ### The table -/

/-- "ω^(Y·m) is a well-order", for Y = (E, M). -/
def WOt (E M : Set 𝔐.N) (m : 𝔐.N) : Prop := WO (Pw (PrD (Bl 𝔐 m) E) (PrL (NLt 𝔐) M)) (LexL (PrL (NLt 𝔐) M))
/-- "ω^(Y·ω) is a well-order". -/
def WOa (E M : Set 𝔐.N) : Prop := WO (Pw (PrD Set.univ E) (PrL (NLt 𝔐) M)) (LexL (PrL (NLt 𝔐) M))

theorem woc_iff {m : 𝔐.N} (m0 : 0 < m) : WOc 𝔐 m ↔ WOt (ΛD 𝔐) (ΛL 𝔐) m := let ⟨_, h⟩ := nm_om m0; wo_iso (names_lin (em_lin m)) (pw_lin (prd_lin (bl_lin m) lam_lin)) h
theorem wocq_iff : WOcq 𝔐 ↔ WOa (ΛD 𝔐) (ΛL 𝔐) := let ⟨_, h⟩ := nm_sq (𝔐 := 𝔐); wo_iso (names_lin e2_lin) (pw_lin (prd_lin nlt_lin lam_lin)) h
theorem wocs_iff : WOcs 𝔐 ↔ WO (Pw (ΛD 𝔐) (ΛL 𝔐)) (LexL (ΛL 𝔐)) := let ⟨_, h⟩ := nm_nat (𝔐 := 𝔐); wo_iso (names_lin nlt_lin) (pw_lin lam_lin) h
/-- **Closed sets, m points: ω^(ω^(ω+1)·m) is a well-order.** -/
theorem resC_iff {m : 𝔐.N} (m0 : 0 < m) : ResC 𝔐 m ↔ WOt (ΛD 𝔐) (ΛL 𝔐) m := (retC_iff m0).trans (woc_iff m0)
/-- **Closed sets, a standard number of points: ω^(ω^(ω+1)) is a well-order.** -/
theorem resC_std {m : ℕ} (hm : m ≠ 0) : ResC 𝔐 (m : 𝔐.N) ↔ WO (Pw (ΛD 𝔐) (ΛL 𝔐)) (LexL (ΛL 𝔐)) := (retC_std hm).trans wocs_iff
/-- **Closed sets, all m: ω^(ω^(ω+1)·ω) is a well-order.** -/
theorem resC_all : (∀ m, 0 < m → ResC 𝔐 m) ↔ WOa (ΛD 𝔐) (ΛL 𝔐) := retC_all.trans wocq_iff
/-- The conditions of the first table are those with ω in the place of ω^(ω+1): the same sets. -/
theorem wom_eq (m : 𝔐.N) : WOm 𝔐 m ↔ WOt Set.univ (NLt 𝔐) m := by
  have e : EM 𝔐 m = PrD (Bl 𝔐 m) Set.univ := Set.ext fun _ => ⟨fun h => ⟨h.1, h.2, trivial⟩, fun h => ⟨h.1, h.2.1⟩⟩
  unfold WOm WOt; rw [e]; exact Iff.rfl
theorem woq_eq : WOq 𝔐 ↔ WOa Set.univ (NLt 𝔐) := Iff.rfl
theorem res_iff' {m : 𝔐.N} : ResB 𝔐 m ↔ WOt Set.univ (NLt 𝔐) m := ret_iff.trans (wom_eq m)

end LogicUnity.CrossRepo.WeakBase.Nty
