import LogicUnity.CrossRepo.RoadWeakBaseRcoForm
import LogicUnity.CrossRepo.RoadWeakBaseUrdCode

/-!
# WEAK BASE, the tree of a reading, part 2: the tree of a tape is a function of its rows, in every model of RCA₀

`ts p`: the tree `sh p` of the source p, with the raises in front of a seed left out.
* **`tree_rows`**: legal sources with the same rows R_k have the same tree `ts`. So `Tre k U t`, "t is the tree of a source with the rows U at the level k", is a function of k and U (`tre_fun`), and it is given by clauses on rows: `tre_fac`, `tre_rai`, `tre_mov`.
* `low`: a move of level l is not read at a level above l.
No order and no rank occurs.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rco
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical in
theorem ts_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ x, C x = src x (atom (1 + 1)) (if C (tl x) = atom (1 + 1) then atom (1 + 1) else node (1 + 1 + 1) (atom 0) (atom 0) (C (tl x))) (node (1 + 1) (C (mp1 x)) (C (mp2 x)) (sA (L (mpk x)) (rd (leng (mpk x)) (mpw x))))) ∧
    ∀ l, L l = if l = 0 then 0 else cons (C (hd l)) (L (tl l)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => pair
      (src x (atom (1 + 1)) (if fst (ent s (tl x)) = atom (1 + 1) then atom (1 + 1) else node (1 + 1 + 1) (atom 0) (atom 0) (fst (ent s (tl x)))) (node (1 + 1) (fst (ent s (mp1 x))) (fst (ent s (mp2 x))) (sA (snd (ent s (mpk x))) (rd (leng (mpk x)) (mpw x)))))
      (if x = 0 then 0 else cons (fst (ent s (hd x))) (snd (ent s (tl x)))))
    (by unfold node atom; tdd [Fn.src, Fn.mp1, Fn.mp2, Fn.mpk, Fn.mpw, fn_sA.app2, fn_rd.app2, fn_leng.app1])
  refine ⟨fun x => fst (F x), fun x => snd (F x), by rdd [hF.app1], by rdd [hF.app1], fun x => ?_, fun l => ?_⟩
  · obtain ⟨s, h, val⟩ := e x
    beta_reduce
    rw [h, fst_pair]
    refine src_congr (fun h => by rw [val _ (tl_lt h)]) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [val _ a, val _ b, val _ c]
  · obtain ⟨s, h, val⟩ := e l
    beta_reduce
    rw [h, snd_pair]
    split_ifs with h
    · rfl
    · rw [val _ (hd_lt h), val _ (tl_lt h)]
/-- **The tree of a source, the raises in front of a seed left out.** -/
noncomputable def ts (p : 𝔐.N) : 𝔐.N := ts_ex.choose p
noncomputable def tsl (l : 𝔐.N) : 𝔐.N := ts_ex.choose_spec.choose l
theorem fn_ts : Fn fun v : Fin 1 → 𝔐.N => ts (v 0) := ts_ex.choose_spec.choose_spec.1
theorem fn_tsl : Fn fun v : Fin 1 → 𝔐.N => tsl (v 0) := ts_ex.choose_spec.choose_spec.2.1
section
variable {p q K w t a l k i U m n P Q : 𝔐.N}
@[simp] theorem ts_seed : ts (0 : 𝔐.N) = atom (1 + 1) := by rw [ts, ts_ex.choose_spec.choose_spec.2.2.1, src_seed]
open Classical in
theorem ts_rai (t : 𝔐.N) : ts (rai t) = if ts t = atom (1 + 1) then atom (1 + 1) else node (1 + 1 + 1) (atom 0) (atom 0) (ts t) := by
  rw [ts, ts_ex.choose_spec.choose_spec.2.2.1, src_rai, tl_rai]; rfl
@[simp] theorem ts_mov (p q K w : 𝔐.N) : ts (mov p q K w) = node (1 + 1) (ts p) (ts q) (sA (tsl K) (rd (leng K) w)) := by
  rw [ts, ts_ex.choose_spec.choose_spec.2.2.1, src_mov, mp1_mov, mp2_mov, mpk_mov, mpw_mov]; rfl
@[simp] theorem tsl_nil : tsl (0 : 𝔐.N) = 0 := by rw [tsl, ts_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem tsl_ne (h : l ≠ 0) : tsl l = cons (ts (hd l)) (tsl (tl l)) := by rw [tsl, ts_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem tsl_nth (l i : 𝔐.N) : leng (tsl l) = leng l ∧ (i < leng l → nth (tsl l) i = ts (nth l i)) := by
  refine strong2 (R := fun l i => leng (tsl l) = leng l ∧ (i < leng l → nth (tsl l) i = ts (nth l i))) (by rdd [fn_leng.app1, fn_tsl.app1, fn_nth.app2, fn_ts.app1]) (fun l ih i => ?_) l i
  by_cases l0 : l = 0
  · subst l0; rw [tsl_nil]; exact ⟨rfl, fun h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)⟩
  rw [tsl_ne l0, leng_cons, (ih _ (tl_lt l0) 0).1, Skl.leng_ne l0]
  refine ⟨rfl, fun h => ?_⟩
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · rw [nth_zero, Skl.nth_hd l0]
  · rw [nth_succ, Skl.nth_tl l0]; exact (ih _ (tl_lt l0) j).2 (lt_of_add_lt_add_right h)

/-! ### Tapes of a seed, and the level of a move -/

theorem mo_long (hm : Mo m) (k : 𝔐.N) : RR k m ≠ fac := fun h => by
  have := congrArg leng h
  rw [hm.rows, Skl.leng_app, Skl.leng_app, leng_fac] at this
  exact ((hm.fr1 _).2.2.2.trans_lt (lt_add_of_pos_right _ ((Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).trans_le le_self_add))).ne this.symm
/-- The tape F belongs to the seed, with raises. -/
theorem ts_fac (h : Leg p) (e : RR k p = fac) : ts p = atom (1 + 1) := by
  refine strong2 (R := fun p k => Leg p → RR k p = fac → ts p = atom (1 + 1)) (by unfold atom; rdd [sig_leg.ap1, fn_RR.app2, fn_ts.app1]) (fun p ih k h e => ?_) p k h e
  rcases leg_iff.mp h with rfl | ⟨c, l⟩ | c
  · exact ts_seed
  · have p0 : p ≠ 0 := fun k => by rw [k] at c; exact cons_ne _ _ c.symm
    rw [c, RR_rai] at e
    rw [c, ts_rai, if_pos (ih _ (tl_lt p0) _ l e)]
  · exact absurd e (mo_long ⟨h, c.1⟩ k)
theorem fac_ts (h : Leg p) (e : ts p = atom (1 + 1)) (k : 𝔐.N) : RR k p = fac := by
  refine strong2 (R := fun p k => Leg p → ts p = atom (1 + 1) → RR k p = fac) (by unfold atom; rdd [sig_leg.ap1, fn_RR.app2, fn_ts.app1]) (fun p ih k h e => ?_) p k h e
  rcases leg_iff.mp h with rfl | ⟨c, l⟩ | c
  · exact RR_seed _
  · have p0 : p ≠ 0 := fun k => by rw [k] at c; exact cons_ne _ _ c.symm
    rw [c, ts_rai] at e
    rw [c, RR_rai]
    refine ih _ (tl_lt p0) _ l ?_
    by_contra n
    rw [if_neg n] at e; exact node_ne_atom _ _ _ _ _ e
  · rw [c.1, ts_mov] at e; exact absurd e (node_ne_atom _ _ _ _ _)
/-- A source with the rows of a move of level l is read at a level ≤ l. -/
theorem low (h : Leg p) (hm : Mo m) (e : RR k p = RR l m) : k ≤ l := by
  refine strong2 (R := fun p k => Leg p → RR k p = RR l m → k ≤ l) (by rdd [sig_leg.ap1, fn_RR.app2]) (fun p ih k h e => ?_) p k h e
  rcases leg_iff.mp h with rfl | ⟨c, g⟩ | c
  · rw [RR_seed] at e; exact absurd e.symm (mo_long hm l)
  · have p0 : p ≠ 0 := fun k => by rw [k] at c; exact cons_ne _ _ c.symm
    rw [c, RR_rai] at e
    exact (lt_succ_self k).le.trans (ih _ (tl_lt p0) _ g e)
  · have hp : Mo p := ⟨h, c.1⟩
    exact (move_eq hp hm (.inl rfl) (.inl rfl) (congrArg (app · 0) e) (base_eq hp hm e)).1.le

/-! ### The theorem -/

theorem blocks_leng (hu : Mo m) (hv : Mo n) (h : RR k m = RR k n) : leng (mpw m) = leng (mpw n) := by
  obtain ⟨-, -, -, -, -, A3⟩ := move_eq hu hv (.inl rfl) (.inl rfl) (congrArg (app · 0) h) (base_eq hu hv h)
  obtain ⟨-, -, -, -, -, B3⟩ := move_eq hv hu (.inl rfl) (.inl rfl) (congrArg (app · 0) h.symm) (base_eq hu hv h).symm
  have L0 {k P Q j : 𝔐.N} : ¬ leng (Lb k P Q j) ≤ leng (0 : 𝔐.N) := by rw [leng_nil]; exact (Skl.zero_lt_leng (Lb_ne0 _ _ _ _)).not_ge
  exact le_antisymm (not_lt.mp fun r => L0 (A3 r).1) (not_lt.mp fun r => L0 (B3 r).1)

/-- **The tree of a reading is a function of the rows**: legal sources with the same rows R_k have the same tree. -/
theorem tree_rows (hp : Leg p) (hq : Leg q) (h : RR k p = RR k q) : ts p = ts q := by
  refine strong3 (R := fun p q k => Leg p → Leg q → RR k p = RR k q → ts p = ts q) (by rdd [sig_leg.ap1, fn_RR.app2, fn_ts.app1]) (fun p ih q k hp hq h => ?_) p q k hp hq h
  by_cases f : RR k p = fac
  · rw [ts_fac hp f, ts_fac hq (h.symm.trans f)]
  have r0 {p : 𝔐.N} (c : p = rai (tl p)) : p ≠ 0 := fun k => by rw [k] at c; exact cons_ne _ _ c.symm
  rcases leg_iff.mp hp with rfl | ⟨c, g⟩ | c <;> rcases leg_iff.mp hq with rfl | ⟨c', g'⟩ | c'
  · rfl
  · exact absurd (RR_seed _) f
  · exact absurd (RR_seed _) f
  · exact absurd (h.trans (RR_seed _)) f
  · rw [c, c', RR_rai, RR_rai] at h
    rw [c, c', ts_rai, ts_rai, ih _ (tl_lt (r0 c)) _ _ g g' h]
  · rw [c, RR_rai] at h
    exact absurd (low g ⟨hq, c'.1⟩ h) (lt_succ_self k).not_ge
  · exact absurd (h.trans (RR_seed _)) f
  · rw [c', RR_rai] at h
    exact absurd (low g' ⟨hp, c.1⟩ h.symm) (lt_succ_self k).not_ge
  have hu : Mo p := ⟨hp, c.1⟩
  have hv : Mo q := ⟨hq, c'.1⟩
  have p0 : p ≠ 0 := fun k => by rw [k] at c; exact cons_ne _ _ c.1.symm
  obtain ⟨-, b, d, A1, -, -⟩ := move_eq hu hv (.inl rfl) (.inl rfl) (congrArg (app · 0) h) (base_eq hu hv h)
  have lw := blocks_leng hu hv h
  obtain ⟨l1, l2, l3, -⟩ := mp_lt p0
  have v1 := ih _ l1 _ k hu.leg.1 hv.leg.1 b
  have v2 := ih _ l2 _ k hu.leg.2.1 hv.leg.2.1 d
  have v3 : sA (tsl (mpk p)) (rd (leng (mpk p)) (mpw p)) = sA (tsl (mpk q)) (rd (leng (mpk q)) (mpw q)) := by
    rw [← (tsl_nth (mpk p) 0).1, ← (tsl_nth (mpk q) 0).1]
    refine sA_eq lw (by rw [(tsl_nth _ 0).1]; exact hu.leg.2.2.2) fun r hr => ?_
    rw [(tsl_nth _ 0).1, (tsl_nth _ 0).1]
    have s := A1 r hr (lw ▸ hr)
    unfold Lr at s ⊢
    refine s.imp_left fun ⟨c, c', g⟩ => ⟨c, c', ?_⟩
    rw [nth_Rl _ _ _ c, nth_Rl _ _ _ c'] at g
    rw [(tsl_nth _ _).2 c, (tsl_nth _ _).2 c']
    exact ih _ ((nth_le _ _).trans_lt l3) _ _ (hu.leg.2.2.1 _ c) (hv.leg.2.2.1 _ c') g
  rw [hu.2, hv.2, ts_mov, ts_mov, v1, v2, v3]

/-! ### The tree of a list of rows -/

/-- t is the tree of the rows U, read at the level k. -/
def Tre (k U t : 𝔐.N) : Prop := ∃ p, Leg p ∧ RR k p = U ∧ ts p = t
/-- **At most one tree belongs to the rows U at the level k.** -/
theorem tre_fun {t t' : 𝔐.N} (h : Tre k U t) (h' : Tre k U t') : t = t' := by
  obtain ⟨p, a, b, rfl⟩ := h; obtain ⟨q, a', b', rfl⟩ := h'
  exact tree_rows a a' (b.trans b'.symm)
theorem tre_fac (k : 𝔐.N) : Tre k fac (atom (1 + 1)) := ⟨0, leg_seed, RR_seed _, ts_seed⟩
/-- Rows that are read at the level k + 1 are read at the level k, too. -/
theorem tre_rai (h : Tre (k + 1) U t) (f : U ≠ fac) : Tre k U (node (1 + 1 + 1) (atom 0) (atom 0) t) := by
  obtain ⟨p, a, b, rfl⟩ := h
  exact ⟨rai p, leg_rai.mpr a, by rw [RR_rai, b], by rw [ts_rai, if_neg fun e => f (b.symm.trans (fac_ts a e _))]⟩
/-- The rows of a move: P, the fixed rows with the second piece Q, and the blocks of the word w over the rows of the kids K. The kids enter with their trees only. -/
theorem tre_mov {x y : 𝔐.N} (hP : Tre k P x) (hQ : Tre k Q y) (hK : Ls K) (kK : ∀ i, i < leng K → Leg (nth K i)) (hw : Ls w) (sw : Skl.Scp (leng K) w) :
    Tre k (mvR k P Q (leng K) (Rl k K) w) (node (1 + 1) x y (sA (tsl K) (rd (leng K) w))) := by
  obtain ⟨p, a, rfl, rfl⟩ := hP; obtain ⟨q, a', rfl, rfl⟩ := hQ
  exact ⟨mov p q K w, leg_mov.mpr ⟨a, a', ⟨hK, kK⟩, hw, sw⟩, by rw [RR_mov], ts_mov _ _ _ _⟩
end

end LogicUnity.CrossRepo.WeakBase.Rco
