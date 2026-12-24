import LogicUnity.CrossRepo.RoadWeakBaseNamTab
import LogicUnity.CrossRepo.RoadWeakBaseCltGood
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpDef

/-!
# WEAK BASE: on ℕ the level with β + ξ in a model is the level `rep (β + ·)`

For a well-order (D, L) on a set of natural numbers let α = ω^κ, κ its order type. `ev` sends a name over (D, L) to its value, an ordinal below α.

* `ev_lt`, `ev_add`, `ev_onto`: the order and the sum of names are the order and the sum of ordinals, and every ordinal below α has a name.
* `eas_true`, `tig_true`, `stop_true`: the arithmetical relations are `Easier`, `Tight`, `Stop` of the level.
* **`closedB_true`**: a tuple is closed iff its set of values is `ClS (β + ·)`. **`copB_true`**: two closed tuples are copies of one pattern iff their sets of values satisfy `IsoS (β + ·)`, which by `rep_iso` means that they are copies of one pattern of `rep (β + ·)`.
* `mul_true`: a function with the properties `MulF` is ξ ↦ ω·ξ.
-/

namespace LogicUnity.CrossRepo.WeakBase

/-- In every model a copy of a closed tuple is closed. -/
theorem copB_closed {𝔐 : Model} [RCA0 𝔐] {D L : Set 𝔐.N} (l : Lin D L) {B y c : 𝔐.N} (hB : B ∈ Pw D L) (hy : ClosedB D L B y) (h : CopB D L B y c) : ClosedB D L B c := by
  have F := h.form l hB hy
  have P := F.PI l hy.tup
  have e := h.tup.len
  refine ⟨e.symm ▸ h.tup, ?_, fun p hp q hq z hz s => ?_, fun z hz q hq a => ?_⟩
  · obtain ⟨p, hp, z⟩ := hy.zero
    exact ⟨p, e.symm ▸ hp, (h.zero p hp).mp z⟩
  · have hq := e ▸ hq
    obtain ⟨k, k1, k2, k3⟩ := stop_pre s
    obtain ⟨d1, d2, -⟩ := F.dom q hq
    have k1 := d2 ▸ k1
    obtain ⟨r, hr, r1, r2⟩ := hy.prefixes hq (k + 1) ((RCA0.succ_le _ _).mpr k1)
    obtain ⟨g1, g2, -⟩ := F.dom r hr
    refine ⟨r, e.symm ▸ hr, seq_ext g1 hz.1 (g2.trans (r1.trans k2.symm)) fun i hi => ?_⟩
    have hi : i < k + 1 := r1 ▸ g2 ▸ hi
    rw [k3 i hi]
    exact ((P _ _ _ _ ⟨r, hr, i, r1.symm ▸ hi, rfl, rfl⟩ ⟨q, hq, i, hi.trans_le ((RCA0.succ_le _ _).mpr k1), rfl, rfl⟩).2).mp (r2 i hi)
  · have hq := e ▸ hq
    obtain ⟨x, hx, b⟩ := (h.val q hq).mpr ⟨z, hz, a⟩
    obtain ⟨r, hr, rfl⟩ := hy.pre x hx q hq b
    exact ⟨r, e.symm ▸ hr, add_canc l hB (F.dom r hr).1 hz.1 ((h.map r hr q hq).mp b) a⟩

end LogicUnity.CrossRepo.WeakBase

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainMeasBoth (sm_app)

set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem sm_lt {φ : ℕ → Ordinal.{0}} {k : Ordinal.{0}} : ∀ {l : List ℕ}, (∀ a, a ∈ l → φ a < k) → sm φ l < ω ^ k
  | [], _ => pw_pos k
  | a :: l, h => isPrincipal_add_omega0_opow k ((opow_lt_opow_iff_right one_lt_omega0).mpr (h a List.mem_cons_self)) (sm_lt fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- φ is the rank in (D, L), and κ the order type. -/
structure Rk (D L : Set ℕ) (φ : ℕ → Ordinal.{0}) (κ : Ordinal.{0}) : Prop where
  lt : ∀ a b, a ∈ D → b ∈ D → (Lt L a b ↔ φ a < φ b)
  on : ∀ o, (∃ a, a ∈ D ∧ φ a = o) ↔ o < κ

/-- The entries as a list. -/
noncomputable def ul (x : ℕ) : List ℕ := (List.range (ln x)).map (en x)
/-- **The value of a name.** -/
noncomputable def ev (φ : ℕ → Ordinal.{0}) (x : ℕ) : Ordinal.{0} := sm φ (ul x)

theorem ul_len (x : ℕ) : (ul x).length = ln x := by simp [ul]
theorem ul_get (x i : ℕ) (h : i < (ul x).length) : (ul x)[i] = en x i := by simp [ul]
theorem ul_drop {x k : ℕ} (h : k < ln x) : (ul x).drop k = en x k :: (ul x).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (ul_len x ▸ h), ul_get]
theorem ul_take {x y k : ℕ} (hx : k ≤ ln x) (hy : k ≤ ln y) (h : ∀ i, i < k → en x i = en y i) : (ul x).take k = (ul y).take k := by
  refine List.ext_getElem (by simp [ul_len, hx, hy]) fun i h1 h2 => ?_
  have hi : i < k := by simp at h1; omega
  rw [List.getElem_take, List.getElem_take, ul_get, ul_get, h i hi]
theorem ev_split (φ : ℕ → Ordinal.{0}) (x k : ℕ) : ev φ x = sm φ ((ul x).take k) + sm φ ((ul x).drop k) := by rw [← sm_app, List.take_append_drop]; rfl
theorem mem_drop {x k a : ℕ} (h : a ∈ (ul x).drop k) : ∃ i, k ≤ i ∧ i < ln x ∧ a = en x i := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  rw [List.length_drop, ul_len] at hi
  exact ⟨k + i, by omega, by omega, by rw [List.getElem_drop, ul_get]⟩

section
variable {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Rk D L φ κ)
include l R

theorem ent_dom {x i : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hi : i < ln x) : en x i ∈ D := hx.2.1 i hi
theorem ent_down {x i j : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hi : i < ln x) (ij : j ≤ i) : φ (en x i) ≤ φ (en x j) := by
  rcases ij.eq_or_lt with rfl | q
  · exact le_rfl
  · exact not_lt.mp fun c => hx.2.2 i hi j q ((R.lt _ _ (ent_dom l R hx (q.trans hi)) (ent_dom l R hx hi)).mpr c)

theorem ev_mono {x y : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hy : y ∈ Pw (𝔐 := standard) D L) (h : LexS (𝔐 := standard) L x y) : ev φ x < ev φ y := by
  obtain ⟨k, k1, k2, k3, k4⟩ := lexS_N.mp h
  rw [ev_split φ x k, ev_split φ y k, ul_take k2 k1.le k3, ul_drop k1]
  refine (add_lt_add_iff_left _).mpr (lt_of_lt_of_le (sm_lt fun a ha => ?_) (show ω ^ φ (en y k) ≤ ω ^ φ (en y k) + _ from le_self_add))
  obtain ⟨i, i1, i2, rfl⟩ := mem_drop ha
  rcases k4 with q | ⟨q, r⟩
  · omega
  · exact (ent_down l R hx i2 i1).trans_lt ((R.lt _ _ (ent_dom l R hx q) (ent_dom l R hy k1)).mp r)

theorem ev_lt {x y : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hy : y ∈ Pw (𝔐 := standard) D L) : LexS (𝔐 := standard) L x y ↔ ev φ x < ev φ y := by
  refine ⟨ev_mono l R hx hy, fun h => ?_⟩
  rcases (pw_lin l).tot _ _ hx hy with q | q | q
  · exact lexL.mp q
  · exact absurd h (q ▸ lt_irrefl _)
  · exact absurd h (ev_mono l R hy hx (lexL.mp q)).asymm

theorem ev_inj {x y : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hy : y ∈ Pw (𝔐 := standard) D L) (h : ev φ x = ev φ y) : x = y := by
  rcases (pw_lin l).tot _ _ hx hy with q | q | q
  · exact absurd (ev_mono l R hx hy (lexL.mp q)) (h ▸ lt_irrefl _)
  · exact q
  · exact absurd (ev_mono l R hy hx (lexL.mp q)) (h ▸ lt_irrefl _)

theorem ev_sum {a b c : ℕ} (ha : a ∈ Pw (𝔐 := standard) D L) (hb : b ∈ Pw (𝔐 := standard) D L) (h : AddR (𝔐 := standard) L a b c) : ev φ c = ev φ a + ev φ b := by
  rcases add_N.mp h with ⟨h1, rfl⟩ | ⟨h1, k, -, h2, h3, h4, h5⟩
  · have : ul b = [] := List.length_eq_zero_iff.mp ((ul_len b).trans h1)
    rw [show ev φ b = 0 by rw [ev, this]; rfl, add_zero]
  · obtain ⟨k1, -, k3⟩ := cut_N.mp h2
    have b0 : 0 < ln b := Nat.pos_of_ne_zero h1
    have e : (ul c).drop k = ul b := by
      refine List.ext_getElem (by rw [List.length_drop, ul_len, ul_len, h3]; omega) fun i i1 i2 => ?_
      rw [List.getElem_drop, ul_get, ul_get]; exact h5 i (ul_len b ▸ i2)
    rw [ev_split φ c k, e, ul_take (by omega) k1 h4, ev_split φ a k, add_assoc]
    congr 1
    have hb0 : ul b = en b 0 :: (ul b).drop 1 := by have := ul_drop b0; rwa [List.drop_zero] at this
    refine (pw_absorb (γ := φ (en b 0)) (sm_lt fun z hz => ?_) ?_).symm
    · obtain ⟨i, i1, i2, rfl⟩ := mem_drop hz
      exact (R.lt _ _ (ent_dom l R ha i2) (ent_dom l R hb b0)).mp (k3 i i2 i1)
    · exact (show ω ^ φ (en b 0) ≤ ω ^ φ (en b 0) + _ from le_self_add).trans_eq (congrArg (sm φ) hb0).symm

/-- **The sum of names is the sum of ordinals.** -/
theorem ev_add {a b c : ℕ} (ha : a ∈ Pw (𝔐 := standard) D L) (hb : b ∈ Pw (𝔐 := standard) D L) (hc : c ∈ Pw (𝔐 := standard) D L) : AddR (𝔐 := standard) L a b c ↔ ev φ c = ev φ a + ev φ b := by
  refine ⟨ev_sum l R ha hb, fun h => ?_⟩
  obtain ⟨z, hz, s⟩ := (val_iff l ha hc).mpr fun q => absurd (ev_mono l R hc ha q) (not_lt.mpr (h ▸ le_self_add))
  rw [ev_sum l R ha hz s] at h
  rwa [ev_inj l R hz hb (add_left_cancel h)] at s

theorem ev_bd {x : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) : ev φ x < ω ^ κ := sm_lt fun a ha => by
  obtain ⟨i, -, hi, rfl⟩ := mem_drop (k := 0) (by rwa [List.drop_zero]); exact (R.on _).mp ⟨_, ent_dom l R hx hi, rfl⟩

/-- **Every ordinal below ω^κ has a name.** -/
theorem ev_onto {o : Ordinal.{0}} (ho : o < ω ^ κ) : ∃ x, x ∈ Pw (𝔐 := standard) D L ∧ ev φ x = o := by
  obtain ⟨M, hM, rfl⟩ := MainBenchMrp.exists_nf o
  have lt (a : Ordinal.{0}) (ha : a ∈ M) : a < κ := by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
    by_contra c
    have : ω ^ κ ≤ sm id (s ++ a :: t) := by
      clear ho hM ha
      induction s with
      | nil => exact (opow_le_opow_right omega0_pos (not_lt.mp c)).trans le_self_add
      | cons b s ih => exact ih.trans le_add_self
    exact absurd ho (not_lt.mpr this)
  let P (i y : standard.N) : Prop := ∀ h : (show ℕ from i) < M.length, (show ℕ from y) ∈ D ∧ φ y = M[(show ℕ from i)]
  obtain ⟨x, x1, x2, x3⟩ := exists_seq (𝔐 := standard) (R := P) ((Fn0.memF (𝔐 := standard) (X := relSet P) (Set.mem_univ _) (.pair (.var 0) (.var 1))).of_iff fun v => mem_relSet.symm) M.length
    fun i hi => by obtain ⟨a, a1, a2⟩ := (R.on _).mpr (lt _ (List.getElem_mem (l := M) (n := i) hi)); exact ⟨a, fun _ => ⟨a1, a2⟩⟩
  have hl : ln x = M.length := x2
  have at' (i : ℕ) (hi : i < M.length) : en x i ∈ D ∧ φ (en x i) = M[i] := x3 i hi hi
  refine ⟨x, ⟨x1, fun i hi => (at' i (hl ▸ hi)).1, fun i hi j hj q => ?_⟩, ?_⟩
  · have hi : (show ℕ from i) < M.length := hl ▸ hi
    have hj' : (show ℕ from j) < M.length := lt_trans (show (show ℕ from j) < (show ℕ from i) from hj) hi
    have a := (R.lt _ _ (at' j hj').1 (at' i hi).1).mp q
    rw [(at' j hj').2, (at' i hi).2] at a
    exact absurd a (not_lt.mpr (List.pairwise_iff_getElem.mp hM _ _ hj' hi hj))
  · have : (ul x).map φ = M := List.ext_getElem (by simp [ul_len, hl]) fun i h1 h2 => by rw [List.getElem_map, ul_get]; exact (at' i h2).2
    rw [← this, ev, MainBenchMrp.sm_map]; rfl

/-! ### The relations -/

theorem ev_zero {x : ℕ} (h : ln x = 0) : ev φ x = 0 := by rw [ev, List.length_eq_zero_iff.mp ((ul_len x).trans h)]; rfl
theorem ev_pos {x : ℕ} (h : ev φ x = 0) : ln x = 0 := by
  by_contra c
  have := ul_drop (Nat.pos_of_ne_zero c)
  rw [List.drop_zero] at this
  rw [ev, this] at h
  exact absurd (le_self_add.trans h.le) (not_le.mpr (pw_pos _))
theorem ev_one {x : ℕ} (h : ln x = 1) : ev φ x = ω ^ φ (en x 0) := by
  have : ul x = [en x 0] := by unfold ul; rw [h]; rfl
  rw [ev, this]; exact add_zero _
theorem ev_log {x : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (h : ln x ≠ 0) : log ω (ev φ x) = φ (en x 0) := by
  have p := Nat.pos_of_ne_zero h
  have e := ul_drop p
  rw [List.drop_zero] at e
  have lo : ω ^ φ (en x 0) ≤ ev φ x := by rw [ev, e]; exact le_self_add
  have hi : ev φ x < ω ^ Order.succ (φ (en x 0)) := sm_lt fun a ha => by
    obtain ⟨i, -, hi, rfl⟩ := mem_drop (k := 0) (by rwa [List.drop_zero]); exact Order.lt_succ_of_le (ent_down l R hx hi (Nat.zero_le _))
  have ne : ev φ x ≠ 0 := fun q => h (ev_pos l R q)
  exact le_antisymm (Order.lt_succ_iff.mp ((lt_opow_iff_log_lt one_lt_omega0 ne).mp hi)) ((opow_le_iff_le_log one_lt_omega0 ne).mp lo)

theorem one_mk {a : ℕ} (ha : a ∈ D) : ∃ e, e ∈ Pw (𝔐 := standard) D L ∧ ln e = 1 ∧ en e 0 = a := by
  obtain ⟨e, h1, h2, h3⟩ := one_term (𝔐 := standard) a
  exact ⟨e, PowR.pw (𝔐 := standard) ⟨h1, h2, h3⟩ ha, h2, h3⟩

theorem sub_ex {x y : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hy : y ∈ Pw (𝔐 := standard) D L) (h : ev φ x ≤ ev φ y) : ∃ d, d ∈ Pw (𝔐 := standard) D L ∧ AddR (𝔐 := standard) L x d y ∧ ev φ y - ev φ x = ev φ d := by
  obtain ⟨d, hd, a⟩ := (val_iff l hx hy).mpr fun q => absurd ((ev_lt l R hy hx).mp q) (not_lt.mpr h)
  exact ⟨d, hd, a, by rw [(ev_add l R hx hd hy).mp a, Ordinal.add_sub_cancel]⟩

/-- The point of the world with the name x. -/
noncomputable def pt {x : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) : Iio (ω ^ κ) := ⟨ev φ x, ev_bd l R hx⟩

theorem eas_true {x x' y y' : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hx' : x' ∈ Pw (𝔐 := standard) D L) (hy : y ∈ Pw (𝔐 := standard) D L) (hy' : y' ∈ Pw (𝔐 := standard) D L) (h : ev φ x ≤ ev φ x') (k : ev φ y ≤ ev φ y') :
    EasR (𝔐 := standard) D L x x' y y' ↔ MainBenchMrp.Easier (pt l R hx) (pt l R hx') (pt l R hy) (pt l R hy') := by
  refine Iff.trans ?_ (MainBenchMrp.easier_iff (α := ω ^ κ) h k).symm
  change _ ↔ ev φ x' - ev φ x ≤ ev φ y' - ev φ y
  constructor
  · rintro ⟨d, e, hd, he, a, b, q⟩
    rw [(ev_add l R hx hd hx').mp a, (ev_add l R hy he hy').mp b, Ordinal.add_sub_cancel, Ordinal.add_sub_cancel]
    exact not_lt.mp fun z => q ((ev_lt l R he hd).mpr z)
  · intro q
    obtain ⟨d, hd, a, e1⟩ := sub_ex l R hx hx' h
    obtain ⟨e, he, b, e2⟩ := sub_ex l R hy hy' k
    rw [e1, e2] at q
    exact ⟨d, e, hd, he, a, b, fun z => absurd ((ev_lt l R he hd).mp z) (not_lt.mpr q)⟩

theorem tig_true {x y : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hy : y ∈ Pw (𝔐 := standard) D L) : TigR (𝔐 := standard) D L x y ↔ MainBenchMrp.Tight (pt l R hx) (pt l R hy) := by
  refine Iff.trans ?_ MainBenchMrp.tight_iff.symm
  change _ ↔ ∃ ε, ev φ y = ev φ x + ω ^ ε
  constructor
  · rintro ⟨e, he, e1, a⟩
    exact ⟨_, by rw [(ev_add l R hx he hy).mp a, ev_one l R e1]⟩
  · rintro ⟨ε, q⟩
    have : ε < κ := (opow_lt_opow_iff_right one_lt_omega0).mp ((le_add_self.trans q.ge).trans_lt (ev_bd l R hy))
    obtain ⟨a, ha, rfl⟩ := (R.on _).mpr this
    obtain ⟨e, he, e1, e2⟩ := one_mk l R ha
    exact ⟨e, he, e1, (ev_add l R hx he hy).mpr (by rw [q, ev_one l R e1, e2])⟩

theorem stop_true {x y z : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hy : y ∈ Pw (𝔐 := standard) D L) (hz : z ∈ Pw (𝔐 := standard) D L) (h : ev φ x < ev φ y) : StopR (𝔐 := standard) D L x y z ↔ MainBenchMrp.Stop (pt l R hx) (pt l R hy) (pt l R hz) := by
  refine Iff.trans ?_ (MainBenchMrp.stop_iff (α := ω ^ κ) h).symm
  change _ ↔ ev φ z = ev φ x + ω ^ log ω (ev φ y - ev φ x)
  constructor
  · rintro ⟨d, t, hd, d0, a, ht, t1, e, b⟩
    rw [(ev_add l R hx ht hz).mp b, (ev_add l R hx hd hy).mp a, Ordinal.add_sub_cancel, ev_log l R hd d0, ev_one l R t1]
    exact congrArg (fun u => ev φ x + ω ^ φ u) e
  · intro q
    obtain ⟨d, hd, a, e1⟩ := sub_ex l R hx hy h.le
    have d0 : ln d ≠ 0 := fun c => by
      have := (ev_add l R hx hd hy).mp a
      rw [ev_zero l R c, add_zero] at this; exact h.ne this.symm
    obtain ⟨t, ht, t1, t2⟩ := one_mk l R (ent_dom l R hd (Nat.pos_of_ne_zero d0))
    exact ⟨d, t, hd, d0, a, ht, t1, t2, (ev_add l R hx ht hz).mpr (by rw [q, e1, ev_log l R hd d0, ev_one l R t1, t2])⟩

theorem stop_lt {x y z : ℕ} (hx : x ∈ Pw (𝔐 := standard) D L) (hy : y ∈ Pw (𝔐 := standard) D L) (h : StopR (𝔐 := standard) D L x y z) : ev φ x < ev φ y := by
  obtain ⟨d, t, hd, d0, a, -⟩ := h
  rw [(ev_add l R hx hd hy).mp a]
  exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr fun q => d0 (ev_pos l R q))

/-! ### Closed sets and copies -/

omit l R in
/-- The set of the values of a tuple. -/
def vs (φ : ℕ → Ordinal.{0}) (κ : Ordinal.{0}) (y : ℕ) : Set (Iio (ω ^ κ)) := {p | ∃ q, q < ln y ∧ ev φ (en y q) = p.1}

/-- **Closed tuples are the closed sets of the level.** -/
theorem closedB_true {B y : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hy : Tup (𝔐 := standard) (Pw D L) (LexL L) (ln y) y) : ClosedB (𝔐 := standard) D L B y ↔ MainBenchMrp.ClS (fun x => ev φ B + x) (vs φ κ y) := by
  have W (p : ℕ) (hp : p < ln y) : en y p ∈ Pw (𝔐 := standard) D L := hy.dom p hp
  constructor
  · intro h
    refine ⟨?_, fun x hx => ?_, ?_⟩
    · rintro x ⟨p, hp, ex⟩ y' ⟨q, hq, ey⟩ xy z hz
      obtain ⟨z', hz', ez⟩ := ev_onto l R z.2
      obtain rfl : pt l R (W p hp) = x := Subtype.ext ex
      obtain rfl : pt l R (W q hq) = y' := Subtype.ext ey
      obtain rfl : pt l R hz' = z := Subtype.ext ez
      obtain ⟨r, hr, e⟩ := h.stop p hp q hq z' hz' ((stop_true l R (W p hp) (W q hq) hz' xy).mpr hz)
      exact ⟨r, hr, congrArg (ev φ) e⟩
    · obtain ⟨p, hp, e⟩ := h.zero
      exact ⟨p, hp, (ev_zero l R e).trans hx.symm⟩
    · rintro x y' e ⟨q, hq, ey⟩
      obtain ⟨z', hz', ez⟩ := ev_onto l R x.2
      obtain ⟨r, hr, e'⟩ := h.pre z' hz' q hq ((ev_add l R hB hz' (W q hq)).mpr (by rw [ez, ey]; exact e.symm))
      exact ⟨r, hr, (congrArg (ev φ) e').trans ez⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨hy, ?_, fun p hp q hq z hz s => ?_, fun z hz q hq a => ?_⟩
    · obtain ⟨p, hp, e⟩ := h2 ⟨0, pw_pos κ⟩ rfl
      exact ⟨p, hp, ev_pos l R e⟩
    · have xy := stop_lt l R (W p hp) (W q hq) s
      obtain ⟨r, hr, e⟩ := h1 (pt l R (W p hp)) ⟨p, hp, rfl⟩ (pt l R (W q hq)) ⟨q, hq, rfl⟩ xy (pt l R hz) ((stop_true l R (W p hp) (W q hq) hz xy).mp s)
      exact ⟨r, hr, ev_inj l R (W r hr) hz e⟩
    · obtain ⟨r, hr, e⟩ := h3 (pt l R hz) (pt l R (W q hq)) ((ev_add l R hB hz (W q hq)).mp a).symm ⟨q, hq, rfl⟩
      exact ⟨r, hr, ev_inj l R (W r hr) hz e⟩

/-- The values of a tuple in increasing order. -/
theorem enum {y n : ℕ} (hn : ln y = n) (hy : Tup (𝔐 := standard) (Pw D L) (LexL L) (ln y) y) : ∃ e : Fin n ≃o vs φ κ y, ∀ i, ((e i).1 : Ordinal.{0}) = ev φ (en y i) := by
  subst hn
  have W (p : ℕ) (hp : p < ln y) : en y p ∈ Pw (𝔐 := standard) D L := hy.dom p hp
  let f (i : Fin (ln y)) : vs φ κ y := ⟨pt l R (W i i.2), i, i.2, rfl⟩
  have hf : StrictMono f := fun i j h => (ev_lt l R (W i i.2) (W j j.2)).mp (lexL.mp (hy.inc (j : ℕ) j.2 (i : ℕ) h))
  exact ⟨hf.orderIsoOfSurjective f fun ⟨x, q, hq, e⟩ => ⟨⟨q, hq⟩, Subtype.ext (Subtype.ext e)⟩, fun i => rfl⟩

/-- **Two closed tuples of the same length are copies of one pattern iff the sets of their values are.** -/
theorem copB_true {B y c : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hy : ClosedB (𝔐 := standard) D L B y) (hc : ClosedB (𝔐 := standard) D L B c) (e : ln c = ln y) :
    CopB (𝔐 := standard) D L B y c ↔ MainBenchMrp.IsoS (fun x => ev φ B + x) (vs φ κ y) (vs φ κ c) := by
  have W (p : ℕ) (hp : p < ln y) : en y p ∈ Pw (𝔐 := standard) D L := hy.tup.dom p hp
  have V (p : ℕ) (hp : p < ln y) : en c p ∈ Pw (𝔐 := standard) D L := hc.tup.dom p (show p < ln c from e.symm ▸ hp)
  obtain ⟨eY, y1⟩ := enum l R rfl hy.tup
  obtain ⟨eC, c1⟩ := enum l R e hc.tup
  have py (i : Fin (ln y)) : (eY i).1 = pt l R (W i i.2) := Subtype.ext (y1 i)
  have pc (i : Fin (ln y)) : (eC i).1 = pt l R (V i i.2) := Subtype.ext (c1 i)
  have le {i j : Fin (ln y)} (h : i ≤ j) : ev φ (en y i) ≤ ev φ (en y j) := by have := eY.monotone h; rw [← y1, ← y1]; exact this
  have le' {i j : Fin (ln y)} (h : i ≤ j) : ev φ (en c i) ≤ ev φ (en c j) := by have := eC.monotone h; rw [← c1, ← c1]; exact this
  have E (i i' j j' : Fin (ln y)) (h : i ≤ i') (k : j ≤ j') : (EasR (𝔐 := standard) D L (en y i) (en y i') (en y j) (en y j') ↔ EasR (𝔐 := standard) D L (en c i) (en c i') (en c j) (en c j')) ↔
      (MainBenchMrp.Easier (eY i).1 (eY i').1 (eY j).1 (eY j').1 ↔ MainBenchMrp.Easier (eC i).1 (eC i').1 (eC j).1 (eC j').1) := by
    rw [py, py, py, py, pc, pc, pc, pc, eas_true l R (W i i.2) (W i' i'.2) (W j j.2) (W j' j'.2) (le h) (le k), eas_true l R (V i i.2) (V i' i'.2) (V j j.2) (V j' j'.2) (le' h) (le' k)]
  have T (i j : Fin (ln y)) : (TigR (𝔐 := standard) D L (en y i) (en y j) ↔ TigR (𝔐 := standard) D L (en c i) (en c j)) ↔ (MainBenchMrp.Tight (eY i).1 (eY j).1 ↔ MainBenchMrp.Tight (eC i).1 (eC j).1) := by
    rw [py, py, pc, pc, tig_true l R (W i i.2) (W j j.2), tig_true l R (V i i.2) (V j j.2)]
  have M (i j : Fin (ln y)) : (AddR (𝔐 := standard) L B (en y i) (en y j) ↔ AddR (𝔐 := standard) L B (en c i) (en c j)) ↔ (ev φ B + (eY i).1.1 = (eY j).1.1 ↔ ev φ B + (eC i).1.1 = (eC j).1.1) := by
    rw [y1, y1, c1, c1, ev_add l R hB (W i i.2) (W j j.2), ev_add l R hB (V i i.2) (V j j.2)]
    exact iff_congr eq_comm eq_comm
  constructor
  · intro h
    have g (i : Fin (ln y)) : (eY.symm.trans eC) (eY i) = eC i := by simp
    refine ⟨eY.symm.trans eC, ⟨fun x x' z z' hx hz => ?_, fun x z hx => ?_⟩, fun x z => ?_⟩
    · obtain ⟨i, rfl⟩ := eY.surjective x; obtain ⟨i', rfl⟩ := eY.surjective x'; obtain ⟨j, rfl⟩ := eY.surjective z; obtain ⟨j', rfl⟩ := eY.surjective z'
      rw [g, g, g, g]
      exact (E i i' j j' (eY.le_iff_le.mp hx) (eY.le_iff_le.mp hz)).mp (h.eas (i : ℕ) i.2 (i' : ℕ) i'.2 (j : ℕ) j.2 (j' : ℕ) j'.2 ((le_std (i : ℕ) (i' : ℕ)).mpr (eY.le_iff_le.mp hx)) ((le_std (j : ℕ) (j' : ℕ)).mpr (eY.le_iff_le.mp hz)))
    · obtain ⟨i, rfl⟩ := eY.surjective x; obtain ⟨j, rfl⟩ := eY.surjective z
      rw [g, g]; exact (T i j).mp (h.tig (i : ℕ) i.2 (j : ℕ) j.2 (eY.lt_iff_lt.mp hx))
    · obtain ⟨i, rfl⟩ := eY.surjective x; obtain ⟨j, rfl⟩ := eY.surjective z
      rw [g, g]; exact (M i j).mp (h.map (i : ℕ) i.2 (j : ℕ) j.2)
  · rintro ⟨f, ⟨h1, h2⟩, h3⟩
    have g (i : Fin (ln y)) : f (eY i) = eC i := by
      have : eY.trans f = eC := Subsingleton.elim _ _
      rw [← this]; rfl
    have map (p : ℕ) (hp : p < ln y) (q : ℕ) (hq : q < ln y) : AddR (𝔐 := standard) L B (en y p) (en y q) ↔ AddR (𝔐 := standard) L B (en c p) (en c q) :=
      (M ⟨p, hp⟩ ⟨q, hq⟩).mpr (by have := h3 (eY ⟨p, hp⟩) (eY ⟨q, hq⟩); rwa [g, g] at this)
    -- the name 0 is at the place 0
    have z {y : ℕ} (hy : ClosedB (𝔐 := standard) D L B y) (p : ℕ) (hp : p < ln y) : ln (en y p) = 0 ↔ p = 0 := by
      have key (p : ℕ) (hp : p < ln y) (h : ln (en y p) = 0) : p = 0 := by
        by_contra c
        obtain ⟨k, k1, -⟩ := lexL.mp (hy.tup.inc p hp 0 (Nat.pos_of_ne_zero c))
        exact absurd (show (show ℕ from k) < ln (en y p) from k1) (by omega)
      refine ⟨key p hp, fun h => ?_⟩
      obtain ⟨q, hq, e⟩ := hy.zero
      obtain rfl := key q hq e
      subst h; exact e
    refine ⟨show Tup (𝔐 := standard) (Pw D L) (LexL L) (ln y) c from e ▸ hc.tup, fun p hp => (z hy p hp).trans (z hc p (show p < ln c from e.symm ▸ hp)).symm, fun p hp p' hp' q hq q' hq' a b => ?_, fun p hp q hq a => ?_, map, fun q hq => ⟨?_, ?_⟩⟩
    · have a : (⟨p, hp⟩ : Fin (ln y)) ≤ ⟨p', hp'⟩ := (le_std _ _).mp a
      have b : (⟨q, hq⟩ : Fin (ln y)) ≤ ⟨q', hq'⟩ := (le_std _ _).mp b
      refine (E ⟨p, hp⟩ ⟨p', hp'⟩ ⟨q, hq⟩ ⟨q', hq'⟩ a b).mpr ?_
      have := h1 _ _ _ _ (eY.monotone a) (eY.monotone b); rwa [g, g, g, g] at this
    · refine (T ⟨p, hp⟩ ⟨q, hq⟩).mpr ?_
      have := h2 _ _ (eY.strictMono (show (⟨p, hp⟩ : Fin (ln y)) < ⟨q, hq⟩ from a)); rwa [g, g] at this
    · rintro ⟨x, hx, a⟩
      obtain ⟨r, hr, rfl⟩ := hy.pre x hx q hq a
      exact ⟨_, V r hr, (map r hr q hq).mp a⟩
    · rintro ⟨x, hx, a⟩
      obtain ⟨r, hr, rfl⟩ := hc.pre x hx q (show q < ln c from e.symm ▸ hq) a
      have hr : r < ln y := e ▸ hr
      exact ⟨_, W r hr, (map r hr q hq).mpr a⟩

/-! ### The map ω·ξ -/

/-- The names without the least exponent are the multiples of ω. -/
theorem lim_true {y : ℕ} (hy : y ∈ Pw (𝔐 := standard) D L) : (∀ i, i < ln y → ∃ u, u ∈ D ∧ Lt L u (en y i)) ↔ ω ∣ ev φ y := by
  have nz {i : ℕ} (hi : i < ln y) : (∃ u, u ∈ D ∧ Lt L u (en y i)) ↔ φ (en y i) ≠ 0 := by
    have hd := ent_dom l R hy hi
    constructor
    · rintro ⟨u, hu, h⟩ q
      have := (R.lt _ _ hu hd).mp h
      rw [q] at this; exact absurd this not_lt_zero
    · intro q
      obtain ⟨u, hu, e⟩ := (R.on 0).mpr ((zero_le).trans_lt ((R.on _).mp ⟨_, hd, rfl⟩))
      exact ⟨u, hu, (R.lt _ _ hu hd).mpr (by rw [e]; exact pos_iff_ne_zero.mpr q)⟩
  constructor
  · intro h
    have key : ∀ M : List ℕ, (∀ a ∈ M, φ a ≠ 0) → ω ∣ sm φ M := by
      intro M
      induction M with
      | nil => exact fun _ => dvd_zero _
      | cons a M ih =>
        intro H
        have : (ω : Ordinal.{0}) ^ (1 : Ordinal.{0}) ∣ ω ^ φ a := opow_dvd_opow _ (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (H a List.mem_cons_self)))
        rw [opow_one] at this
        exact dvd_add this (ih fun b hb => H b (List.mem_cons_of_mem _ hb))
    refine key _ fun a ha => ?_
    obtain ⟨i, -, hi, rfl⟩ := mem_drop (k := 0) (by rwa [List.drop_zero]); exact (nz hi).mp (h i hi)
  · intro h i hi
    by_contra c
    have c := not_not.mp ((not_congr (nz hi)).mp c)
    rw [ev_split φ y i] at h
    set A := sm φ ((ul y).take i)
    have lo : 0 < sm φ ((ul y).drop i) := by rw [ul_drop hi]; exact (pw_pos _).trans_le (show ω ^ φ (en y i) ≤ ω ^ φ (en y i) + _ from le_self_add)
    have up : sm φ ((ul y).drop i) < ω := by
      have : sm φ ((ul y).drop i) < ω ^ (1 : Ordinal.{0}) := sm_lt fun a ha => by
        obtain ⟨j, j1, j2, rfl⟩ := mem_drop ha
        exact ((ent_down l R hy j2 j1).trans c.le).trans_lt zero_lt_one
      rwa [opow_one] at this
    have e := Ordinal.mod_eq_zero_of_dvd h
    rw [← Ordinal.div_add_mod A ω, add_assoc, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (isPrincipal_add_omega0 (Ordinal.mod_lt A omega0_ne_zero) up)] at e
    exact absurd (le_add_self.trans e.le) (not_le.mpr lo)

/-- **On ℕ the only function with the properties `MulF` is ξ ↦ ω·ξ.** -/
theorem mul_true {f : ℕ → ℕ} (F : MulF (𝔐 := standard) D L f) : ∀ x, x ∈ Pw (𝔐 := standard) D L → ev φ (f x) = ω * ev φ x := by
  have rng (y : ℕ) (hy : y ∈ Pw (𝔐 := standard) D L) : (∃ x, x ∈ Pw (𝔐 := standard) D L ∧ f x = y) ↔ ω ∣ ev φ y := (F.rng y hy).trans (lim_true l R hy)
  suffices h : ∀ o : Ordinal.{0}, ∀ x, x ∈ Pw (𝔐 := standard) D L → ev φ x = o → ev φ (f x) = ω * o from fun x hx => h _ x hx rfl
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro x hx rfl
    have hfx : f x ∈ Pw (𝔐 := standard) D L := F.into x hx
    obtain ⟨G, hG⟩ := (rng _ hfx).mp ⟨x, hx, rfl⟩
    rcases lt_trichotomy G (ev φ x) with q | q | q
    · obtain ⟨g, hg, rfl⟩ := ev_onto l R (q.trans (ev_bd l R hx))
      have := F.inj l hg hx (ev_inj l R (F.into g hg) hfx ((ih _ q g hg rfl).trans hG.symm))
      exact absurd q (this ▸ lt_irrefl _)
    · rw [hG, q]
    · have lt : ω * ev φ x < ev φ (f x) := by rw [hG]; exact (mul_lt_mul_iff_right₀ omega0_pos).mpr q
      obtain ⟨w, hw, e⟩ := ev_onto l R (lt.trans (ev_bd l R hfx))
      obtain ⟨v, hv, rfl⟩ := (rng w hw).mpr (e ▸ dvd_mul_right _ _)
      have vx : ev φ v < ev φ x := by
        rcases (pw_lin l).tot _ _ hv hx with z | z | z
        · exact (ev_lt l R hv hx).mp (lexL.mp z)
        · exact absurd lt (by rw [← e, z]; exact lt_irrefl _)
        · exact absurd ((ev_lt l R hfx hw).mp (F.inc _ _ hx hv (lexL.mp z))) (by rw [e]; exact lt.asymm)
      rw [ih _ vx v hv rfl] at e
      exact absurd e ((mul_lt_mul_iff_right₀ omega0_pos).mpr vx).ne
end

/-- **Every well-order of the model ℕ has a rank function.** -/
theorem rk_ex {D L : Set ℕ} (w : WO (𝔐 := standard) D L) : ∃ φ κ, Rk D L φ κ := by
  classical
  have l := w.toLin
  let r : D → D → Prop := fun a b => Lt L (a : ℕ) (b : ℕ)
  haveI : IsStrictTotalOrder D r :=
    { trichotomous := fun a b h1 h2 => by
        rcases l.tot (a : ℕ) (b : ℕ) a.2 b.2 with q | q | q
        exacts [absurd q h1, Subtype.ext q, absurd q h2]
      irrefl := fun a => l.irr (a : ℕ) a.2
      trans := fun a b c h k => l.tr (a : ℕ) (b : ℕ) (c : ℕ) a.2 b.2 c.2 h k }
  have wf : WellFounded r := by
    letI : LinearOrder D := linearOrderOfSTO r
    have C : Cod D (fun a : D => (a : ℕ)) D L := ⟨fun n => ⟨fun h => ⟨⟨n, h⟩, rfl⟩, fun ⟨x, h⟩ => h ▸ x.2⟩, fun _ _ => Iff.rfl⟩
    exact ((wo_true C).mp w).wf
  haveI : IsWellOrder D r := { (inferInstance : IsStrictTotalOrder D r) with wf := wf }
  refine ⟨fun a => if h : a ∈ D then typein r ⟨a, h⟩ else 0, type r, fun a b ha hb => ?_, fun o => ⟨?_, fun ho => ?_⟩⟩
  · rw [dif_pos ha, dif_pos hb, typein_lt_typein]
  · rintro ⟨a, ha, rfl⟩; rw [dif_pos ha]; exact typein_lt_type _ _
  · obtain ⟨a, rfl⟩ := typein_surj r ho
    exact ⟨a, a.2, by rw [dif_pos a.2]⟩
end LogicUnity.CrossRepo.WeakBase.Std
