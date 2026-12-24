import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyPlus

/-!
# As many small levels as κ⁺ of L[V] has elements

U is a normal measure on all subsets of κ, V = `fam U`, `plusL V κ` the ordinal κ⁺ of L[V].
`disagree_plus`: **there are small levels L_{d i}[W i] at κ, for all i < `plusL V κ`, any two of which disagree, and each disagrees with V.** The only hypothesis is U.
`disagree_card`: so there are |κ| many, in particular uncountably many.

The recursion. s i is the set of the subsets of κ in the hull of ⟨s j : j < i⟩ (and constants) in one fixed level L_m[V]; the sequence is defined inside L[V], by the truth relation of L_m[V]. For i < κ⁺ of L[V]:
* the sets in the s j, j < i, are the rows of one list in L[V] (`seq_cover`);
* so some small level W i has all sets of V in the s j as large sets, and disagrees with V on a set y i ∈ s i (`seq_step`, by `disagree_bound` and `hull_level`).
No choice is made inside L[V], and W i need not be in L[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (fam Sp sp_elm dfS_sub)
open Dis Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Mny

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-! ### Small sets of L[V] are in low levels -/

theorem in_one {E : Ordinal.{u}} {y : ZFSet.{u}} (hy : y ∈ Lev (fam U) E) (h : ∀ z ∈ y, z ∈ Lev (fam U) (typeLT Ω)) : y ∈ Lev (fam U) (Order.succ (typeLT Ω).card).ord :=
  small_part (fam_normal U 0).sub (om_kap U).le le_rfl hy h

theorem in_next {x : Cardinal.{u}} (hx : (typeLT Ω).card ≤ x) {E : Ordinal.{u}} {y : ZFSet.{u}} (hy : y ∈ Lev (fam U) E) (h : ∀ z ∈ y, z ∈ Lev (fam U) (Order.succ x).ord) : y ∈ Lev (fam U) (Order.succ (Order.succ x)).ord := by
  have l : typeLT Ω < (Order.succ x).ord := lt_ord.mpr (Order.lt_succ_of_le hx)
  have := small_part (fam_normal U 0).sub ((om_kap U).le.trans l.le) l.le hy h
  rwa [Cardinal.card_ord] at this

theorem lim_succ (U : NormalMeasure Ω) {x : Cardinal.{u}} (hx : (typeLT Ω).card ≤ x) : Order.IsSuccLimit (Order.succ x).ord := by
  have : ℵ₀ ≤ (typeLT Ω).card := by simpa using Ordinal.card_le_card (om_kap U).le
  exact isSuccLimit_ord (this.trans (hx.trans (Order.le_succ _)))

theorem kap_sub {y : ZFSet.{u}} (h : y ⊆ (typeLT Ω).toZFSet) : ∀ z ∈ y, z ∈ Lev (fam U) (typeLT Ω) := fun z hz => by
  obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (h hz); exact (ord_mem _ _).mpr ho

/-- Relations on κ. -/
def Rel2 (R : ZFSet.{u}) : Prop := ∀ w ∈ R, ∃ a ∈ (typeLT Ω).toZFSet, ∃ z ∈ (typeLT Ω).toZFSet, w = ZFSet.pair a z

theorem rel_one {R : ZFSet.{u}} {E : Ordinal.{u}} (hR : R ∈ Lev (fam U) E) (h : Rel2 (Ω := Ω) R) : R ∈ Lev (fam U) (Order.succ (typeLT Ω).card).ord :=
  in_one U hR fun w hw => by
    obtain ⟨a, ha, z, hz, rfl⟩ := h w hw
    exact pair_lim (kap_lim U) (kap_sub U (fun _ h => h) a ha) (kap_sub U (fun _ h => h) z hz)

theorem row_iff {M : Set ZFSet.{u}} (t : Trans' M) (hκ : (typeLT Ω).toZFSet ∈ M) {R y : ZFSet.{u}} (hy : y ∈ M) {a : Ordinal.{u}} : Row M (typeLT Ω).toZFSet R a.toZFSet y ↔ y = row R (typeLT Ω) a := by
  constructor
  · intro h
    ext z
    rw [mem_row]
    exact ⟨fun hz => (h ⟨z, t _ hy _ hz⟩).mp hz, fun hz => (h ⟨z, t _ hκ _ hz.1⟩).mpr hz⟩
  · rintro rfl z; exact mem_row

theorem row_lev {b : Ordinal.{u}} (L : Order.IsSuccLimit b) (κb : typeLT Ω < b) {R : ZFSet.{u}} (hR : R ∈ Lev (fam U) b) {a : Ordinal.{u}} (ha : a < typeLT Ω) : row R (typeLT Ω) a ∈ Lev (fam U) b := by
  have : row R (typeLT Ω) a = ZFSet.sep (fun z => (ZV (fam U)).Vl R a.toZFSet z) (typeLT Ω).toZFSet := by
    ext z; rw [mem_row, ZFSet.mem_sep, vlZ]
  rw [this]
  exact lev_sep L (Q := fun S x => S.Vl (x 0) (x 1) (x 2)) (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩) ![R, a.toZFSet] (Fin.forall_fin_two.mpr ⟨hR, (ord_mem _ _).mpr (ha.trans κb)⟩) ((ord_mem _ _).mpr κb)

variable {U} (c : Cst U)

local notation "κκ" => (typeLT Ω)

theorem Cst.Lm : Order.IsSuccLimit c.μ.ord := (c.long.ample.closed (pos_of_gt c.lt)).limit
theorem Cst.Lν : Order.IsSuccLimit c.ν.ord := isSuccLimit_ord c.ν0.le
theorem Cst.up {x : ZFSet.{u}} (h : x ∈ Lev (fam U) c.μ.ord) : x ∈ Lev (fam U) c.ν.ord := lev_mono ((Order.lt_succ _).trans c.μν).le h
theorem Cst.κν : κκ < c.ν.ord := c.lt.trans ((Order.lt_succ _).trans c.μν)
theorem Cst.two : (Order.succ (Order.succ (κκ).card)).ord ≤ c.μ.ord := (Cardinal.ord_le_ord.mpr (Order.le_succ _)).trans c.three
theorem Cst.one : (Order.succ (κκ).card).ord ≤ c.μ.ord := (Cardinal.ord_le_ord.mpr (Order.le_succ _)).trans c.two
theorem Cst.mκ : (κκ).toZFSet ∈ Lev (fam U) c.μ.ord := (ord_mem _ _).mpr c.lt

/-- The constants P0 and F0 in one set. -/
noncomputable def Cst.q : ZFSet.{u} := ZFSet.pair c.P0 c.F0
theorem Cst.mq : c.q ∈ Lev (fam U) c.μ.ord := pair_lim c.Lm c.hP0 c.hF0

variable (U)

/-- **The next value**: the subsets of κ in the hull of f. -/
noncomputable def nx (f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => ∃ d ∈ c.A, ∃ o ∈ c.A, Sol c.T (lz (fam U) c.μ.ord) (ZFSet.pair ∅ (κκ).toZFSet) (ZFSet.pair f c.q) d o y) (ZFSet.powerset (κκ).toZFSet)

theorem mem_nx {f : ZFSet.{u}} (hf : f ∈ Lev (fam U) c.μ.ord) {y : ZFSet.{u}} : y ∈ nx U c f ↔ y ⊆ (κκ).toZFSet ∧ y ∈ hull U c.μ.ord (ZFSet.pair f c.q) := by
  rw [nx, ZFSet.mem_sep, ZFSet.mem_powerset, hull_sol U c.long c.lt c.full (pair_lim c.Lm hf c.mq)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨d, hd, o, ho, h⟩; exact ⟨d, o, (c.eA d).mp hd, (c.eA o).mp ho, h⟩
  · rintro ⟨d, o, hd, ho, h⟩; exact ⟨d, (c.eA d).mpr hd, o, (c.eA o).mpr ho, h⟩

theorem nx_sub {f y : ZFSet.{u}} (h : y ∈ nx U c f) : y ⊆ (κκ).toZFSet ∧ y ∈ Lev (fam U) c.μ.ord := by
  obtain ⟨h1, d, -, o, -, h2⟩ := ZFSet.mem_sep.mp h
  exact ⟨ZFSet.mem_powerset.mp h1, (mem_lz _ _).mp h2.1⟩

theorem dl_nx' : Dl (fam U) (Lev (fam U) c.ν.ord) 2 fun v => (v 1).1 ∈ nx U c (v 0).1 := by
  have L := c.Lν
  let S := Lev (fam U) c.ν.ord
  have t := lev_transitive (V := fam U) c.ν.ord
  have mκ := c.up c.mκ
  have m0 : (∅ : ZFSet.{u}) ∈ S := by simpa using (ord_mem (V := fam U) c.ν.ord 0).mpr L.bot_lt
  have mk := pair_lim L m0 mκ
  have mM : lz (fam U) c.μ.ord ∈ S := lev_mono c.μν.le (lz_mem _ _)
  have dS := dl_sol L c.hT mM mk
  have mA := c.hA
  refine ((Df.all (Q := fun (v : Fin 2 → S) (z : S) => z.1 ∈ (v 1).1 → z.1 ∈ (κκ).toZFSet) ((Dl.mem 2 1).imp (Dl.memc mκ 2))).and
    (Df.ex (Q := fun (v : Fin 2 → S) (d : S) => ∃ o p : S, d.1 ∈ c.A ∧ o.1 ∈ c.A ∧ p.1 = ZFSet.pair (v 0).1 c.q ∧ Sol c.T (lz (fam U) c.μ.ord) (ZFSet.pair ∅ (κκ).toZFSet) p.1 d.1 o.1 (v 1).1)
      (Df.ex (Q := fun (v : Fin 3 → S) (o : S) => ∃ p : S, (v 2).1 ∈ c.A ∧ o.1 ∈ c.A ∧ p.1 = ZFSet.pair (v 0).1 c.q ∧ Sol c.T (lz (fam U) c.μ.ord) (ZFSet.pair ∅ (κκ).toZFSet) p.1 (v 2).1 o.1 (v 1).1)
        (Df.ex (Q := fun (v : Fin 4 → S) (p : S) => (v 2).1 ∈ c.A ∧ (v 3).1 ∈ c.A ∧ p.1 = ZFSet.pair (v 0).1 c.q ∧ Sol c.T (lz (fam U) c.μ.ord) (ZFSet.pair ∅ (κκ).toZFSet) p.1 (v 2).1 (v 3).1 (v 1).1)
          ((Dl.memc mA 2).and ((Dl.memc mA 3).and ((((Dl.pair t (4 : Fin 6) 0 5).fix (⟨_, c.up c.mq⟩ : S)).congr fun v => Iff.rfl).and (dS.rename (![4, 2, 3, 1] : Fin 4 → Fin 5))))))))).congr fun v => ?_
  rw [nx, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine and_congr ⟨fun h z hz => h hz, fun h z hz => h ⟨z, t _ (v 1).2 _ hz⟩ hz⟩ ?_
  constructor
  · rintro ⟨d, hd, o, ho, h⟩
    exact ⟨⟨d, t _ mA _ hd⟩, ⟨o, t _ mA _ ho⟩, ⟨_, pair_lim L (v 0).2 (c.up c.mq)⟩, hd, ho, rfl, h⟩
  · rintro ⟨d, o, p, hd, ho, e, h⟩
    exact ⟨d.1, hd, o.1, ho, e ▸ h⟩

theorem dl_nx : Dl (fam U) (Lev (fam U) c.ν.ord) 2 fun v => (v 1).1 = nx U c (v 0).1 := by
  let S := Lev (fam U) c.ν.ord
  have t := lev_transitive (V := fam U) c.ν.ord
  refine (Df.all (Q := fun (v : Fin 2 → S) (y : S) => y.1 ∈ (v 1).1 ↔ y.1 ∈ nx U c (v 0).1) ((Dl.mem 2 1).iff ((dl_nx' U c).rename ![0, 2]))).congr fun v => ?_
  constructor
  · intro h y; rw [h]
  · intro h; ext y
    exact ⟨fun hy => (h ⟨y, t _ (v 1).2 _ hy⟩).mp hy, fun hy => (h ⟨y, c.up (nx_sub U c hy).2⟩).mpr hy⟩

/-- The values are low. -/
theorem nx_lev {f : ZFSet.{u}} (hf : f ∈ Lev (fam U) c.ν.ord) : nx U c f ∈ Lev (fam U) (Order.succ (Order.succ (κκ).card)).ord := by
  obtain ⟨y, hy, ey⟩ := Dl.cut (V := fam U) (a := c.ν.ord) (Q := fun y => y ∈ nx U c f) (((((dl_nx' U c).rename (![1, 0] : Fin 2 → Fin 2)).fix (⟨f, hf⟩ : Lev (fam U) c.ν.ord))).congr fun v => Iff.rfl)
  have e : y = nx U c f := ZFSet.ext fun z => (ey z).trans (and_iff_right_of_imp fun h => c.up (nx_sub U c h).2)
  refine e ▸ in_next U le_rfl hy fun z hz => ?_
  have h := nx_sub U c ((ey z).mp hz).2
  exact in_one U h.2 (kap_sub U h.1)

/-! ### The sequence -/

/-- **The sequence.** -/
noncomputable def ss : Ordinal.{u} → ZFSet.{u} := sq (nx U c)

theorem fs_lev {i : Ordinal.{u}} (hi : i < c.ν.ord) : fn (ss U c) i ∈ Lev (fam U) c.ν.ord :=
  fn_mem (fam_normal U 0).sub c.ν0 c.κν (c.two.trans_lt ((Order.lt_succ _).trans c.μν)) (fun _ hf => nx_lev U c hf) (dl_nx U c) i hi

theorem lt_nu {i : Ordinal.{u}} (hi : i < plusL (fam U) κκ) : i < c.ν.ord := (hi.trans_le (plus_le.trans c.one)).trans ((Order.lt_succ _).trans c.μν)

theorem ss_lev {i : Ordinal.{u}} (hi : i < plusL (fam U) κκ) : ss U c i ∈ Lev (fam U) (Order.succ (Order.succ (κκ).card)).ord := by
  rw [ss, sq_eq]; exact nx_lev U c (fs_lev U c (lt_nu U c hi))

/-- The initial parts are in L_m[V]. -/
theorem fs_low {i : Ordinal.{u}} (hi : i < plusL (fam U) κκ) : fn (ss U c) i ∈ Lev (fam U) c.μ.ord := by
  refine lev_mono c.three (in_next U (Order.le_succ _) (fs_lev U c (lt_nu U c hi)) fun w hw => ?_)
  obtain ⟨j, hj, rfl⟩ := mem_fn.mp hw
  refine pair_lim (lim_succ U (Order.le_succ _)) ((ord_mem _ _).mpr ?_) (ss_lev U c (hj.trans hi))
  exact (hj.trans (hi.trans_le plus_le)).trans (Cardinal.ord_lt_ord.mpr (Order.lt_succ _))

theorem mem_ss {i : Ordinal.{u}} (hi : i < plusL (fam U) κκ) {y : ZFSet.{u}} : y ∈ ss U c i ↔ y ⊆ (κκ).toZFSet ∧ y ∈ hull U c.μ.ord (ZFSet.pair (fn (ss U c) i) c.q) := by
  rw [ss, sq_eq]; exact mem_nx U c (fs_low U c hi)

/-- The entries of a pair in the hull. -/
theorem hull_pair {p a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ hull U c.μ.ord p) : a ∈ hull U c.μ.ord p ∧ b ∈ hull U c.μ.ord p := by
  have mab : ZFSet.pair a b ∈ Lev (fam U) c.μ.ord := (hull_elm U c.long c.lt p).1 h
  have t := lev_transitive (V := fam U) c.μ.ord
  have ma := left_of t mab
  have mb := right_mem t mab
  constructor
  · obtain ⟨x, hx, y, e⟩ := hull_wit U c.long c.lt (Q := fun V δ v => ∃ y : Lev V δ, (v 0).1 = ZFSet.pair (v 1).1 y.1) (UF.ex (Q := fun V δ (v : Fin 2 → Lev V δ) (y : Lev V δ) => (v 0).1 = ZFSet.pair (v 1).1 y.1) (UF.pair 0 1 2))
      ![⟨_, mab⟩] (fun i => by rw [Subsingleton.elim i 0]; exact h) ⟨⟨a, ma⟩, ⟨b, mb⟩, rfl⟩
    have e : ZFSet.pair a b = ZFSet.pair x.1 y.1 := e
    rw [(pair_iff.mp e).1]; exact hx
  · obtain ⟨x, hx, y, e⟩ := hull_wit U c.long c.lt (Q := fun V δ v => ∃ y : Lev V δ, (v 0).1 = ZFSet.pair y.1 (v 1).1) (UF.ex (Q := fun V δ (v : Fin 2 → Lev V δ) (y : Lev V δ) => (v 0).1 = ZFSet.pair y.1 (v 1).1) (UF.pair 0 2 1))
      ![⟨_, mab⟩] (fun i => by rw [Subsingleton.elim i 0]; exact h) ⟨⟨b, mb⟩, ⟨a, ma⟩, rfl⟩
    have e : ZFSet.pair a b = ZFSet.pair y.1 x.1 := e
    rw [(pair_iff.mp e).2]; exact hx

/-- The value of a function in the hull at a point of the hull. -/
theorem hull_val {p f a b : ZFSet.{u}} (hf : f ∈ hull U c.μ.ord p) (ha : a ∈ hull U c.μ.ord p) (h : ZFSet.pair a b ∈ f) (un : ∀ b', ZFSet.pair a b' ∈ f → b' = b) : b ∈ hull U c.μ.ord p := by
  have s := (hull_elm U c.long c.lt p).1
  have t := lev_transitive (V := fam U) c.μ.ord
  obtain ⟨x, hx, e⟩ := hull_wit U c.long c.lt (Q := fun V δ v => ZFSet.pair (v 1).1 (v 2).1 ∈ (v 0).1) (UF.at 0 1 2) ![⟨f, s hf⟩, ⟨a, s ha⟩] (Fin.forall_fin_two.mpr ⟨hf, ha⟩) ⟨⟨b, right_mem t (t _ (s hf) _ h)⟩, h⟩
  have e : ZFSet.pair a x.1 ∈ f := e
  rw [← un _ e]; exact hx

/-- **The values before i are the rows of one relation in L[V].** -/
theorem seq_cover {i : Ordinal.{u}} (hi : i < plusL (fam U) κκ) : ∃ E, ∃ R ∈ Lev (fam U) E, Rel2 (Ω := Ω) R ∧ ∀ j < i, ∀ y ∈ ss U c j, ∃ a < κκ, row R κκ a = y := by
  have t := lev_transitive (V := fam U) c.μ.ord
  obtain ⟨E, h, hh, p1, p2, p3⟩ := exists_ptl hi
  have mh : h ∈ Lev (fam U) c.μ.ord := by
    refine lev_mono c.two (in_next U le_rfl hh fun w hw => ?_)
    obtain ⟨a, ha, j, hj, rfl⟩ := p1 w hw
    exact pair_lim (lim_succ U le_rfl) ((ord_mem _ _).mpr (ha.trans (lt_card le_rfl))) ((ord_mem _ _).mpr ((hj.trans hi).trans_le plus_le))
  have mf := fs_low U c hi
  have mp := pair_lim c.Lm mf mh
  set p := ZFSet.pair (fn (ss U c) i) h with ep
  obtain ⟨hf, hh'⟩ := hull_pair U c (hull_par U mp)
  have s := (hull_elm U c.long c.lt p).1
  obtain ⟨E', R, hR, r1, r2⟩ := hull_list U c.long c.lt mp
  refine ⟨E', R, hR, r1, fun j hj y hy => ?_⟩
  obtain ⟨yκ, -⟩ := (mem_ss U c (hj.trans hi)).mp hy
  refine r2 y ?_ yκ
  -- j, then the value at j, then a list for it, then y
  obtain ⟨a, ha, k⟩ := p3 j hj
  have hj' : j.toZFSet ∈ hull U c.μ.ord p := hull_val U c hh' (hull_ord U c.lt ha.le) k fun b hb => p2 _ _ _ hb k
  have hN : ss U c j ∈ hull U c.μ.ord p := hull_val U c hf hj' (mem_fn.mpr ⟨j, hj, rfl⟩) fun b hb => by
    obtain ⟨j', -, e⟩ := mem_fn.mp hb
    obtain ⟨e1, e2⟩ := pair_iff.mp e
    rw [e2, Ordinal.toZFSet_injective e1]
  obtain ⟨E1, R1, hR1, q1, q2⟩ := hull_list U c.long c.lt (pair_lim c.Lm (fs_low U c (hj.trans hi)) c.mq)
  have mR1 := lev_mono c.one (rel_one U hR1 q1)
  have UQ : UF.{u} 3 fun V δ v => ∀ y : Lev V δ, y.1 ∈ (v 1).1 → ∃ a : Lev V δ, a.1 ∈ (v 0).1 ∧ Row (Lev V δ) (v 0).1 (v 2).1 a.1 y.1 :=
    UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (y : Lev V δ) => y.1 ∈ (v 1).1 → ∃ a : Lev V δ, a.1 ∈ (v 0).1 ∧ Row (Lev V δ) (v 0).1 (v 2).1 a.1 y.1) ((UF.mem 3 1).imp
      (UF.ex (Q := fun V δ (v : Fin 4 → Lev V δ) (a : Lev V δ) => a.1 ∈ (v 0).1 ∧ Row (Lev V δ) (v 0).1 (v 2).1 a.1 (v 3).1) ((UF.mem 4 0).and (uf_row 0 2 4 3))))
  obtain ⟨R2, hR2, k2⟩ := hull_wit U c.long c.lt UQ ![⟨_, c.mκ⟩, ⟨_, s hN⟩] (Fin.forall_fin_two.mpr ⟨hull_kap U c.lt p, hN⟩) ⟨⟨R1, mR1⟩, fun y hy => by
    obtain ⟨yκ, hy⟩ := (mem_ss U c (hj.trans hi)).mp hy
    obtain ⟨a, ha, e⟩ := q2 _ hy yκ
    exact ⟨⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans c.lt)⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, (row_iff t c.mκ y.2).mpr e.symm⟩⟩
  obtain ⟨⟨a', ma'⟩, ha', e⟩ := k2 ⟨y, t _ (s hN) _ hy⟩ hy
  obtain ⟨a0, h0, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha'
  have e := (row_iff t c.mκ (t _ (s hN) _ hy)).mp e
  obtain ⟨y', hy', e'⟩ := hull_wit U c.long c.lt (Q := fun V δ v => Row (Lev V δ) (v 0).1 (v 1).1 (v 2).1 (v 3).1) (uf_row 0 1 2 3) ![⟨_, c.mκ⟩, R2, ⟨_, ma'⟩]
    (Fin.forall_fin_succ.mpr ⟨hull_kap U c.lt p, Fin.forall_fin_two.mpr ⟨hR2, hull_ord U c.lt h0.le⟩⟩) ⟨⟨y, t _ (s hN) _ hy⟩, (row_iff t c.mκ (t _ (s hN) _ hy)).mpr e⟩
  have e' := (row_iff t c.mκ y'.2).mp e'
  rw [e]; exact e' ▸ hy'

/-- **A list from L[V] of all sets of V in the values before i.** -/
theorem seq_list {i : Ordinal.{u}} (hi : i < plusL (fam U) κκ) : ∃ S ∈ Lev (fam U) c.μ.ord, Lis (fam U) (Lev (fam U) c.μ.ord) (κκ).toZFSet (fn (ss U c) i) S := by
  classical
  have t := lev_transitive (V := fam U) c.μ.ord
  obtain ⟨E, R, hR, r1, r2⟩ := seq_cover U c hi
  have mR := lev_mono c.one (rel_one U hR r1)
  have top : (κκ).toZFSet ∈ fam U := ⟨fun _ h => h, Filter.mem_of_superset Filter.univ_mem fun x _ => Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ x)⟩
  let M := Lev (fam U) c.μ.ord
  have dR (n : ℕ) (a r : Fin n) : Dl (fam U) M n fun v => Row M (κκ).toZFSet R (v a).1 (v r).1 :=
    Df.all (Q := fun (v : Fin n → M) (z : M) => z.1 ∈ (v r).1 ↔ z.1 ∈ (κκ).toZFSet ∧ ZFSet.pair (v a).1 z.1 ∈ R) ((Dl.mem (Fin.last n) r.castSucc).iff ((Dl.memc c.mκ (Fin.last n)).and (Dl.atc t mR a.castSucc (Fin.last n))))
  obtain ⟨S, hS, eS⟩ := Dl.cut (V := fam U) (a := c.μ.ord) (Q := fun w => ∃ a z : M, a.1 ∈ (κκ).toZFSet ∧ z.1 ∈ (κκ).toZFSet ∧ w = ZFSet.pair a.1 z.1 ∧ (ZFSet.pair a.1 z.1 ∈ R ∨ ¬ ∃ r : M, r.1 ∈ fam U ∧ Row M (κκ).toZFSet R a.1 r.1))
    (Df.ex (Q := fun (v : Fin 1 → M) (a : M) => ∃ z : M, a.1 ∈ (κκ).toZFSet ∧ z.1 ∈ (κκ).toZFSet ∧ (v 0).1 = ZFSet.pair a.1 z.1 ∧ (ZFSet.pair a.1 z.1 ∈ R ∨ ¬ ∃ r : M, r.1 ∈ fam U ∧ Row M (κκ).toZFSet R a.1 r.1))
      (Df.ex (Q := fun (v : Fin 2 → M) (z : M) => (v 1).1 ∈ (κκ).toZFSet ∧ z.1 ∈ (κκ).toZFSet ∧ (v 0).1 = ZFSet.pair (v 1).1 z.1 ∧ (ZFSet.pair (v 1).1 z.1 ∈ R ∨ ¬ ∃ r : M, r.1 ∈ fam U ∧ Row M (κκ).toZFSet R (v 1).1 r.1))
        ((Dl.memc c.mκ 1).and ((Dl.memc c.mκ 2).and ((Dl.pair t 0 1 2).and ((Dl.atc t mR 1 2).or (Df.not (Df.ex (Q := fun (v : Fin 3 → M) (r : M) => r.1 ∈ fam U ∧ Row M (κκ).toZFSet R (v 1).1 r.1) ((Dl.big 3).and (dR 4 1 3))))))))))
  have S2 : Rel2 (Ω := Ω) S := fun w hw => by obtain ⟨-, a, z, h1, h2, h3, -⟩ := (eS w).mp hw; exact ⟨_, h1, _, h2, h3⟩
  have mS := lev_mono c.one (rel_one U hS S2)
  -- the rows of S
  have rS {a : Ordinal.{u}} (ha : a < κκ) : row S κκ a = if row R κκ a ∈ fam U then row R κκ a else (κκ).toZFSet := by
    have am : a.toZFSet ∈ (κκ).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
    have ex : (∃ r : M, r.1 ∈ fam U ∧ Row M (κκ).toZFSet R a.toZFSet r.1) ↔ row R κκ a ∈ fam U :=
      ⟨fun ⟨r, h1, h2⟩ => (row_iff t c.mκ r.2).mp h2 ▸ h1, fun h => ⟨⟨_, row_lev U c.Lm c.lt mR ha⟩, h, (row_iff t c.mκ (row_lev U c.Lm c.lt mR ha)).mpr rfl⟩⟩
    have key (z : ZFSet.{u}) (hz : z ∈ (κκ).toZFSet) : ZFSet.pair a.toZFSet z ∈ S ↔ ZFSet.pair a.toZFSet z ∈ R ∨ row R κκ a ∉ fam U := by
      rw [eS]
      constructor
      · rintro ⟨-, a', z', -, -, e, h⟩
        obtain ⟨e1, e2⟩ := pair_iff.mp e
        rw [← e1, ← e2, ex] at h; exact h
      · intro h
        have ma := t _ c.mκ _ am
        have mz := t _ c.mκ _ hz
        exact ⟨pair_lim c.Lm ma mz, ⟨_, ma⟩, ⟨_, mz⟩, am, hz, rfl, by rw [ex]; exact h⟩
    ext z
    rw [mem_row]
    split_ifs with h
    · rw [mem_row]; exact and_congr_right fun hz => (key z hz).trans (or_iff_left fun k => k h)
    · exact ⟨fun h => h.1, fun hz => ⟨hz, (key z hz).mpr (.inr h)⟩⟩
  refine ⟨S, mS, fun s hs => ?_, fun a ha => ?_, fun y yV hy => ?_⟩
  · obtain ⟨a, ha, z, hz, e⟩ := S2 _ hs
    exact ⟨⟨a, t _ c.mκ _ ha⟩, ⟨z, t _ c.mκ _ hz⟩, ha, hz, e⟩
  · obtain ⟨a, ma⟩ := a
    obtain ⟨a, h0, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    refine ⟨⟨_, row_lev U c.Lm c.lt mS h0⟩, ?_, (row_iff t c.mκ (row_lev U c.Lm c.lt mS h0)).mpr rfl⟩
    change row S κκ a ∈ fam U
    rw [rS h0]; split_ifs with h
    · exact h
    · exact top
  · obtain ⟨l, N, h1, h2⟩ := hy
    obtain ⟨j, hj, e⟩ := mem_fn.mp h1
    rw [(pair_iff.mp e).2] at h2
    obtain ⟨a, ha, e⟩ := r2 j hj _ h2
    refine ⟨⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans c.lt)⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr ha, (row_iff t c.mκ y.2).mpr ?_⟩
    rw [rS ha, e, if_pos yV]

/-- The traces with S. -/
theorem ptr_iff {S K P : ZFSet.{u}} (S2 : Rel2 (Ω := Ω) S) (hS : S ∈ Lev (fam U) c.μ.ord) (hP : P ∈ Lev (fam U) c.μ.ord) (eK : ∀ z, z ∈ K ↔ Kp U S z) :
    Ptr (Lev (fam U) c.μ.ord) S c.P0 c.F0 P ↔ ∀ w, w ∈ P ↔ ∃ z ∈ K, w = ZFSet.pair z.rank.toZFSet z := by
  have t := lev_transitive (V := fam U) c.μ.ord
  have Lκ := kap_lim U
  have m0 : (∅ : ZFSet.{u}) ∈ Lev (fam U) c.μ.ord := by simpa using (ord_mem (V := fam U) c.μ.ord 0).mpr c.Lm.bot_lt
  have rS {s} (hs : s ∈ S) : s.rank < κκ := by
    obtain ⟨a, ha, z, hz, rfl⟩ := S2 s hs; exact pair_rank Lκ (rank_mem_ord ha) (rank_mem_ord hz)
  have r0 {s} (hs : s ∈ S) : (ZFSet.pair (∅ : ZFSet.{u}) s).rank < κκ := pair_rank Lκ (by rw [ZFSet.rank_empty]; exact Lκ.bot_lt) (rS hs)
  have key (w : ZFSet.{u}) : (w ∈ c.P0 ∨ ∃ e s z o : Lev (fam U) c.μ.ord, e.1 = ∅ ∧ s.1 ∈ S ∧ z.1 = ZFSet.pair e.1 s.1 ∧ ZFSet.pair z.1 o.1 ∈ c.F0 ∧ w = ZFSet.pair o.1 z.1) ↔ ∃ z ∈ K, w = ZFSet.pair z.rank.toZFSet z := by
    constructor
    · rintro (h | ⟨e, s, z, o, h1, h2, h3, h4, h5⟩)
      · obtain ⟨z, hz, e⟩ := (c.eP0 w).mp h
        exact ⟨z, (eK z).mpr (.inl ((c.eK0 z).mp hz)), e⟩
      · obtain ⟨z', -, e'⟩ := (c.eF0 _).mp h4
        obtain ⟨e1, e2⟩ := pair_iff.mp e'
        rw [h1] at h3
        exact ⟨z.1, (eK _).mpr (.inr ⟨s.1, h2, rS h2, h3⟩), by rw [h5, e2, ← e1]⟩
    · rintro ⟨z, hz, rfl⟩
      rcases (eK z).mp hz with h | ⟨s, hs, -, rfl⟩
      · exact .inl ((c.eP0 _).mpr ⟨z, (c.eK0 z).mpr h, rfl⟩)
      · have ms := t _ hS _ hs
        have mz := pair_lim c.Lm m0 ms
        exact .inr ⟨⟨_, m0⟩, ⟨s, ms⟩, ⟨_, mz⟩, ⟨_, (ord_mem _ _).mpr ((r0 hs).trans c.lt)⟩, rfl, hs, rfl, (c.eF0 _).mpr ⟨_, c.low _ _ mz (r0 hs), rfl⟩, rfl⟩
  constructor
  · intro h w
    constructor
    · intro hw; exact (key w).mp ((h ⟨w, t _ hP _ hw⟩).mp hw)
    · rintro ⟨z, hz, rfl⟩
      have r : z.rank < κκ := by
        rcases (eK z).mp hz with h | ⟨s, hs, -, rfl⟩
        · exact kp_rank Lκ h
        · exact r0 hs
      have mz : z ∈ Lev (fam U) c.μ.ord := by
        rcases (eK z).mp hz with h | ⟨s, hs, -, rfl⟩
        · have := (c.eP0 _).mpr ⟨z, (c.eK0 z).mpr h, rfl⟩
          exact right_mem t (t _ c.hP0 _ this)
        · exact pair_lim c.Lm m0 (t _ hS _ hs)
      have m := pair_lim c.Lm ((ord_mem (V := fam U) _ _).mpr (r.trans c.lt)) mz
      exact (h ⟨_, m⟩).mpr ((key _).mpr ⟨z, hz, rfl⟩)
  · exact fun h w => (h w.1).trans (key w.1).symm

/-- **One step.** For i below κ⁺ of L[V], some small level has all sets of V in the earlier values as large sets, and disagrees with V on a set in the value at i. -/
theorem seq_step {i : Ordinal.{u}} (hi : i < plusL (fam U) κκ) : ∃ W d y, Bad U W d y ∧ y ∈ ss U c i ∧ ∀ j < i, ∀ t ∈ ss U c j, t ∈ fam U → t ∈ Lev W d ∧ t ∈ W := by
  have t := lev_transitive (V := fam U) c.μ.ord
  have Lκ := kap_lim U
  have hV := (fam_normal U 0).sub
  have mf := fs_low U c hi
  have mp := pair_lim c.Lm mf c.mq
  set p := ZFSet.pair (fn (ss U c) i) c.q with ep
  obtain ⟨hf, hq⟩ := hull_pair U c (hull_par U mp)
  obtain ⟨hP0, hF0⟩ := hull_pair U c hq
  have s := (hull_elm U c.long c.lt p).1
  -- the list S in the hull
  obtain ⟨S', mS', lS'⟩ := seq_list U c hi
  obtain ⟨⟨S, mS⟩, hS, lS⟩ := hull_wit U c.long c.lt (Q := fun V δ v => Lis V (Lev V δ) (v 0).1 (v 1).1 (v 2).1) uf_lis ![⟨_, c.mκ⟩, ⟨_, mf⟩] (Fin.forall_fin_two.mpr ⟨hull_kap U c.lt p, hf⟩) ⟨⟨S', mS'⟩, lS'⟩
  obtain ⟨l1, l2, l3⟩ : Lis (fam U) (Lev (fam U) c.μ.ord) (κκ).toZFSet (fn (ss U c) i) S := lS
  have hS : S ∈ hull U c.μ.ord p := hS
  have S2 : Rel2 (Ω := Ω) S := fun w hw => by
    obtain ⟨a, z, h1, h2, h3⟩ := l1 ⟨w, t _ mS _ hw⟩ hw; exact ⟨_, h1, _, h2, h3⟩
  have Sκ : ∀ s ∈ S, s.rank < κκ := fun s hs => by
    obtain ⟨a, ha, z, hz, rfl⟩ := S2 s hs; exact pair_rank Lκ (rank_mem_ord ha) (rank_mem_ord hz)
  have rows : ∀ a < κκ, row S κκ a ∈ fam U := fun a ha => by
    obtain ⟨r, h1, h2⟩ := l2 ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans c.lt)⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    exact (row_iff t c.mκ r.2).mp h2 ▸ h1
  -- the traces with S in the hull
  obtain ⟨E1, K, hK, eK⟩ := exists_Kp U mS Sκ
  obtain ⟨E2, P', hP', eP'⟩ := exists_ranked hV hK
  have kr {z} (hz : z ∈ K) : z.rank < κκ := by
    rcases (eK z).mp hz with h | ⟨s, -, h, rfl⟩
    · exact kp_rank Lκ h
    · exact pair_rank Lκ (by rw [ZFSet.rank_empty]; exact Lκ.bot_lt) h
  have pr {P : ZFSet.{u}} (e : ∀ w, w ∈ P ↔ ∃ z ∈ K, w = ZFSet.pair z.rank.toZFSet z) : ∀ w ∈ P, w.rank < κκ := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := (e w).mp hw
    exact pair_rank Lκ (by rw [Ordinal.rank_toZFSet]; exact kr hz) (kr hz)
  have mP' : P' ∈ Lev (fam U) c.μ.ord := by
    have h1 := small_part hV (β := max c.β κκ) ((om_kap U).le.trans (le_max_right _ _)) (le_max_right _ _) hP' fun w hw => lev_mono (le_max_left _ _) (c.low _ _ (lev_transitive (V := fam U) _ _ hP' _ hw) (pr eP' w hw))
    exact lev_mono (Cardinal.ord_le_ord.mpr (c.lim _ (lt_ord.mp (max_lt c.hβ c.lt))).le) h1
  obtain ⟨⟨P, mP⟩, hP, kP⟩ := hull_wit U c.long c.lt (Q := fun V δ v => Ptr (Lev V δ) (v 0).1 (v 1).1 (v 2).1 (v 3).1) uf_ptr ![⟨_, mS⟩, ⟨_, c.hP0⟩, ⟨_, c.hF0⟩] (Fin.forall_fin_succ.mpr ⟨hS, Fin.forall_fin_two.mpr ⟨hP0, hF0⟩⟩)
    ⟨⟨P', mP'⟩, (ptr_iff U c S2 mS mP' eK).mpr eP'⟩
  have eP := (ptr_iff U c S2 mS mP eK).mp kP
  -- the least long level with P
  obtain ⟨d, ⟨ld, mPd⟩, mn⟩ := (wellFounded_lt (α := Ordinal.{u})).has_min {d | LongC κκ d ∧ P ∈ Lev (fam U) d} ⟨_, c.long, mP⟩
  have lst : Lst (fam U) κκ d P := ⟨ld, fun e he l m => mn e ⟨l, m⟩ he⟩
  obtain ⟨W, d', y, b, R, hy⟩ := disagree_bound U Sκ eK eP rows lst mPd
  have yκ := b.small.normal.sub y b.big
  refine ⟨W, d', y, b, (mem_ss U c hi).mpr ⟨yκ, hull_level U c.long c.lt hP (pr eP) lst hy yκ⟩, fun j hj x hx xV => ?_⟩
  have mx := (nx_sub U c (f := fn (ss U c) j) (by rw [ss, sq_eq] at hx; exact hx)).2
  have mj : ss U c j ∈ Lev (fam U) c.μ.ord := lev_mono c.two (ss_lev U c (hj.trans hi))
  obtain ⟨⟨a, ma⟩, ha, k⟩ := l3 ⟨x, mx⟩ xV ⟨⟨j.toZFSet, (ord_mem _ _).mpr ((hj.trans hi).trans_le (plus_le.trans c.one))⟩, ⟨_, mj⟩, mem_fn.mpr ⟨j, hj, rfl⟩, hx⟩
  obtain ⟨a, h0, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  have := R a h0
  rwa [← (row_iff t c.mκ mx).mp k] at this

theorem ss_compl {i : Ordinal.{u}} (hi : i < plusL (fam U) κκ) {y : ZFSet.{u}} (hy : y ∈ ss U c i) : (κκ).toZFSet \ y ∈ ss U c i := by
  have t := lev_transitive (V := fam U) c.μ.ord
  obtain ⟨yκ, h⟩ := (mem_ss U c hi).mp hy
  have my := (hull_elm U c.long c.lt _).1 h
  refine (mem_ss U c hi).mpr ⟨fun z hz => (ZFSet.mem_sdiff.mp hz).1, ?_⟩
  obtain ⟨x, hx, e⟩ := hull_wit U c.long c.lt (Q := fun V δ v => ∀ z : Lev V δ, z.1 ∈ (v 2).1 ↔ z.1 ∈ (v 0).1 ∧ ¬ z.1 ∈ (v 1).1)
    (UF.all (Q := fun V δ (v : Fin 3 → Lev V δ) (z : Lev V δ) => z.1 ∈ (v 2).1 ↔ z.1 ∈ (v 0).1 ∧ ¬ z.1 ∈ (v 1).1) ((UF.mem 3 2).iff ((UF.mem 3 0).and (UF.mem 3 1).not)))
    ![⟨_, c.mκ⟩, ⟨y, my⟩] (Fin.forall_fin_two.mpr ⟨hull_kap U c.lt _, h⟩) ⟨⟨_, lev_sdiff c.Lm c.mκ my⟩, fun z => ZFSet.mem_sdiff⟩
  have e : ∀ z : Lev (fam U) c.μ.ord, z.1 ∈ x.1 ↔ z.1 ∈ (κκ).toZFSet ∧ ¬ z.1 ∈ y := e
  have : x.1 = (κκ).toZFSet \ y := ZFSet.ext fun z => by
    rw [ZFSet.mem_sdiff]
    exact ⟨fun hz => (e ⟨z, t _ x.2 _ hz⟩).mp hz, fun hz => (e ⟨z, t _ c.mκ _ hz.1⟩).mpr hz⟩
  exact this ▸ hx

omit c in
/-- **Small levels at κ, one for each ordinal below κ⁺ of L[V]**, any two of which disagree, and each disagrees with V. The only hypothesis is the normal measure U. -/
theorem disagree_plus : ∃ (W : Ordinal.{u} → Set ZFSet.{u}) (d : Ordinal.{u} → Ordinal.{u}) (y : Ordinal.{u} → ZFSet.{u}),
    (∀ i < plusL (fam U) (typeLT Ω), Bad U (W i) (d i) (y i)) ∧ ∀ i j, i < j → j < plusL (fam U) (typeLT Ω) → Dgr (W i) (d i) (W j) (d j) (y i) := by
  obtain ⟨c⟩ := exists_cst U
  have ex (i : Ordinal.{u}) : ∃ q : Set ZFSet.{u} × Ordinal.{u} × ZFSet.{u}, i < plusL (fam U) (typeLT Ω) → Bad U q.1 q.2.1 q.2.2 ∧ q.2.2 ∈ ss U c i ∧ ∀ j < i, ∀ t ∈ ss U c j, t ∈ fam U → t ∈ Lev q.1 q.2.1 ∧ t ∈ q.1 := by
    by_cases hi : i < plusL (fam U) (typeLT Ω)
    · obtain ⟨W, d, y, h⟩ := seq_step U c hi; exact ⟨⟨W, d, y⟩, fun _ => h⟩
    · exact ⟨⟨∅, 0, ∅⟩, fun h => absurd h hi⟩
  choose q hq using ex
  refine ⟨fun i => (q i).1, fun i => (q i).2.1, fun i => (q i).2.2, fun i hi => (hq i hi).1, fun i j l hj => ?_⟩
  have hi := l.trans hj
  obtain ⟨b, hy, -⟩ := hq i hi
  obtain ⟨b', -, k⟩ := hq j hj
  obtain ⟨m, h⟩ := k i l _ (ss_compl U c hi hy) b.compl.1
  exact b.dgr b' m h

/-- Over any well-order that is not longer than κ⁺ of L[V]. -/
theorem disagree_type (I : Type u) [LinearOrder I] [WellFoundedLT I] (h : typeLT I ≤ plusL (fam U) (typeLT Ω)) :
    ∃ (W : I → Set ZFSet.{u}) (d : I → Ordinal.{u}) (y : I → ZFSet.{u}), (∀ i, Bad U (W i) (d i) (y i)) ∧ ∀ i j, i < j → Dgr (W i) (d i) (W j) (d j) (y i) := by
  obtain ⟨W, d, y, h1, h2⟩ := disagree_plus U
  exact ⟨fun i => W (place i), fun i => d (place i), fun i => y (place i), fun i => h1 _ ((typein_lt_type _ i).trans_le h), fun i j l => h2 _ _ (place_lt.mpr l) ((typein_lt_type _ j).trans_le h)⟩

/-- **|κ| many**, for each normal measure on κ: one for each point of Ω. In particular uncountably many. -/
theorem disagree_card : ∃ (W : Ω → Set ZFSet.{u}) (d : Ω → Ordinal.{u}) (y : Ω → ZFSet.{u}), (∀ i, Bad U (W i) (d i) (y i)) ∧ ∀ i j, i < j → Dgr (W i) (d i) (W j) (d j) (y i) :=
  disagree_type U Ω kap_lt_plus.le

/-- **λ many**, λ the cofinality of κ⁺ of L[V]. -/
theorem disagree_cof : ∃ (W : (plusL (fam U) (typeLT Ω)).cof.ord.ToType → Set ZFSet.{u}) (d : (plusL (fam U) (typeLT Ω)).cof.ord.ToType → Ordinal.{u}) (y : (plusL (fam U) (typeLT Ω)).cof.ord.ToType → ZFSet.{u}),
    (∀ i, Bad U (W i) (d i) (y i)) ∧ ∀ i j, i < j → Dgr (W i) (d i) (W j) (d j) (y i) :=
  disagree_type U _ (by rw [Ordinal.type_toType]; exact Ordinal.ord_cof_le _)

/-- **κ⁺ many, if κ⁺ of L[V] is κ⁺.** -/
theorem disagree_full (h : plusL (fam U) (typeLT Ω) = (Order.succ #Ω).ord) :
    ∃ (W : (Order.succ #Ω).ord.ToType → Set ZFSet.{u}) (d : (Order.succ #Ω).ord.ToType → Ordinal.{u}) (y : (Order.succ #Ω).ord.ToType → ZFSet.{u}),
      (∀ i, Bad U (W i) (d i) (y i)) ∧ ∀ i j, i < j → Dgr (W i) (d i) (W j) (d j) (y i) :=
  disagree_type U _ (by rw [Ordinal.type_toType, h])

end Main
end Mny
end LogicUnity.CrossRepo.MainCoitPart
