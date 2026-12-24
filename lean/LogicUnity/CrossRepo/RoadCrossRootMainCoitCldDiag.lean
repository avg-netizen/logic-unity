import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldAgree
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeDiag

/-!
# The measure of a stage is not in a later stage, for ω·δ = δ

The results of `CoitAgreeDiag`. `diag`: V is normal on κ at δ and f ∈ L_δ[V]; it is not true for all y ⊆ κ in L_δ[V] that y ∈ V iff {x < κ : y ∩ x ∈ f(x)} ∈ V. `pred_notin`: **V_a ∉ N_b for a < b.**
`pred_in`: V ∩ L_δ[V] ∈ L_δ[V] if the cofinality of δ is above 2^κ; then V_a ∈ N_a for each stage (`pred_in_stage`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Stages
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Str Cert
open MainCoitPart.Stg (il ir sm il_mono ir_mono sm_mono sum_cases sm_comp tp tp_mono tp_onto theta_absorb bd_at bd_tr ord_trans iso_id iso_len seq_lt cof_theta theta_bound seq_close Norm wt tpI pl_lt pl_onto lev_common Cut bd_cut App bd_rec diag_core cut_zv lev_bd iso_bd)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Diag
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE in
theorem lev_place {k : ℕ} : ∀ (y : Fin k → ZFSet.{u}), (∀ i, y i ∈ Lev V (typeLT A)) → ∀ a : A, ∃ d : A, place a < place d ∧ ∀ i, y i ∈ Lev V (place d) := by
  have LE := hE.limit
  induction k with
  | zero =>
    intro y _ a
    obtain ⟨d, hd⟩ := place_onto (LE.succ_lt (typein_lt_type _ a))
    exact ⟨d, by rw [hd]; exact Order.lt_succ _, fun i => i.elim0⟩
  | succ k ih =>
    intro y hy a
    obtain ⟨d, h1, h2⟩ := ih (fun i => y i.castSucc) (fun i => hy _) a
    obtain ⟨b, h3, h4⟩ := lev_lt LE (hy (Fin.last k))
    obtain ⟨d', hd'⟩ := place_onto (max_lt h3 (typein_lt_type _ d))
    refine ⟨d', h1.trans_le (by rw [hd']; exact le_max_right _ _), Fin.lastCases ?_ fun i => ?_⟩
    · exact lev_mono (by rw [hd']; exact le_max_left _ _) h4
    · exact lev_mono (by rw [hd']; exact le_max_right _ _) (h2 i)

include hE in
/-- One level has the given elements of L_δ[V], as a set that is itself an element. -/
theorem lev_box {k : ℕ} (y : Fin k → ZFSet.{u}) (hy : ∀ i, y i ∈ Lev V (typeLT A)) (a : A) : ∃ d : A, ∃ B ∈ Lev V (typeLT A), place a < place d ∧
    (∀ i, y i ∈ Lev V (place d)) ∧ ∀ z, z ∈ B ↔ z ∈ Lev V (Order.succ (place d)) := by
  obtain ⟨d, h2, h3⟩ := lev_place (V := V) hE y hy a
  have LE := hE.limit
  obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := Order.succ (place d)) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
  exact ⟨d, B, lev_mono (LE.succ_lt (LE.succ_lt (typein_lt_type _ d))).le hB, h2, h3, fun z => (kB z).trans ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩

include hE H in
/-- **The diagonal set.** -/
theorem diag (f : (levS A V).M) : ¬ ∀ y : (levS A V).M, y.1 ⊆ (place c).toZFSet →
    (y.1 ∈ V ↔ (levS A V).Large (Cld.kp V c) fun x => Cut (levS A V) f y x) := by
  intro all
  have t := lev_transitive (V := V) (typeLT A)
  have hk := kap_lev (c := c) (V := V) hE.lims
  obtain ⟨d, B, hB, -, hf, kB⟩ := lev_box hE (V := V) ![f.1] (Fin.forall_fin_one.mpr f.2) c
  have td := lev_transitive (V := V) (Order.succ (place d))
  have hf : f.1 ∈ Lev V (Order.succ (place d)) := lev_mono (Order.le_succ _) (hf 0)
  obtain ⟨g, hg, kg⟩ := sep_fun (n := 0) (c := c) hE.lims (k := 2) (F := ![fun _ => f.1, fun _ => B]) (Fin.forall_fin_two.mpr ⟨sfun_cst hE.lims f.2, sfun_cst hE.lims hB⟩)
    (B := fun _ => (place c).toZFSet) (sfun_cst hE.lims hk) bd_rec
  let y : (levS A V).M := ⟨g Fin.elim0, hg.into _⟩
  let F : ZFSet.{u} → ZFSet.{u} → Prop := fun x z => ∃ v, ZFSet.pair x v ∈ f.1 ∧ z ∈ v
  have core := diag_core (κ := place c) F (· ∈ B) y.1 (fun x z ⟨v, h1, h2⟩ => (kB z).mpr (td _ (right_mem td (td _ hf _ h1)) _ h2)) fun x => (kg _ x).trans (and_congr_right fun _ => by
    change (∀ z, z ∈ B → App (ZV V) f.1 x z → ¬ ∃ v, (ZV V).Vl f.1 x v ∧ (ZV V).E z v) ↔ _
    refine forall_congr' fun z => imp_congr_right fun _ => imp_congr (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_)) ?_
    · exact iff_congr Iff.rfl (not_congr cut_zv)
    · exact not_congr (exists_congr fun v => and_congr vlZ Iff.rfl))
  have sub : y.1 ⊆ (place c).toZFSet := fun z hz => ((kg _ z).mp hz).1
  have key (x : (levS A V).M) (hx : x.1 ∈ (place c).toZFSet) : Cut (levS A V) f y x ↔ x.1 ∉ y.1 := by
    refine (lev_bd V (typeLT A) bd_cut ![f, y, x]).trans ((cut_zv (V := V) (f := f.1) (y := y.1) (x := x.1)).trans ?_)
    change F x.1 (y.1 ∩ x.1) ↔ _
    rw [core _ hx, not_not]
  obtain ⟨g', hg', kg'⟩ := sep_fun (n := 0) (c := c) hE.lims (k := 1) (F := fun _ _ => y.1) (fun _ => sfun_cst hE.lims y.2)
    (B := fun _ => (place c).toZFSet) (sfun_cst hE.lims hk) (R := fun S x => ¬ S.E (x 1) (x 0)) (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩).not
  have e : (place c).toZFSet \ y.1 = g' Fin.elim0 := by ext z; rw [ZFSet.mem_sdiff, kg']; exact Iff.rfl
  have e' : (place c).toZFSet \ y.1 ∈ Lev V (typeLT A) := by rw [e]; exact hg'.into _
  have co : (levS A V).Large (Cld.kp V c) (fun x => Cut (levS A V) f y x) ↔ (place c).toZFSet \ y.1 ∈ V := by
    constructor
    · rintro ⟨u, h1, h2⟩
      have : (place c).toZFSet \ y.1 = u.1 := by
        ext z
        rw [ZFSet.mem_sdiff]
        constructor
        · rintro ⟨a, b⟩; exact (h1 ⟨z, t _ hk _ a⟩).mpr ⟨a, (key ⟨z, t _ hk _ a⟩ a).mpr b⟩
        · intro a
          obtain ⟨b, e⟩ := (h1 ⟨z, t _ u.2 _ a⟩).mp a
          exact ⟨b, (key ⟨z, t _ u.2 _ a⟩ b).mp e⟩
      rw [this]; exact h2
    · intro h
      refine ⟨⟨_, e'⟩, fun x => ?_, h⟩
      change x.1 ∈ (place c).toZFSet \ y.1 ↔ x.1 ∈ (place c).toZFSet ∧ _
      rw [ZFSet.mem_sdiff]
      exact and_congr_right fun hx => (key x hx).symm
  have a := (all y sub).trans co
  have both (h : y.1 ∈ V) (h' : (place c).toZFSet \ y.1 ∈ V) : False := by
    refine H.empty ((congrArg (· ∈ V) ((ZFSet.eq_empty _).mpr fun z hz => ?_)).mp (H.inter _ y.2 _ e' h h'))
    obtain ⟨a, b⟩ := ZFSet.mem_inter.mp hz
    exact (ZFSet.mem_sdiff.mp b).2 a
  rcases H.ultra y.1 y.2 sub with h | h
  · exact both h (a.mp h)
  · exact both (a.mpr h) h

end Diag

/-! ### A later stage -/

section Trace
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- **The trace of a function on any set Q of the level** (`trace` is the case Q = κ). -/
theorem trace_on (f Q : (levS A V).M) : ∃ u : (levS A V).M, ∀ q : (levS A V).M, q.1 ∈ Q.1 →
    (q.1 ∈ u.1 ↔ (levS A V).Large (Cld.kp V c) fun x => ∃ z, (levS A V).Vl f x z ∧ q.1 ∈ z.1) := by
  have t := lev_transitive (V := V) (typeLT A)
  have hk := kap_lev (c := c) (V := V) hE.lims
  obtain ⟨d, B, hB, -, h3, kB⟩ := lev_box hE (V := V) ![f.1, Q.1, (place c).toZFSet] (Fin.forall_fin_succ.mpr ⟨f.2, Fin.forall_fin_two.mpr ⟨Q.2, hk⟩⟩) c
  have td := lev_transitive (V := V) (place d)
  have hf : f.1 ∈ Lev V (place d) := h3 0
  have hQ : Q.1 ∈ Lev V (place d) := h3 1
  have hκ : (place c).toZFSet ∈ Lev V (place d) := h3 2
  -- all sections are in B
  have sec (q : ZFSet.{u}) (hq : q ∈ Q.1) : ∃ r ∈ B, ∀ x, x ∈ r ↔ x ∈ (place c).toZFSet ∧ ∃ z, (ZV V).Vl f.1 x z ∧ (ZV V).E q z := by
    have bd : Bd.{u+1} 4 fun S x => S.E (x 0) (x 3) ∧ ∃ z, S.Vl (x 1) (x 0) z ∧ S.E (x 2) z :=
      Bd.and (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨3, fun _ _ => rfl⟩) (bd_at.sub (f := ![fun S x => x 1, fun S x => x 2, fun S x => x 0])
        (Fin.forall_fin_succ.mpr ⟨⟨1, fun _ _ => rfl⟩, Fin.forall_fin_two.mpr ⟨⟨2, fun _ _ => rfl⟩, ⟨0, fun _ _ => rfl⟩⟩⟩))
    have df := Df.fixN (n := 1) (k := 3) (bd.dl (V := V) (place d)) ![⟨f.1, hf⟩, ⟨q, td _ hQ _ hq⟩, ⟨(place c).toZFSet, hκ⟩]
    obtain ⟨r, hr, kr⟩ := Dl.cut (V := V) (a := place d) (Q := fun x => x ∈ (place c).toZFSet ∧ ∃ z, (ZV V).Vl f.1 x z ∧ (ZV V).E q z) df
    exact ⟨r, (kB _).mpr hr, fun x => (kr x).trans ⟨fun h => h.2, fun h => ⟨td _ hκ _ h.1, h⟩⟩⟩
  obtain ⟨u, hu, ku⟩ := sep_fun (n := 0) (c := c) hE.lims (k := 3) (F := ![fun _ => f.1, fun _ => (place c).toZFSet, fun _ => B])
    (Fin.forall_fin_succ.mpr ⟨sfun_cst hE.lims f.2, Fin.forall_fin_two.mpr ⟨sfun_cst hE.lims hk, sfun_cst hE.lims hB⟩⟩)
    (B := fun _ => Q.1) (sfun_cst hE.lims Q.2) bd_tr
  refine ⟨⟨u Fin.elim0, hu.into _⟩, fun q hq => (ku _ _).trans ?_⟩
  have val (x : (levS A V).M) : (∃ z, (ZV V).Vl f.1 x.1 z ∧ (ZV V).E q.1 z) ↔ ∃ z, (levS A V).Vl f x z ∧ q.1 ∈ z.1 :=
    (lev_bd V (typeLT A) bd_at ![f, q, x]).symm
  obtain ⟨r₀, h0, k0⟩ := sec q.1 hq
  constructor
  · rintro ⟨-, r, hr, h1, h2, h3⟩
    have h1 : r ∈ V := h1
    have hr : r ∈ B := hr
    exact ⟨⟨r, t _ hB _ hr⟩, fun x => ⟨fun hx => ⟨(h2 x.1 hx).1, (val x).mp (h2 x.1 hx).2⟩, fun hx => h3 x.1 hx.1 ((val x).mpr hx.2)⟩, h1⟩
  · rintro ⟨r, h1, h2⟩
    have : r.1 = r₀ := by
      ext y
      rw [k0]
      constructor
      · intro hy
        obtain ⟨a, b⟩ := (h1 ⟨y, t _ r.2 _ hy⟩).mp hy; exact ⟨a, (val ⟨y, t _ r.2 _ hy⟩).mpr b⟩
      · rintro ⟨a, b⟩; exact (h1 ⟨y, t _ hk _ a⟩).mpr ⟨a, (val ⟨y, t _ hk _ a⟩).mp b⟩
    refine ⟨hq, r.1, by change r.1 ∈ B; rw [this]; exact h0, h2, fun y hy => ?_, fun y hy hz => ?_⟩
    · obtain ⟨a, b⟩ := (h1 ⟨y, t _ r.2 _ hy⟩).mp hy; exact ⟨a, (val ⟨y, t _ r.2 _ hy⟩).mpr b⟩
    · have hy : y ∈ (place c).toZFSet := hy
      exact (h1 ⟨y, t _ hk _ hy⟩).mpr ⟨hy, (val ⟨y, t _ hk _ hy⟩).mp hz⟩

variable {I : Type u} [LinearOrder I] [WfI hE H I]

/-- The same in a stage. -/
theorem trace_stage_on (f Q : DIter hE.lims H I) : ∃ u, ∀ q, mem hE.lims H I q Q → (mem hE.lims H I q u ↔
    (dS hE.lims H I).Large (kap hE H I) fun x => ∃ z, (dS hE.lims H I).Vl f x z ∧ mem hE.lims H I q z) := by
  let i := col hE H I
  obtain ⟨u, hu⟩ := trace_on (ampI hE H I) (norI hE H I) (i.e f) (i.e Q)
  refine ⟨i.e.symm u, fun q hq => ?_⟩
  have h1 : mem hE.lims H I q (i.e.symm u) ↔ (i.e q).1 ∈ u.1 := (i.mem _ _).trans (by rw [i.e.apply_symm_apply]; exact Iff.rfl)
  rw [h1, hu _ ((i.mem q Q).mp hq), ← col_kap]
  exact (i.large fun x => i.ex_iff fun z => and_congr i.vl (i.mem _ _)).symm
end Trace

section Later
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {W : Type u} [LinearOrder W] [WellFoundedLT W]
variable [wf : ∀ a : W, WfI hE H (Iio a)]

/-- **An element of M_b has a trace in M_a on each set Q ∈ M_a.** -/
theorem low_on (b : W) : ∀ {a : W} (h : a ≤ b) (Q) (y), ∃ u, ∀ q, mem hE.lims H (Iio a) q Q →
    (mem hE.lims H (Iio a) q u ↔ mem hE.lims H (Iio b) (mp hE H h q) y) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
  intro a h Q y
  rcases h.eq_or_lt with rfl | l
  · exact ⟨y, fun q _ => by rw [mp_refl]⟩
  by_cases sc : ∃ d, d ⋖ b
  · obtain ⟨d, k⟩ := sc
    have ad : a ≤ d := not_lt.mp fun x => k.2 x l
    have lt : ∀ i : Iio d, (⟨i.1, i.2.trans k.lt⟩ : Iio b) < ⟨d, k.lt⟩ := fun i => i.2
    obtain ⟨ev, k1, k2⟩ := iter_succ hE H (incl_mono k.le) (l := ⟨d, k.lt⟩) lt (next_cov k)
    obtain ⟨f, rfl⟩ := k1.onto y
    obtain ⟨u', hu'⟩ := trace_stage_on hE H f.1 (mp hE H ad Q)
    obtain ⟨u, hu⟩ := ih d k.lt ad Q u'
    refine ⟨u, fun q hq => ?_⟩
    have hq' : mem hE.lims H (Iio d) (mp hE H ad q) (mp hE H ad Q) := (map_mem hE H (incl_mono ad) q Q).mpr hq
    have fn : (dS hE.lims H (Iio b)).Fn (mp hE H k.le f.1) (kap hE H (Iio b)) :=
      (map_bd hE H (incl_mono k.le) bd_fn ![f.1, kap hE H (Iio d)]).mpr f.2
    obtain ⟨w, -, hw⟩ := fn.1 (pt hE H ⟨d, k.lt⟩) (pt_kap hE H _)
    have k3 := last_bd hE H (incl_mono k.le) (l := ⟨d, k.lt⟩) lt (n := 2) bd_at ![f.1, mp hE H ad q]
    refine (hu q hq).trans ((hu' _ hq').trans (k3.symm.trans ?_))
    rw [← mp_trans hE H ad k.le]
    constructor
    · rintro ⟨z, h1, h2⟩
      have : z = ev f := (hw z h1).trans (hw _ (k2 f)).symm
      exact this ▸ h2
    · exact fun h => ⟨ev f, k2 f, h⟩
  · obtain ⟨d, k, x, rfl⟩ := (iter_isIter hE H W).lim_onto b (not_isMin_iff.mpr ⟨a, l⟩) (fun d k => sc ⟨d, k⟩) y
    let e := max a d
    have he : e < b := max_lt l k
    obtain ⟨u, hu⟩ := ih e he (le_max_left a d) Q (mp hE H (le_max_right a d) x)
    refine ⟨u, fun q hq => (hu q hq).trans ?_⟩
    change _ ↔ mem hE.lims H (Iio b) _ (mp hE H k.le x)
    rw [← mp_trans hE H (le_max_right a d) he.le, ← mp_trans hE H (le_max_left a d) he.le]
    exact (map_mem hE H (incl_mono he.le) _ _).symm

/-- **V_a is not a part of an element of the next stage in the sense of the subsets of κ_a.** -/
theorem next_notin {a s : W} (h : a ⋖ s) (u : Lev (vv hE H s) (dl hE H s)) :
    ¬ ∀ y ∈ Lev (vv hE H a) (dl hE H a), y ⊆ (kp hE H a).toZFSet → (y ∈ vv hE H a ↔ y ∈ u.1) := by
  intro all
  obtain ⟨p, rfl⟩ := exists_col hE H u
  have lt : ∀ i : Iio a, (⟨i.1, i.2.trans h.lt⟩ : Iio s) < ⟨a, h.lt⟩ := fun i => i.2
  obtain ⟨ev, k1, k2⟩ := iter_succ hE H (incl_mono h.le) (l := ⟨a, h.lt⟩) lt (next_cov h)
  obtain ⟨f, rfl⟩ := k1.onto p
  have fn : (dS hE.lims H (Iio s)).Fn (mp hE H h.le f.1) (kap hE H (Iio s)) :=
    (map_bd hE H (incl_mono h.le) bd_fn ![f.1, kap hE H (Iio a)]).mpr f.2
  obtain ⟨w, -, hw⟩ := fn.1 (pt hE H ⟨a, h.lt⟩) (pt_kap hE H _)
  refine diag (ampI hE H (Iio a)) (norI hE H (Iio a)) ((col hE H (Iio a)).e f.1) fun y sub => (all y.1 y.2 sub).trans ?_
  obtain ⟨q, rfl⟩ := exists_col hE H y
  have k3 := last_bd hE H (incl_mono h.le) (l := ⟨a, h.lt⟩) lt (n := 2) bd_cut ![f.1, q]
  have k4 : (dS hE.lims H (Iio a)).Large (kap hE H (Iio a)) (fun x => Cut (dS hE.lims H (Iio a)) f.1 q x) ↔
      (levS (OI hE H (Iio a)) (vv hE H a)).Large (Cld.kp (vv hE H a) (cI hE H (Iio a)))
        fun x => Cut (levS (OI hE H (Iio a)) (vv hE H a)) ((col hE H (Iio a)).e f.1) ((col hE H (Iio a)).e q) x := by
    rw [← col_kap]
    exact (col hE H (Iio a)).large fun x => iso_bd (col hE H (Iio a)) bd_cut ![f.1, q, x]
  refine Iff.trans ?_ (k3.trans k4)
  have k5 : Cut (dS hE.lims H (Iio s)) (mp hE H h.le f.1) (mp hE H h.le q) (pt hE H ⟨a, h.lt⟩) ↔ _ :=
    (iso_bd (col hE H (Iio s)) bd_cut ![mp hE H h.le f.1, mp hE H h.le q, pt hE H ⟨a, h.lt⟩]).trans
    ((lev_bd (vv hE H s) (dl hE H s) bd_cut ![(col hE H (Iio s)).e (mp hE H h.le f.1), (col hE H (Iio s)).e (mp hE H h.le q),
      (col hE H (Iio s)).e (pt hE H ⟨a, h.lt⟩)]).trans (cut_zv (f := ((col hE H (Iio s)).e (mp hE H h.le f.1)).1)
      (y := ((col hE H (Iio s)).e (mp hE H h.le q)).1) (x := ((col hE H (Iio s)).e (pt hE H ⟨a, h.lt⟩)).1)))
  refine Iff.trans ?_ k5.symm
  have val (v : ZFSet.{u}) : ZFSet.pair ((col hE H (Iio s)).e (pt hE H ⟨a, h.lt⟩)).1 v ∈ ((col hE H (Iio s)).e (mp hE H h.le f.1)).1 ↔
      v = ((col hE H (Iio s)).e (ev f)).1 := by
    constructor
    · intro hv
      have t := lev_transitive (V := vv hE H s) (dl hE H s)
      obtain ⟨z, hz⟩ := exists_col hE H (⟨v, right_mem t (t _ ((col hE H (Iio s)).e (mp hE H h.le f.1)).2 _ hv)⟩ : Lev (vv hE H s) (dl hE H s))
      have ez : ((col hE H (Iio s)).e z).1 = v := congrArg Subtype.val hz
      have : (dS hE.lims H (Iio s)).Vl (mp hE H h.le f.1) (pt hE H ⟨a, h.lt⟩) z :=
        (col hE H (Iio s)).vl.mpr ((lev_vl (a := dl hE H s) _ _ _).mpr (by rw [ez]; exact hv))
      rw [← ez, (hw z this).trans (hw _ (k2 f)).symm]
    · rintro rfl
      exact (lev_vl (a := dl hE H s) _ _ _).mp ((col hE H (Iio s)).vl.mp (k2 f))
  have part : ((col hE H (Iio s)).e (mp hE H h.le q)).1 ∩ ((col hE H (Iio s)).e (pt hE H ⟨a, h.lt⟩)).1 = ((col hE H (Iio a)).e q).1 := by
    rw [pt_col, ← pi_col]; exact pi_part hE H h.le _ sub
  constructor
  · intro k
    exact ⟨_, (val _).mpr rfl, by
      rw [part]; exact k⟩
  · rintro ⟨v, h1, h2⟩
    have h1 := (val v).mp h1
    have h2 : ((col hE H (Iio s)).e (mp hE H h.le q)).1 ∩ ((col hE H (Iio s)).e (pt hE H ⟨a, h.lt⟩)).1 ∈ v := h2
    rwa [part, h1] at h2

/-- An element of a stage is a part of the image of a set B ∈ L_δ[V]. -/
theorem cst_cover (I : Type u) [LinearOrder I] (p : DIter hE.lims H I) : ∃ B, ∀ q, mem hE.lims H I q p → mem hE.lims H I q (cst hE H I B) := by
  obtain ⟨B, hB⟩ := cst_cofinal hE H p
  obtain ⟨d, D, hD, -, h, kD⟩ := lev_box hE (V := V) ![B.1] (Fin.forall_fin_one.mpr B.2) c
  have td := lev_transitive (V := V) (Order.succ (place d))
  refine ⟨⟨D, hD⟩, fun q hq => ?_⟩
  have k : (dS hE.lims H I).M → Prop := fun _ => True
  obtain ⟨F, rfl⟩ := exists_cl p
  obtain ⟨G, rfl⟩ := exists_cl q
  have hB : Lg hE.lims H I {s | F.1 s ∈ B.1} := hB
  have hq : Lg hE.lims H I {s | G.1 s ∈ F.1 s} := hq
  change Lg hE.lims H I {s | G.1 s ∈ D}
  exact AE.mono (AE.inter hB hq) fun s hs => (kD _).mpr (td _ (td _ (lev_mono (Order.le_succ _) (h 0)) _ hs.1) _ hs.2)

/-- **Theorem.** W is a well-order and all stages N_a, a ∈ W, are well-founded. For a < b the predicate V_a is not an element of N_b. -/
theorem pred_notin {a b : W} (h : a < b) : ¬ ∃ u ∈ Lev (vv hE H b) (dl hE H b), ∀ y, y ∈ u ↔ y ∈ vv hE H a := by
  rintro ⟨u, hu, ku⟩
  obtain ⟨p, hp⟩ := exists_col hE H (⟨u, hu⟩ : Lev (vv hE H b) (dl hE H b))
  have ep : ((col hE H (Iio b)).e p).1 = u := congrArg Subtype.val hp
  obtain ⟨s, hs, sb⟩ := exists_next h
  obtain ⟨B, hB⟩ := cst_cover hE H (Iio b) p
  let Q := cst hE H (Iio s) B
  obtain ⟨u', hu'⟩ := low_on hE H b sb Q p
  refine next_notin hE H hs ⟨_, lev_inter (ampI hE H (Iio s)).limit ((col hE H (Iio s)).e u').2 ((col hE H (Iio s)).e Q).2⟩ fun y hy sub => ?_
  obtain ⟨q, hq⟩ := exists_col hE H (⟨y, (sub_iff hE H hs.le sub).mp hy⟩ : Lev (vv hE H s) (dl hE H s))
  have eq : ((col hE H (Iio s)).e q).1 = y := congrArg Subtype.val hq
  -- y does not move from s to b
  have fix : ((col hE H (Iio b)).e (mp hE H sb q)).1 = y := by
    have k := (pi_mem hE H sb)
    have e1 : (pi hE H sb ((col hE H (Iio s)).e q)).1 ⊆ (kp hE H s).toZFSet := by
      intro z hz
      -- the image of y is a part of the image of κ_a, and κ_a does not move
      have ks : (kp hE H a).toZFSet ∈ (kp hE H s).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_lt hE H hs.lt)
      let K : Lev (vv hE H s) (dl hE H s) := ⟨_, lev_transitive _ _ (kl hE H s).2 _ ks⟩
      have eK := pi_fix hE H sb K ks
      have bs : Bd.{u+1} 2 fun S x => ∀ t, S.E t (x 0) → S.E t (x 1) := Bd.all ⟨0, fun _ _ => rfl⟩ (Bd.mem ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)
      obtain ⟨φ, sp⟩ := bs
      have su := pi_sat hE H sb φ ![(col hE H (Iio s)).e q, K]
      have := (sp _ _).mpr (su.mpr ((sp _ _).mp fun z hz => by
        change z.1 ∈ (kp hE H a).toZFSet
        have hz : z.1 ∈ ((col hE H (Iio s)).e q).1 := hz
        rw [eq] at hz; exact sub hz)) ⟨z, lev_transitive _ _ (pi hE H sb _).2 _ hz⟩ hz
      have this : z ∈ (pi hE H sb K).1 := this
      rw [eK] at this
      exact ord_trans this ks
    have e2 := pi_part hE H sb ((col hE H (Iio s)).e q) (by rw [eq]; exact fun z hz => ord_trans (sub hz) (Ordinal.toZFSet_mem_toZFSet_iff.mpr (kap_lt hE H hs.lt)))
    rw [← pi_col]
    refine Eq.trans ?_ (e2.trans eq)
    ext z; rw [ZFSet.mem_inter]
    exact ⟨fun hz => ⟨hz, e1 hz⟩, fun hz => hz.1⟩
  have m1 : mem hE.lims H (Iio b) (mp hE H sb q) p ↔ y ∈ vv hE H a := by
    refine ((col hE H (Iio b)).mem _ _).trans ?_
    change ((col hE H (Iio b)).e (mp hE H sb q)).1 ∈ ((col hE H (Iio b)).e p).1 ↔ _
    rw [fix, ep]; exact ku y
  have m2 (r) : mem hE.lims H (Iio s) q r ↔ y ∈ ((col hE H (Iio s)).e r).1 := by
    refine ((col hE H (Iio s)).mem _ _).trans ?_
    change ((col hE H (Iio s)).e q).1 ∈ _ ↔ _
    rw [eq]
  rw [ZFSet.mem_inter, ← m2, ← m2, ← m1]
  constructor
  · intro k
    have : mem hE.lims H (Iio s) q Q := (map_mem hE H (incl_mono sb) q Q).mp (hB _ k)
    exact ⟨(hu' q this).mpr k, this⟩
  · rintro ⟨k1, k2⟩; exact (hu' q k2).mp k1

end Later

/-! ### The measure as an element of its own stage -/

section Own
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE in
/-- **If the cofinality of δ is above 2^κ then V ∩ L_δ[V] ∈ L_δ[V].** -/
theorem pred_in (hc : 2 ^ #(Iio c) < (typeLT A).cof) (sub : ∀ x ∈ V, x ⊆ (place c).toZFSet) :
    ∃ u ∈ Lev V (typeLT A), ∀ y, y ∈ u ↔ y ∈ V ∧ y ∈ Lev V (typeLT A) := by
  have LE := hE.limit
  -- the elements of V in the level, given by subsets of κ
  let co : Set (Iio c) → ZFSet.{u} := fun X => os (place c) (im c X)
  have onto (y) (hy : y ∈ V) : ∃ X, co X = y := by
    refine ⟨{x | (place x.1).toZFSet ∈ y}, ?_⟩
    ext z
    rw [Rel.mem_os]
    constructor
    · rintro ⟨a, -, ⟨x, hx, rfl⟩, rfl⟩; exact hx
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (sub y hy hz)
      obtain ⟨x, rfl⟩ := place_onto (A := A) (ha.trans (typein_lt_type _ c))
      exact ⟨_, ha, ⟨⟨x, place_lt.mp ha⟩, hz, rfl⟩, rfl⟩
  have ex (X : Set (Iio c)) : ∃ b < typeLT A, co X ∈ Lev V (typeLT A) → co X ∈ Lev V b := by
    by_cases h : co X ∈ Lev V (typeLT A)
    · rw [lev_limit LE] at h
      obtain ⟨b, hb, k⟩ := mem_iUnion₂.mp h
      exact ⟨b, hb, fun _ => k⟩
    · exact ⟨0, LE.bot_lt, fun k => absurd k h⟩
  choose b hb kb using ex
  have lt : (⨆ X, b X) < typeLT A := Ordinal.iSup_lt_of_lt_cof (by rwa [mk_set]) hb
  obtain ⟨u, hu, ku⟩ := Dl.cut (V := V) (a := ⨆ X, b X) (Q := fun y => y ∈ V) (Dl.big 0)
  refine ⟨u, lev_mono (LE.succ_lt lt).le hu, fun y => (ku y).trans ⟨fun h => ⟨h.2, lev_mono lt.le h.1⟩, fun h => ⟨?_, h.1⟩⟩⟩
  obtain ⟨X, rfl⟩ := onto y h.1
  exact lev_mono (Ordinal.le_iSup b X) (kb X h.2)

/-- **Then V' ∈ L_δ'[V'] for each stage.** -/
theorem pred_in_stage (h : ∃ u ∈ Lev V (typeLT A), ∀ y, y ∈ u ↔ y ∈ V ∧ y ∈ Lev V (typeLT A)) (I : Type u) [LinearOrder I] [WfI hE H I] :
    ∃ u ∈ Lev (VI hE H I) (typeLT (OI hE H I)), ∀ y, y ∈ u ↔ y ∈ VI hE H I := by
  obtain ⟨u, hu, ku⟩ := h
  let i := col hE H I
  have key (q : DIter hE.lims H I) : mem hE.lims H I q (cst hE H I ⟨u, hu⟩) ↔ big hE.lims H I q := by
    obtain ⟨F, rfl⟩ := exists_cl q
    change Lg hE.lims H I {s | F.1 s ∈ u} ↔ Lg hE.lims H I {s | F.1 s ∈ V}
    have : {s | F.1 s ∈ u} = {s | F.1 s ∈ V} := by
      ext s; exact (ku _).trans ⟨fun h => h.1, fun h => ⟨h, by obtain ⟨n, f, a, hf, e⟩ := F.2; rw [e]; exact hf.into _⟩⟩
    rw [this]
  refine ⟨_, (i.e (cst hE H I ⟨u, hu⟩)).2, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨q, hq⟩ := i.e.surjective ⟨y, lev_transitive _ _ (i.e _).2 _ hy⟩
    have e : (i.e q).1 = y := congrArg Subtype.val hq
    have := (i.big q).mp ((key q).mp ((i.mem _ _).mpr (by change (i.e q).1 ∈ _; rw [e]; exact hy)))
    change (i.e q).1 ∈ _ at this
    rwa [e] at this
  · obtain ⟨q, hq⟩ := i.e.surjective ⟨y, stV_lev hE H I hy⟩
    have e : (i.e q).1 = y := congrArg Subtype.val hq
    have := (i.mem _ _).mp ((key q).mpr ((i.big q).mpr (by change (i.e q).1 ∈ _; rw [e]; exact hy)))
    change (i.e q).1 ∈ _ at this
    rwa [e] at this
end Own

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Stages
