import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageAdd

/-!
# The maps between the stages

W is a well-order, and for a ∈ W the iterate M_a of (L_δ[V], ∈, V) along {i : i < a} is well-founded. So M_a ≅ N_a = (L_{δ_a}[V_a], ∈, V_a) with the image κ_a of κ.
`pi a b : N_a → N_b`, for a ≤ b, is the map M_a → M_b between these levels. Here a < b.

* `pi_sat`, `pi_sigma`: the maps keep the truth of bounded formulas, and of ∃y φ for bounded φ; `pi_kap`: κ_a goes to κ_b.
* `pi_fix`: **the elements of κ_a do not move**; `pt_col`: the point of index a in M_b is κ_a; `kap_lt`: **κ_a < κ_b**. So κ_a is the first ordinal
  that moves. `kap_lim`: for a limit b, κ_b is the union of the κ_a with a < b.
* `sub_iff`: **N_a and N_b have the same subsets of κ_a**; for such a set y of N_a the part of its image below κ_a is y (`pi_part`).
* `pred_iff`: **y ∈ V_a iff y ⊆ κ_a, y ∈ N_a and κ_a is an element of the image of y**; `pred_disj`: **no set is in V_a and in V_b.** So V_a and V_b agree
  exactly on the sets that are in neither.

`trace`: for a function f in L_δ[V] the set of the q ∈ κ with {x < κ : q ∈ f(x)} ∈ V is in L_δ[V].
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-! ### The trace of a function -/

/-- There is a value of x0 at x2 that has x1 as an element. -/
theorem bd_at : Bd.{v} 3 fun S x => ∃ z, S.Vl (x 0) (x 2) z ∧ S.E (x 1) z := by
  have : Bd.{v} 3 fun S x => S.Vb (x 0) (x 2) fun z => S.E (x 1) z :=
    bd_vb (R := fun S x z => S.E (x 1) z) ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨5, fun _ _ => rfl⟩)
  exact this.congr fun S x => Str.vb_iff.symm

/-- The formula for the trace: x0 is f, x1 is κ, x2 is a set that has all sections as elements. -/
theorem bd_tr : Bd.{v} 4 fun S x => ∃ r, S.E r (x 2) ∧ S.P r ∧ (∀ y, S.E y r → S.E y (x 1) ∧ ∃ z, S.Vl (x 0) y z ∧ S.E (x 3) z) ∧
    ∀ y, S.E y (x 1) → (∃ z, S.Vl (x 0) y z ∧ S.E (x 3) z) → S.E y r := by
  have h : Bd.{v} 6 fun S x => ∃ z, S.Vl (x 0) (x 5) z ∧ S.E (x 3) z :=
    bd_at.sub (f := ![fun S x => x 0, fun S x => x 3, fun S x => x 5]) (Fin.forall_fin_succ.mpr ⟨⟨0, fun _ _ => rfl⟩, Fin.forall_fin_two.mpr
      ⟨⟨3, fun _ _ => rfl⟩, ⟨5, fun _ _ => rfl⟩⟩⟩)
  exact Bd.ex ⟨2, fun _ _ => rfl⟩ (Bd.and (Bd.big ⟨4, fun _ _ => rfl⟩) (Bd.and
    (Bd.all ⟨4, fun _ _ => rfl⟩ (Bd.and (Bd.mem ⟨5, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) h))
    (Bd.all ⟨1, fun _ _ => rfl⟩ (h.imp (Bd.mem ⟨5, fun _ _ => rfl⟩ ⟨4, fun _ _ => rfl⟩)))))

section Trace
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include H in
/-- **The trace of a function is in the level.** -/
theorem trace (f : (levS A V).M) : ∃ u : (levS A V).M, ∀ q : (levS A V).M, q.1 ∈ (place c).toZFSet →
    (q.1 ∈ u.1 ↔ (levS A V).Large (kapL c V hE) fun x => ∃ z, (levS A V).Vl f x z ∧ q.1 ∈ z.1) := by
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  have t := lev_transitive (V := V) (typeLT A)
  have hk := lev_kap (c := c) (V := V) hE
  obtain ⟨g, hg, kg⟩ := sfun_sep (n := 1) (c := c) hE (k := 2) (F := ![fun _ => f.1, fun s => (place (s 0).1).toZFSet])
    (Fin.forall_fin_two.mpr ⟨sfun_const hV hE m f.2, sfun_coord hV hE m 0⟩) (B := fun _ => (place c).toZFSet) (sfun_const hV hE m hk) bd_at
  obtain ⟨d, hd⟩ := hg.bounded hV hE
  obtain ⟨B, hB, kB⟩ := Dl.cut (V := V) (a := place d) (Q := fun _ => True) (Df.false.not.congr fun _ => by simp)
  have LE := (hE.closed (pos_type c)).limit
  have hB : B ∈ Lev V (typeLT A) := lev_mono (LE.succ_lt (typein_lt_type _ d)).le hB
  obtain ⟨u, hu, ku⟩ := sfun_sep (n := 0) (c := c) hE (k := 3) (F := ![fun _ => f.1, fun _ => (place c).toZFSet, fun _ => B])
    (Fin.forall_fin_succ.mpr ⟨sfun_const₀ hE f.2, Fin.forall_fin_two.mpr ⟨sfun_const₀ hE hk, sfun_const₀ hE hB⟩⟩)
    (B := fun _ => (place c).toZFSet) (sfun_const₀ hE hk) bd_tr
  refine ⟨⟨u Fin.elim0, hu.into _⟩, fun q hq => (ku _ _).trans ?_⟩
  -- values in the universe and in the level
  have val (x : (levS A V).M) : (∃ z, (ZV V).Vl f.1 x.1 z ∧ (ZV V).E q.1 z) ↔ ∃ z, (levS A V).Vl f x z ∧ q.1 ∈ z.1 := by
    constructor
    · rintro ⟨z, h1, h2⟩
      have h1' := vlZ.mp h1
      have hz : z ∈ Lev V (typeLT A) := right_mem t (t _ f.2 _ h1')
      exact ⟨⟨z, hz⟩, (lev_vl (a := typeLT A) f x ⟨z, hz⟩).mpr h1', h2⟩
    · rintro ⟨z, h1, h2⟩; exact ⟨z.1, vlZ.mpr ((lev_vl (a := typeLT A) f x z).mp h1), h2⟩
  constructor
  · rintro ⟨-, r, hr, h1, h2, h3⟩
    have h1 : r ∈ V := h1
    have hr : r ∈ B := hr
    refine ⟨⟨r, t _ hB _ hr⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, h1⟩
    · obtain ⟨a, b⟩ := h2 x.1 hx; exact ⟨a, (val x).mp b⟩
    · exact h3 x.1 hx.1 ((val x).mpr hx.2)
  · rintro ⟨r, h1, h2⟩
    refine ⟨hq, r.1, ?_, h2, fun y hy => ?_, fun y hy hz => ?_⟩
    · obtain ⟨a, ha, ea⟩ := Ordinal.mem_toZFSet_iff.mp hq
      obtain ⟨a, rfl⟩ := below ha
      have : r.1 = g fun _ => a := by
        ext y
        rw [kg]
        constructor
        · intro hy
          obtain ⟨h3, h4⟩ := (h1 ⟨y, t _ r.2 _ hy⟩).mp hy
          refine ⟨h3, ?_⟩
          have := (val ⟨y, t _ r.2 _ hy⟩).mpr h4
          rw [← ea] at this; exact this
        · rintro ⟨h3, h4⟩
          refine (h1 ⟨y, t _ hk _ h3⟩).mpr ⟨h3, (val ⟨y, t _ hk _ h3⟩).mp ?_⟩
          rw [← ea]; exact h4
      change r.1 ∈ B
      rw [this]; exact (kB _).mpr ⟨hd _, trivial⟩
    · obtain ⟨a, b⟩ := (h1 ⟨y, t _ r.2 _ hy⟩).mp hy; exact ⟨a, (val ⟨y, t _ r.2 _ hy⟩).mpr b⟩
    · have hy : y ∈ (place c).toZFSet := hy
      exact (h1 ⟨y, t _ hk _ hy⟩).mpr ⟨hy, (val ⟨y, t _ hk _ hy⟩).mp hz⟩

variable {I : Type u} [LinearOrder I] [WellFoundedLT (OI hE H I)]

/-- The same in a stage. -/
theorem trace_stage (f : SIter hE H I) : ∃ u, ∀ q, SIter.mem hE H I q (SIter.kap hE H I) → (SIter.mem hE H I q u ↔
    (siterS hE H I).Large (SIter.kap hE H I) fun x => ∃ z, (siterS hE H I).Vl f x z ∧ SIter.mem hE H I q z) := by
  let i := col hE H I
  obtain ⟨u, hu⟩ := trace (ampI hE H I) (norI hE H I) (i.e f)
  refine ⟨i.e.symm u, fun q hq => ?_⟩
  have hq' : (i.e q).1 ∈ (place (cI hE H I)).toZFSet :=
    ((i.mem q _).trans (iff_of_eq (congrArg (fun y : (levS (OI hE H I) (VI hE H I)).M => (i.e q).1 ∈ y.1) (col_kap hE H I)))).mp hq
  have h1 : SIter.mem hE H I q (i.e.symm u) ↔ (i.e q).1 ∈ u.1 := (i.mem _ _).trans (by rw [i.e.apply_symm_apply]; exact Iff.rfl)
  rw [h1, hu _ hq', ← col_kap]
  exact (i.large fun x => i.ex_iff fun z => and_congr i.vl (i.mem _ _)).symm
end Trace

/-- Levels are closed under intersections. -/
theorem lev_inter {B : Type u} [LinearOrder B] [WellFoundedLT B] {V : Set ZFSet.{u}} (hB : Ample (typeLT B)) (d : B) {x y : ZFSet.{u}} (hx : x ∈ Lev V (typeLT B))
    (hy : y ∈ Lev V (typeLT B)) : x ∩ y ∈ Lev V (typeLT B) := by
  obtain ⟨g, hg, kg⟩ := sfun_sep (n := 0) (c := d) hB (k := 1) (F := fun _ _ => y) (fun _ => sfun_const₀ hB hy) (B := fun _ => x) (sfun_const₀ hB hx)
    (R := fun S x => S.E (x 1) (x 0)) (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩)
  have : x ∩ y = g Fin.elim0 := by ext z; rw [ZFSet.mem_inter, kg]; exact Iff.rfl
  rw [this]; exact hg.into _

/-- **V' is a part of L_δ'[V'].** -/
theorem stV_lev {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    (I : Type u) [LinearOrder I] [WellFoundedLT (OI hE H I)] {y : ZFSet.{u}} (hy : y ∈ VI hE H I) : y ∈ Lev (VI hE H I) (typeLT (OI hE H I)) := by
  let hδ := hE.limC (pos_type c)
  let m := ((normalAt_iff hE).mp H).2
  obtain ⟨h1, ⟨q, -, hq⟩, h2⟩ := id hy
  obtain ⟨b, hb, sub, k⟩ := (same_sets (N := stN hδ m I) (ampI hE H I) _).mp ⟨place q, typein_lt_type _ q, rfl⟩
  rw [lev_stV hδ m I] at k
  have e : y = os b (T (stN hδ m I) (place q)) ∩ (js hδ m I c).toZFSet := by
    ext z
    rw [ZFSet.mem_inter, Rel.mem_os]
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (h1 hz)
      obtain ⟨x, rfl⟩ := below ha
      have hx := (iter_mem hδ m x.1 q).mp ((hq x.1 x.2).mpr hz)
      exact ⟨⟨_, sub hx, hx, rfl⟩, h1 hz⟩
    · rintro ⟨⟨a, -, hx, rfl⟩, h3⟩
      obtain ⟨x, rfl⟩ := below (Ordinal.toZFSet_mem_toZFSet_iff.mp h3)
      exact (hq x.1 x.2).mp ((iter_mem hδ m x.1 q).mpr hx)
  rw [e]
  exact lev_inter (ampI hE H I) (cI hE H I) k (lev_kap (ampI hE H I))

/-! ### Elements below the points -/

section Points
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I]

theorem ord_trans {a : Ordinal.{u}} {x y : ZFSet.{u}} (h : x ∈ y) (k : y ∈ a.toZFSet) : x ∈ a.toZFSet := by
  obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
  obtain ⟨d, hd, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hd.trans hb)

theorem pt_trans {l : I} {x y : SIter hE H I} (h : SIter.mem hE H I x y) (k : SIter.mem hE H I y (SIter.pt hE H l)) : SIter.mem hE H I x (SIter.pt hE H l) := by
  obtain ⟨F, rfl⟩ := exists_cl hE H x
  obtain ⟨G, rfl⟩ := exists_cl hE H y
  have h : Lg hE H I {s | F.1 s ∈ G.1 s} := h
  have k : Lg hE H I {s | G.1 s ∈ (place (s l).1).toZFSet} := k
  exact AE.mono (AE.inter h k) fun s hs => ord_trans hs.1 hs.2

theorem kap_trans {x y : SIter hE H I} (h : SIter.mem hE H I x y) (k : SIter.mem hE H I y (SIter.kap hE H I)) : SIter.mem hE H I x (SIter.kap hE H I) := by
  obtain ⟨F, rfl⟩ := exists_cl hE H x
  obtain ⟨G, rfl⟩ := exists_cl hE H y
  have h : Lg hE H I {s | F.1 s ∈ G.1 s} := h
  have k : Lg hE H I {s | G.1 s ∈ (place c).toZFSet} := k
  exact AE.mono (AE.inter h k) fun s hs => ord_trans hs.1 hs.2

end Points

/-! ### The iteration along a well-order -/

section Maps
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {W : Type u} [LinearOrder W] [WellFoundedLT W]

/-- The map M_a → M_b. -/
abbrev mp {a b : W} (h : a ≤ b) : SIter hE H (Iio a) → SIter hE H (Iio b) := SIter.map hE H (incl_mono h)

theorem mp_trans {a b d : W} (h : a ≤ b) (k : b ≤ d) (x) : mp hE H k (mp hE H h x) = mp hE H (h.trans k) x := map_comp' hE H _ _ (incl_mono (h.trans k)) rfl x
theorem mp_refl {a : W} (x) : mp hE H (le_refl a) x = x := map_id hE H x

/-- The least index above a. -/
theorem exists_next {a b : W} (h : a < b) : ∃ s, a ⋖ s ∧ s ≤ b := by
  obtain ⟨s, h1, h2⟩ := (wellFounded_lt (α := W)).has_min {s | a < s} ⟨b, h⟩
  exact ⟨s, ⟨h1, fun x k1 k2 => h2 x k1 k2⟩, not_lt.mp (h2 b h)⟩

theorem next_cov {a s : W} (h : a ⋖ s) (j : Iio s) : j = ⟨a, h.lt⟩ ∨ ∃ i : Iio a, (⟨i.1, i.2.trans h.lt⟩ : Iio s) = j := by
  rcases (not_lt.mp fun k => h.2 k j.2 : j.1 ≤ a).eq_or_lt with e | l
  · exact .inl (Subtype.ext e)
  · exact .inr ⟨⟨j.1, l⟩, rfl⟩

/-- `seed_elements` for the step from a to s. -/
theorem next_seed {a s : W} (h : a ⋖ s) (p) : SIter.mem hE H (Iio s) p (SIter.pt hE H ⟨a, h.lt⟩) ↔
    ∃ q, SIter.mem hE H (Iio a) q (SIter.kap hE H (Iio a)) ∧ mp hE H h.le q = p :=
  seed_elements hE H (incl_mono h.le) (l := ⟨a, h.lt⟩) (fun i => i.2) (next_cov h) p

/-- **The elements below κ_a get no new elements.** -/
theorem low_fix (b : W) : ∀ {a : W} (h : a ≤ b) (q), SIter.mem hE H (Iio a) q (SIter.kap hE H (Iio a)) → ∀ y, SIter.mem hE H (Iio b) y (mp hE H h q) →
    ∃ q', mp hE H h q' = y := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
  intro a h q hq y hy
  rcases h.eq_or_lt with rfl | l
  · exact ⟨y, mp_refl hE H y⟩
  by_cases sc : ∃ d, d ⋖ b
  · obtain ⟨d, k⟩ := sc
    have ad : a ≤ d := not_lt.mp fun x => k.2 x l
    have hq' : SIter.mem hE H (Iio d) (mp hE H ad q) (SIter.kap hE H (Iio d)) := (map_mem hE H (incl_mono ad) q (SIter.kap hE H (Iio a))).mpr hq
    rw [← mp_trans hE H ad k.le] at hy
    obtain ⟨p, -, rfl⟩ := (next_seed hE H k y).mp (pt_trans hE H hy ((next_seed hE H k _).mpr ⟨_, hq', rfl⟩))
    obtain ⟨p', rfl⟩ := ih d k.lt ad q hq p ((map_mem hE H (incl_mono k.le) _ _).mp hy)
    exact ⟨p', (mp_trans hE H ad k.le p').symm⟩
  · obtain ⟨d, k, x, rfl⟩ := (siter_isIter hE H W).lim_onto b (not_isMin_iff.mpr ⟨a, l⟩) (fun d k => sc ⟨d, k⟩) y
    let e := max a d
    have he : e < b := max_lt l k
    have hy : SIter.mem hE H (Iio b) (mp hE H k.le x) (mp hE H h q) := hy
    rw [← mp_trans hE H (le_max_right a d) he.le, ← mp_trans hE H (le_max_left a d) he.le] at hy
    obtain ⟨p, hp⟩ := ih e he (le_max_left a d) q hq _ ((map_mem hE H (incl_mono he.le) _ _).mp hy)
    refine ⟨p, ?_⟩
    change _ = mp hE H k.le x
    rw [← mp_trans hE H (le_max_right a d) he.le, ← hp, mp_trans]

variable [wf : ∀ a : W, WellFoundedLT (OI hE H (Iio a))]

/-- **The part below κ_a of an element of M_b is in M_a.** -/
theorem low_trace (b : W) : ∀ {a : W} (h : a ≤ b) (y), ∃ u, ∀ q, SIter.mem hE H (Iio a) q (SIter.kap hE H (Iio a)) →
    (SIter.mem hE H (Iio a) q u ↔ SIter.mem hE H (Iio b) (mp hE H h q) y) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
  intro a h y
  rcases h.eq_or_lt with rfl | l
  · exact ⟨y, fun q _ => by rw [mp_refl]⟩
  by_cases sc : ∃ d, d ⋖ b
  · obtain ⟨d, k⟩ := sc
    have ad : a ≤ d := not_lt.mp fun x => k.2 x l
    have lt : ∀ i : Iio d, (⟨i.1, i.2.trans k.lt⟩ : Iio b) < ⟨d, k.lt⟩ := fun i => i.2
    obtain ⟨ev, k1, k2⟩ := siter_succ hE H (incl_mono k.le) (l := ⟨d, k.lt⟩) lt (next_cov k)
    obtain ⟨f, rfl⟩ := k1.onto y
    obtain ⟨u', hu'⟩ := trace_stage hE H f.1
    obtain ⟨u, hu⟩ := ih d k.lt ad u'
    refine ⟨u, fun q hq => ?_⟩
    have hq' : SIter.mem hE H (Iio d) (mp hE H ad q) (SIter.kap hE H (Iio d)) := (map_mem hE H (incl_mono ad) q (SIter.kap hE H (Iio a))).mpr hq
    have fn : (siterS hE H (Iio b)).Fn (mp hE H k.le f.1) (SIter.kap hE H (Iio b)) :=
      (map_bd hE H (incl_mono k.le) bd_fn ![f.1, SIter.kap hE H (Iio d)]).mpr f.2
    obtain ⟨w, -, hw⟩ := fn.1 (SIter.pt hE H ⟨d, k.lt⟩) (pt_kap hE H _)
    have k3 := last_bd hE H (incl_mono k.le) (l := ⟨d, k.lt⟩) lt (n := 2) bd_at ![f.1, mp hE H ad q]
    refine (hu q hq).trans ((hu' _ hq').trans (k3.symm.trans ?_))
    rw [← mp_trans hE H ad k.le]
    constructor
    · rintro ⟨z, h1, h2⟩
      have : z = ev f := (hw z h1).trans (hw _ (k2 f)).symm
      exact this ▸ h2
    · exact fun h => ⟨ev f, k2 f, h⟩
  · obtain ⟨d, k, x, rfl⟩ := (siter_isIter hE H W).lim_onto b (not_isMin_iff.mpr ⟨a, l⟩) (fun d k => sc ⟨d, k⟩) y
    let e := max a d
    have he : e < b := max_lt l k
    obtain ⟨u, hu⟩ := ih e he (le_max_left a d) (mp hE H (le_max_right a d) x)
    refine ⟨u, fun q hq => (hu q hq).trans ?_⟩
    change _ ↔ SIter.mem hE H (Iio b) _ (mp hE H k.le x)
    rw [← mp_trans hE H (le_max_right a d) he.le, ← mp_trans hE H (le_max_left a d) he.le]
    exact (map_mem hE H (incl_mono he.le) _ _).symm

/-! ### The maps between the levels -/

/-- δ_a, κ_a and V_a. -/
noncomputable abbrev dl (a : W) : Ordinal.{u} := typeLT (OI hE H (Iio a))
noncomputable abbrev kp (a : W) : Ordinal.{u} := place (cI hE H (Iio a))
noncomputable abbrev vv (a : W) : Set ZFSet.{u} := VI hE H (Iio a)

/-- **The map N_a → N_b.** -/
noncomputable def pi {a b : W} (h : a ≤ b) (x : Lev (vv hE H a) (dl hE H a)) : Lev (vv hE H b) (dl hE H b) :=
  (col hE H (Iio b)).e (mp hE H h ((col hE H (Iio a)).e.symm x))

theorem pi_col {a b : W} (h : a ≤ b) (x : SIter hE H (Iio a)) : pi hE H h ((col hE H (Iio a)).e x) = (col hE H (Iio b)).e (mp hE H h x) :=
  congrArg (fun y => (col hE H (Iio b)).e (mp hE H h y)) ((col hE H (Iio a)).e.symm_apply_apply x)
theorem exists_col {a : W} (x : Lev (vv hE H a) (dl hE H a)) : ∃ p, (col hE H (Iio a)).e p = x := (col hE H (Iio a)).e.surjective x

theorem pi_refl {a : W} (x) : pi hE H (le_refl a) x = x := by
  obtain ⟨x, rfl⟩ := exists_col hE H x; rw [pi_col, mp_refl]
theorem pi_trans {a b d : W} (h : a ≤ b) (k : b ≤ d) (x) : pi hE H k (pi hE H h x) = pi hE H (h.trans k) x := by
  obtain ⟨x, rfl⟩ := exists_col hE H x; rw [pi_col, pi_col, pi_col, mp_trans]

/-- **Bounded formulas.** -/
theorem pi_sat {a b : W} (h : a ≤ b) {n : ℕ} (φ : Fm n) (x : Fin n → Lev (vv hE H a) (dl hE H a)) :
    φ.Sat (levZ (vv hE H b) (dl hE H b)) (fun i => pi hE H h (x i)) ↔ φ.Sat (levZ (vv hE H a) (dl hE H a)) x := by
  choose y hy using fun i => exists_col hE H (x i)
  obtain rfl : (fun i => (col hE H (Iio a)).e (y i)) = x := funext hy
  simp only [pi_col]
  exact ((col hE H (Iio b)).sat φ _).symm.trans ((map_sat hE H (incl_mono h) φ y).trans ((col hE H (Iio a)).sat φ y))

theorem pi_mem {a b : W} (h : a ≤ b) (x y) : (pi hE H h x).1 ∈ (pi hE H h y).1 ↔ x.1 ∈ y.1 := pi_sat hE H h (.mem 0 1 : Fm 2) ![x, y]
theorem pi_big {a b : W} (h : a ≤ b) (x) : (pi hE H h x).1 ∈ vv hE H b ↔ x.1 ∈ vv hE H a := pi_sat hE H h (.big 0 : Fm 1) ![x]
theorem pi_inj {a b : W} (h : a ≤ b) : Function.Injective (pi hE H h) := fun x y e => (pi_sat hE H h (.eq 0 1 : Fm 2) ![x, y]).mp e

/-- **∃y φ for a bounded φ.** -/
theorem pi_sigma {a b : W} (h : a ≤ b) {n : ℕ} (φ : Fm (n+1)) (x : Fin n → Lev (vv hE H a) (dl hE H a)) :
    (∃ y, φ.Sat (levZ (vv hE H b) (dl hE H b)) (Fin.snoc (fun i => pi hE H h (x i)) y : Fin (n+1) → Lev (vv hE H b) (dl hE H b))) ↔
      ∃ y, φ.Sat (levZ (vv hE H a) (dl hE H a)) (Fin.snoc x y : Fin (n+1) → Lev (vv hE H a) (dl hE H a)) := by
  choose y hy using fun i => exists_col hE H (x i)
  obtain rfl : (fun i => (col hE H (Iio a)).e (y i)) = x := funext hy
  have key (d : W) (z : Fin n → SIter hE H (Iio d)) : (∃ y, φ.Sat (levZ (vv hE H d) (dl hE H d)) (Fin.snoc (fun i => (col hE H (Iio d)).e (z i)) y :
      Fin (n+1) → Lev (vv hE H d) (dl hE H d))) ↔ ∃ y, φ.Sat (siterS hE H (Iio d)) (Fin.snoc z y : Fin (n+1) → SIter hE H (Iio d)) := by
    refine ((col hE H (Iio d)).ex_iff fun y => ((col hE H (Iio d)).sat φ _).trans (iff_of_eq (congrArg (φ.Sat _) ?_))).symm
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Function.comp_apply, Fin.snoc_last]
    · simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [pi_col]
  exact (key b _).trans ((map_sigma hE H (incl_mono h) φ y).trans (key a y).symm)

/-- κ_a as an element of N_a. -/
noncomputable abbrev kl (a : W) : Lev (vv hE H a) (dl hE H a) := ⟨(kp hE H a).toZFSet, lev_kap (ampI hE H (Iio a))⟩

theorem col_k (a : W) : (col hE H (Iio a)).e (SIter.kap hE H (Iio a)) = kl hE H a := col_kap hE H (Iio a)
theorem mem_k {a : W} (x : SIter hE H (Iio a)) : ((col hE H (Iio a)).e x).1 ∈ (kp hE H a).toZFSet ↔ SIter.mem hE H (Iio a) x (SIter.kap hE H (Iio a)) :=
  (((col hE H (Iio a)).mem x _).trans (iff_of_eq (congrArg (fun y : Lev (vv hE H a) (dl hE H a) => ((col hE H (Iio a)).e x).1 ∈ y.1) (col_k hE H a)))).symm

/-- **κ_a goes to κ_b.** -/
theorem pi_kap {a b : W} (h : a ≤ b) : pi hE H h (kl hE H a) = kl hE H b := by
  rw [← col_k, pi_col, ← col_k]; rfl

/-- An element of an element of N_a is in N_a. -/
theorem el_col {a : W} {x : SIter hE H (Iio a)} {z : ZFSet.{u}} (h : z ∈ ((col hE H (Iio a)).e x).1) :
    ∃ y, ((col hE H (Iio a)).e y).1 = z ∧ SIter.mem hE H (Iio a) y x := by
  obtain ⟨y, hy⟩ := exists_col hE H ⟨z, lev_transitive _ _ ((col hE H (Iio a)).e x).2 _ h⟩
  have e : ((col hE H (Iio a)).e y).1 = z := congrArg Subtype.val hy
  exact ⟨y, e, ((col hE H (Iio a)).mem y x).mpr (by change ((col hE H (Iio a)).e y).1 ∈ _; rw [e]; exact h)⟩

theorem col_fix {a b : W} (h : a ≤ b) (z : ZFSet.{u}) : ∀ q, ((col hE H (Iio a)).e q).1 = z → SIter.mem hE H (Iio a) q (SIter.kap hE H (Iio a)) →
    ((col hE H (Iio b)).e (mp hE H h q)).1 = z := by
  induction z using ZFSet.inductionOn with
  | _ z ih =>
  rintro q rfl hq
  ext w
  constructor
  · intro hw
    obtain ⟨y, rfl, hy⟩ := el_col hE H hw
    obtain ⟨p, rfl⟩ := low_fix hE H b h q hq y hy
    have hp := (map_mem hE H (incl_mono h) p q).mp hy
    have hp' : ((col hE H (Iio a)).e p).1 ∈ ((col hE H (Iio a)).e q).1 := ((col hE H (Iio a)).mem p q).mp hp
    rw [ih _ hp' p rfl (kap_trans hE H hp hq)]; exact hp'
  · intro hw
    obtain ⟨p, rfl, hp⟩ := el_col hE H hw
    rw [← ih _ hw p rfl (kap_trans hE H hp hq)]
    exact ((col hE H (Iio b)).mem _ _).mp ((map_mem hE H (incl_mono h) p q).mpr hp)

/-- **The elements of κ_a do not move.** -/
theorem pi_fix {a b : W} (h : a ≤ b) (x : Lev (vv hE H a) (dl hE H a)) (hx : x.1 ∈ (kp hE H a).toZFSet) : (pi hE H h x).1 = x.1 := by
  obtain ⟨q, rfl⟩ := exists_col hE H x
  rw [pi_col]
  exact col_fix hE H h _ q rfl ((mem_k hE H q).mp hx)

/-- **The point of index a in M_b is κ_a.** -/
theorem pt_col {a b : W} (h : a < b) : ((col hE H (Iio b)).e (SIter.pt hE H ⟨a, h⟩)).1 = (kp hE H a).toZFSet := by
  obtain ⟨s, hs, sb⟩ := exists_next h
  have e : SIter.pt hE H (⟨a, h⟩ : Iio b) = mp hE H sb (SIter.pt hE H ⟨a, hs.lt⟩) := rfl
  have pk := pt_kap hE H (⟨a, hs.lt⟩ : Iio s)
  ext w
  constructor
  · intro hw
    obtain ⟨y, rfl, hy⟩ := el_col hE H hw
    rw [e] at hy
    obtain ⟨p, rfl⟩ := low_fix hE H b sb _ pk y hy
    obtain ⟨q, hq, rfl⟩ := (next_seed hE H hs p).mp ((map_mem hE H (incl_mono sb) p _).mp hy)
    rw [mp_trans, col_fix hE H h.le _ q rfl hq]
    exact (mem_k hE H q).mpr hq
  · intro hw
    have hw' : w ∈ ((col hE H (Iio a)).e (SIter.kap hE H (Iio a))).1 := by rw [col_k]; exact hw
    obtain ⟨q, rfl, hq⟩ := el_col hE H hw'
    rw [← col_fix hE H h.le _ q rfl hq, e, ← mp_trans hE H hs.le sb]
    exact ((col hE H (Iio b)).mem _ _).mp ((map_mem hE H (incl_mono sb) _ _).mpr ((next_seed hE H hs _).mpr ⟨q, hq, rfl⟩))

/-- **κ_a < κ_b.** -/
theorem kap_lt {a b : W} (h : a < b) : kp hE H a < kp hE H b := by
  have := (mem_k hE H _).mpr (pt_kap hE H (⟨a, h⟩ : Iio b))
  rw [pt_col hE H h] at this
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp this

/-- **κ_b is the limit of the κ_a for a limit b.** -/
theorem kap_lim {b : W} (mn : ¬ IsMin b) (sc : ∀ a, ¬ a ⋖ b) {o : Ordinal.{u}} (ho : o < kp hE H b) : ∃ a < b, o < kp hE H a := by
  have ho' : o.toZFSet ∈ ((col hE H (Iio b)).e (SIter.kap hE H (Iio b))).1 := by rw [col_k]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ho
  obtain ⟨y, ey, hy⟩ := el_col hE H ho'
  obtain ⟨a, l, q, rfl⟩ := (siter_isIter hE H W).lim_onto b mn sc y
  have hq : SIter.mem hE H (Iio a) q (SIter.kap hE H (Iio a)) := (map_mem hE H (incl_mono l.le) q (SIter.kap hE H (Iio a))).mp hy
  have e : ((col hE H (Iio a)).e q).1 = o.toZFSet := (col_fix hE H l.le _ q rfl hq).symm.trans ey
  exact ⟨a, l, Ordinal.toZFSet_mem_toZFSet_iff.mp (e ▸ (mem_k hE H q).mpr hq)⟩

/-- **The image of a subset of κ_a has the same part below κ_a.** -/
theorem pi_part {a b : W} (h : a ≤ b) (y : Lev (vv hE H a) (dl hE H a)) (hy : y.1 ⊆ (kp hE H a).toZFSet) : (pi hE H h y).1 ∩ (kp hE H a).toZFSet = y.1 := by
  ext z
  rw [ZFSet.mem_inter]
  have key (z : Lev (vv hE H a) (dl hE H a)) (hz : z.1 ∈ (kp hE H a).toZFSet) : z.1 ∈ (pi hE H h y).1 ↔ z.1 ∈ y.1 := by
    rw [← pi_mem hE H h z y, pi_fix hE H h z hz]
  constructor
  · rintro ⟨h1, h2⟩; exact (key ⟨z, lev_transitive _ _ (kl hE H a).2 _ h2⟩ h2).mp h1
  · intro h1; exact ⟨(key ⟨z, lev_transitive _ _ (kl hE H a).2 _ (hy h1)⟩ (hy h1)).mpr h1, hy h1⟩

/-- **N_a and N_b have the same subsets of κ_a.** -/
theorem sub_iff {a b : W} (h : a ≤ b) {y : ZFSet.{u}} (hy : y ⊆ (kp hE H a).toZFSet) : y ∈ Lev (vv hE H a) (dl hE H a) ↔ y ∈ Lev (vv hE H b) (dl hE H b) := by
  rcases h.eq_or_lt with rfl | l
  · exact Iff.rfl
  constructor
  · intro h1
    have e := pi_part hE H h ⟨y, h1⟩ hy
    have k : (kp hE H a).toZFSet ∈ Lev (vv hE H b) (dl hE H b) := (ord_mem _ _).mpr ((kap_lt hE H l).trans (typein_lt_type _ _))
    rw [← show _ = y from e]
    exact lev_inter (ampI hE H (Iio b)) (cI hE H (Iio b)) (pi hE H h _).2 k
  · intro h1
    obtain ⟨p, hp⟩ := exists_col hE H (⟨y, h1⟩ : Lev (vv hE H b) (dl hE H b))
    obtain ⟨u, hu⟩ := low_trace hE H b h p
    have : y = ((col hE H (Iio a)).e u).1 ∩ (kp hE H a).toZFSet := by
      have key (q) (hq : SIter.mem hE H (Iio a) q (SIter.kap hE H (Iio a))) : ((col hE H (Iio a)).e q).1 ∈ ((col hE H (Iio a)).e u).1 ↔ ((col hE H (Iio a)).e q).1 ∈ y := by
        refine ((col hE H (Iio a)).mem q u).symm.trans ((hu q hq).trans (((col hE H (Iio b)).mem _ p).trans ?_))
        change ((col hE H (Iio b)).e (mp hE H h q)).1 ∈ ((col hE H (Iio b)).e p).1 ↔ _
        rw [col_fix hE H h _ q rfl hq, hp]
      ext z
      rw [ZFSet.mem_inter]
      constructor
      · intro hz
        obtain ⟨q, rfl, hq⟩ := el_col hE H (x := SIter.kap hE H (Iio a)) (by rw [col_k]; exact hy hz)
        exact ⟨(key q hq).mpr hz, hy hz⟩
      · rintro ⟨h2, h3⟩
        obtain ⟨q, rfl, hq⟩ := el_col hE H (x := SIter.kap hE H (Iio a)) (by rw [col_k]; exact h3)
        exact (key q hq).mp h2
    rw [this]
    exact lev_inter (ampI hE H (Iio a)) (cI hE H (Iio a)) ((col hE H (Iio a)).e u).2 (kl hE H a).2

/-- **The predicate, read off at κ_a.** -/
theorem pred_iff {a b : W} (h : a < b) (y : Lev (vv hE H a) (dl hE H a)) :
    y.1 ∈ vv hE H a ↔ y.1 ⊆ (kp hE H a).toZFSet ∧ (kp hE H a).toZFSet ∈ (pi hE H h.le y).1 := by
  obtain ⟨p, rfl⟩ := exists_col hE H y
  obtain ⟨s, hs, sb⟩ := exists_next h
  have lt : ∀ i : Iio a, (⟨i.1, i.2.trans hs.lt⟩ : Iio s) < ⟨a, hs.lt⟩ := fun i => i.2
  have k := last_bd hE H (incl_mono hs.le) (l := ⟨a, hs.lt⟩) lt (n := 1) (Q := fun S x => S.E (x 1) (x 0)) (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩) ![p]
  have k1 : (kp hE H a).toZFSet ∈ (pi hE H h.le ((col hE H (Iio a)).e p)).1 ↔ SIter.mem hE H (Iio s) (SIter.pt hE H ⟨a, hs.lt⟩) (mp hE H hs.le p) := by
    rw [pi_col, ← pt_col hE H h, ← mp_trans hE H hs.le sb]
    exact ((col hE H (Iio b)).mem _ _).symm.trans (map_mem hE H (incl_mono sb) (SIter.pt hE H ⟨a, hs.lt⟩) _)
  have k2 : (∀ x, SIter.mem hE H (Iio a) x p → SIter.mem hE H (Iio a) x (SIter.kap hE H (Iio a))) ↔ ((col hE H (Iio a)).e p).1 ⊆ (kp hE H a).toZFSet := by
    constructor
    · intro h1 z hz
      obtain ⟨x, rfl, hx⟩ := el_col hE H hz
      exact (mem_k hE H x).mpr (h1 x hx)
    · exact fun h1 x hx => (mem_k hE H x).mp (h1 (((col hE H (Iio a)).mem x p).mp hx))
  rw [k1, ← k2]
  refine ((col hE H (Iio a)).big p).symm.trans ?_
  constructor
  · intro h
    exact ⟨fun x hx => big_sub hE H h hx, k.mpr ⟨p, fun x => ⟨fun hx => ⟨big_sub hE H h hx, hx⟩, fun hx => hx.2⟩, h⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, hu'⟩ := k.mp h2
    have : u = p := s_ext hE H fun x => (hu x).trans ⟨fun hx => hx.2, fun hx => ⟨h1 x hx, hx⟩⟩
    exact this ▸ hu'

/-- **No set is large for two stages.** -/
theorem pred_disj {a b : W} (h : a < b) : Disjoint (vv hE H a) (vv hE H b) := by
  refine Set.disjoint_left.mpr fun y h1 h2 => ?_
  have Hb := norI hE H (Iio b)
  have h3 : y ⊆ (kp hE H a).toZFSet := stV_sub _ _ _ y h1
  have ya : y ∈ Lev (vv hE H a) (dl hE H a) := stV_lev hE H (Iio a) h1
  have t := Hb.tail _ (kap_lt hE H h)
  have yb : y ∈ Lev (vv hE H b) (dl hE H b) := (sub_iff hE H h.le h3).mp ya
  have tb := stV_lev hE H (Iio b) t
  have i := Hb.inter _ yb _ tb h2 t
  refine Hb.empty ((congrArg (· ∈ vv hE H b) ?_).mp i)
  refine (ZFSet.eq_empty _).mpr fun z hz => ?_
  rw [ZFSet.mem_inter, ZFSet.mem_sep] at hz
  exact ZFSet.mem_asymm (h3 hz.1) hz.2.2

end Maps
end Stg
end LogicUnity.CrossRepo.MainCoitPart
