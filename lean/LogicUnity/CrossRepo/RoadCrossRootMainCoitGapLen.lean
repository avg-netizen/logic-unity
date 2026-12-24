import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapMain
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbUnif
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapLevel

/-!
# The exact length κ⁺ of L[V]

* `long_plus`: μ = `plus V κ` is a limit of the ordinals in `fixC κ`; so it is ample (ω^μ = μ).
* `wf_cut`: **if the iterates of L_D[W] along well-orders are well-founded, then those of L_d[W], d ≤ D, are too.** L_d[W] is not an elementary part of L_D[W]; only this is used: the functions in L_d[W] are in L_D[W], and what is large for L_d[W] is large for L_D[W].
* `gap_exact`: **if μ has cofinality ω, then there is a small level at κ of length exactly μ that disagrees with U.**
* `cut_exact`: for any μ, a small level of some length ≥ μ that disagrees with U gives one of length μ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (Sp fam SmL sp_elm sp_card)
open Dis Mix Bnd
open Mny (kap_lim om_kap exists_big)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Gap

/-! ### μ is ample -/

section Long
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (H : Topd V κ) (hc : Closed κ)
include H hc

/-- `nx_col` for a long δ: the level is long too. -/
theorem nx_long {δ : Ordinal.{u}} (l : LongC κ δ) (κδ : κ < δ) (x : Lev V δ) : ∃ d, LongC κ d ∧ κ < d ∧ Order.IsSuccLimit d ∧ (∃ x' : Lev V d, ∀ y ∈ Lev V d, ∃ q : Lev V d, q.1 ∈ Lev V κ ∧ y ∈ dfS ![x', q]) ∧
    ∀ Y, Trans' Y → Y ⊆ Nx κ x → Y ⊆ Lev V d := by
  have hδ := l.ample
  have Lκ : Order.IsSuccLimit κ := hc.limit
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  have E := nx_elm hδ κδ H Lκ x
  have low : Lev V κ ⊆ Nx κ x := fun y hy => ⟨⟨y, lev_mono κδ.le hy⟩, hy, dfS_self _ 1⟩
  have m0 : (∅ : ZFSet.{u}) ∈ Lev V κ := by simpa using (ord_mem (V := V) κ 0).mpr Lκ.bot_lt
  have xX : x.1 ∈ Nx κ x := ⟨⟨∅, lev_mono κδ.le m0⟩, m0, dfS_self _ 0⟩
  have kX : ∀ a ≤ κ, a.toZFSet ∈ Nx κ x := fun a ha => by
    rcases ha.eq_or_lt with rfl | l
    · exact ⟨⟨∅, lev_mono κδ.le m0⟩, m0, dfK_kap hδ κδ H _⟩
    · exact low ((ord_mem _ _).mpr l)
  obtain ⟨d, dδ, κd, Ld, main, i, hi, sub, fix⟩ := condensation (E.sub1 (lev_transitive (V := V) δ)) H.sub kX hδ κδ
  have fix' (Y) (t : Trans' Y) (s : Y ⊆ Nx κ x) : Y ⊆ Lev V d := fun y hy => by
    have := fix Y t s ⟨y, s hy⟩ hy
    rw [← show _ = y from this]; exact (i.e ⟨y, s hy⟩).2
  obtain ⟨sX, E⟩ := E
  -- the inverse of the collapse is elementary
  let J : Lev V d → Lev V δ := fun z => ⟨(i.e.symm z).1, sX (i.e.symm z).2⟩
  have hJ : EMap V d V δ J := fun n φ z => by
    refine Iff.trans ?_ (E n φ fun j => i.e.symm (z j))
    have := tr_equiv (E := fun a b : Nx κ x => a.1 ∈ b.1) (P := fun a : Nx κ x => a.1 ∈ V) (E' := fun a b : Lev V d => a.1 ∈ b.1) (P' := fun a : Lev V d => a.1 ∈ V) i.e i.mem i.big n φ (fun j => i.e.symm (z j))
    refine Iff.trans (iff_of_eq (congrArg _ ?_)) this.symm
    funext j; exact (i.e.apply_symm_apply _).symm
  have ek : (J ⟨κ.toZFSet, (ord_mem _ _).mpr κd⟩).1 = κ.toZFSet := by
    have : i.e.symm ⟨κ.toZFSet, (ord_mem _ _).mpr κd⟩ = ⟨κ.toZFSet, kX κ le_rfl⟩ := (Equiv.symm_apply_eq _).mpr (Subtype.ext (sub ⟨_, kX κ le_rfl⟩ fun _ h => h).symm)
    change (i.e.symm _).1 = _
    rw [this]
  refine ⟨d, hJ.long Ld L H.sub κd ek l, κd, Ld, ⟨i.e ⟨x.1, xX⟩, fun y hy => ?_⟩, fix'⟩
  let y0 := i.e.symm ⟨y, hy⟩
  have ey : i.e y0 = ⟨y, hy⟩ := i.e.apply_symm_apply _
  obtain ⟨q, hq, hy0, φ, k⟩ := y0.2
  have eq : (i.e ⟨q.1, low hq⟩).1 = q.1 := fix _ (lev_transitive κ) low ⟨q.1, low hq⟩ hq
  refine ⟨i.e ⟨q.1, low hq⟩, by rw [eq]; exact hq, hy, φ, fun z => ?_⟩
  have h1 := hJ 3 φ (Fin.snoc ![i.e ⟨x.1, xX⟩, i.e ⟨q.1, low hq⟩] z)
  have e2 : (fun j => J ((Fin.snoc ![i.e ⟨x.1, xX⟩, i.e ⟨q.1, low hq⟩] z : Fin 3 → Lev V d) j)) = (Fin.snoc ![x, q] (J z) : Fin 3 → Lev V δ) := by
    funext j; refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · fin_cases j
      · exact Subtype.ext (congrArg (fun t : Nx κ x => t.1) (i.e.symm_apply_apply ⟨x.1, xX⟩))
      · exact Subtype.ext (congrArg (fun t : Nx κ x => t.1) (i.e.symm_apply_apply ⟨q.1, low hq⟩))
  rw [e2] at h1
  refine h1.trans ((k _).trans ⟨fun e => ?_, ?_⟩)
  · have : i.e.symm z = y0 := Subtype.ext (congrArg (fun t : Lev V δ => t.1) e)
    rw [← ey, ← this, Equiv.apply_symm_apply]
  · rintro rfl; rfl

/-- The parts of `exists_onto` for a long level. -/
theorem exists_long {e : Ordinal.{u}} (he : e < plus V κ) : ∃ d, e < d ∧ d < plus V κ ∧ LongC κ d := by
  obtain ⟨E', f, hf, f1, f2⟩ := onto_iff.mpr he
  obtain ⟨ν, ν0, νs, l1, l2, l3, -⟩ := exists_big κ E' e 0
  generalize hδ' : ν.ord = δ at l1 l2 l3
  have lδ : LongC κ δ := hδ' ▸ long_card ν0 νs (hδ'.symm ▸ l1)
  have hδ := lδ.ample
  have κδ : κ < δ := l1
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  have Lκ : Order.IsSuccLimit κ := hc.limit
  let x : ZFSet.{u} := ∅
  have m0 : (∅ : ZFSet.{u}) ∈ Lev V κ := by simpa using (ord_mem (V := V) κ 0).mpr Lκ.bot_lt
  let x0 : Lev V δ := ⟨x, lev_mono κδ.le m0⟩
  let f0 : Lev V δ := ⟨f, lev_mono l2.le hf⟩
  let e0 : Lev V δ := ⟨e.toZFSet, (ord_mem _ _).mpr l3⟩
  let fe : Lev V δ := ⟨ZFSet.pair f e.toZFSet, pair_lim L f0.2 e0.2⟩
  let X : Lev V δ := ⟨ZFSet.pair x (ZFSet.pair f e.toZFSet), pair_lim L x0.2 fe.2⟩
  obtain ⟨d, ld, κd, Ld, ⟨x', names⟩, fix⟩ := nx_long H hc lδ κδ X
  let o : Lev V δ := ⟨∅, lev_mono κδ.le m0⟩
  -- the members of the parameter
  have dx (q : Lev V δ) : x ∈ dfS ![X, q] := by
    obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => (v 0).1 = ZFSet.pair (v 2).1 t.1) (UF.pair 0 2 3)
    refine ⟨x0.2, φ, fun z => (h V δ L _).symm.trans ⟨fun ⟨t, e⟩ => Subtype.ext (ZFSet.pair_injective e).1.symm, ?_⟩⟩
    rintro rfl; exact ⟨fe, rfl⟩
  have dfe (q : Lev V δ) : fe.1 ∈ dfS ![X, q] := by
    obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => (v 0).1 = ZFSet.pair t.1 (v 2).1) (UF.pair 0 3 2)
    refine ⟨fe.2, φ, fun z => (h V δ L _).symm.trans ⟨fun ⟨t, e⟩ => Subtype.ext (ZFSet.pair_injective e).2.symm, ?_⟩⟩
    rintro rfl; exact ⟨x0, rfl⟩
  have de (q : Lev V δ) : e.toZFSet ∈ dfS ![X, q] := by
    refine dfS_trans L (v := ![fe, q]) (Fin.forall_fin_two.mpr ⟨dfe q, dfS_self _ 1⟩) ?_
    obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => (v 0).1 = ZFSet.pair t.1 (v 2).1) (UF.pair 0 3 2)
    refine ⟨e0.2, φ, fun z => (h V δ L _).symm.trans ⟨fun ⟨t, e⟩ => Subtype.ext (ZFSet.pair_injective e).2.symm, ?_⟩⟩
    rintro rfl; exact ⟨f0, rfl⟩
  have da (q : Lev V δ) {z : ZFSet.{u}} (hz : z ∈ Lev V δ) (k : ZFSet.pair q.1 z ∈ f) : z ∈ dfS ![X, q] := by
    refine dfS_trans L (v := ![fe, q]) (Fin.forall_fin_two.mpr ⟨dfe q, dfS_self _ 1⟩) ?_
    obtain ⟨φ, h⟩ := UF.ex.{u} (n := 3) (Q := fun V δ v (t : Lev V δ) => ∃ s : Lev V δ, (v 0).1 = ZFSet.pair t.1 s.1 ∧ ZFSet.pair (v 1).1 (v 2).1 ∈ t.1)
      (UF.ex (n := 4) (Q := fun V δ v (s : Lev V δ) => (v 0).1 = ZFSet.pair (v 3).1 s.1 ∧ ZFSet.pair (v 1).1 (v 2).1 ∈ (v 3).1) ((UF.pair 0 3 4).and (UF.at 3 1 2)))
    refine ⟨hz, φ, fun z' => (h V δ L _).symm.trans ⟨fun ⟨t, s, e, k'⟩ => ?_, ?_⟩⟩
    · have ef : f = t.1 := (ZFSet.pair_injective e).1
      exact Subtype.ext (f1 _ _ _ (by rw [ef]; exact k') k)
    · rintro rfl; exact ⟨f0, e0, rfl, k⟩
  have ed : e < d := by
    have s : {z : ZFSet.{u} | ∃ a ≤ e, z = a.toZFSet} ⊆ Nx κ X := by
      rintro _ ⟨a, ha, rfl⟩
      rcases ha.eq_or_lt with rfl | l
      · exact ⟨o, m0, de o⟩
      · obtain ⟨b, hb, k⟩ := f2 _ ⟨a, l, rfl⟩
        have mb : b.toZFSet ∈ Lev V κ := (ord_mem _ _).mpr hb
        exact ⟨⟨_, lev_mono κδ.le mb⟩, mb, da _ (lev_transitive (V := V) δ _ e0.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) k⟩
    have := fix _ (by
      rintro _ ⟨a, ha, rfl⟩ z hz
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact ⟨b, hb.le.trans ha, rfl⟩) s ⟨e, le_rfl, rfl⟩
    exact (ord_mem _ _).mp this
  have on := onto_col H.sub hc Ld κd x' names
  exact ⟨d, ed, onto_iff.mp (on.mono (od_lev V d)), ld⟩

/-- **μ is a limit of members of `fixC κ`**, so ample. -/
theorem long_plus : LongC κ (plus V κ) := fun x hx => by
  obtain ⟨d, h1, h2, h3⟩ := exists_long H hc hx
  obtain ⟨e, he, h4, h5⟩ := h3 x h1
  exact ⟨e, he, h4, h5.trans h2⟩

end Long

/-! ### Shorter levels -/

section Cut
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {W : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt W (place c) (typeLT A))
variable {A' : Type u} [LinearOrder A'] [WellFoundedLT A'] {c' : A'} (hE' : Ample (typeLT A')) (H' : NormalAt W (place c') (typeLT A'))
variable (le : typeLT A' ≤ typeLT A) (ec : place c' = place c) (τ : Iio c → Iio c') (hτ : ∀ x, place (τ x).1 = place x.1)
include le ec hτ

/-- What is large for the shorter level is large for the longer one. -/
theorem d_up {P : Set (Iio c')} (h : P ∈ (inn hE' H').D) : {x | τ x ∈ P} ∈ (inn hE H).D := by
  obtain ⟨Y, h1, h2⟩ := (d_iff hE' H' (P := P) (Q := fun z => ∃ x ∈ P, z.1 = (zp W x).1) fun x => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, e⟩ => by
    have : x = y := Subtype.ext (place_inj (Ordinal.toZFSet_injective e))
    exact this ▸ hy⟩).mp h
  refine (d_iff hE H (P := {x | τ x ∈ P}) (Q := fun z => ∃ x : Iio c, τ x ∈ P ∧ z.1 = (zp W x).1) fun x => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, e⟩ => by
    have : x = y := Subtype.ext (place_inj (Ordinal.toZFSet_injective e))
    exact this ▸ hy⟩).mpr ⟨⟨Y.1, lev_mono le Y.2⟩, h1, fun z hz => ?_⟩
  obtain ⟨x, hx, e⟩ := h2 ⟨z.1, lev_transitive _ _ Y.2 _ hz⟩ hz
  obtain ⟨x', hx'⟩ := below (c := c) (o := place x.1) (ec ▸ place_lt.mpr x.2)
  have : τ x' = x := Subtype.ext (place_inj ((hτ x').trans hx'))
  exact ⟨x', this ▸ hx, e.trans (congrArg Ordinal.toZFSet hx'.symm)⟩

omit le ec hτ in
theorem itD_mono {Ω : Type u} [LinearOrder Ω] (M : Measured Ω) : ∀ {n : ℕ} {R S : Set (Fin n → Ω)}, R ⊆ S → itD M n R → itD M n S
  | 0, _, _, s, h => s h
  | n+1, R, S, s, h => by
    have k : {t : Fin n → Ω | {x | sn t x ∈ R} ∈ M.D} ⊆ {t | {x | sn t x ∈ S} ∈ M.D} := fun _ hx => Filter.mem_of_superset hx fun _ hy => s hy
    exact itD_mono (n := n) M k h

theorem itD_up : ∀ {n : ℕ} {R : Set (Fin n → Iio c')}, itD (inn hE' H') n R → itD (inn hE H) n {t | τ ∘ t ∈ R}
  | 0, R, h => by
    change Fin.elim0 ∈ R at h
    change τ ∘ Fin.elim0 ∈ R
    rwa [Subsingleton.elim (τ ∘ Fin.elim0) Fin.elim0]
  | n+1, R, h => by
    have k := itD_up (n := n) (R := {s | {x | sn s x ∈ R} ∈ (inn hE' H').D}) h
    refine itD_mono (n := n) (S := {t | {x | τ ∘ sn t x ∈ R} ∈ (inn hE H).D}) _ (fun t ht => ?_) k
    refine Filter.mem_of_superset (d_up hE H hE' H' le ec τ hτ ht) fun x hx => ?_
    change τ ∘ sn t x ∈ R
    have : τ ∘ sn t x = sn (τ ∘ t) (τ x) := funext fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [sn]
    rw [this]; exact hx

/-- A function in the shorter level is in the longer one. -/
theorem sfun_up {n : ℕ} {f : (Fin n → Iio c') → ZFSet.{u}} (h : SFun W f) : SFun W fun t : Fin n → Iio c => f (τ ∘ t) := by
  obtain ⟨y, hy, k⟩ := h
  refine ⟨y, lev_mono le hy, fun z => (k z).trans ⟨fun ⟨s, e⟩ => ?_, fun ⟨t, e⟩ => ⟨τ ∘ t, e.trans ?_⟩⟩⟩
  · choose t ht using fun i => below (c := c) (o := place (s i).1) (ec ▸ place_lt.mpr (s i).2)
    have es : τ ∘ t = s := funext fun i => Subtype.ext (place_inj ((hτ _).trans (ht i)))
    refine ⟨t, e.trans ?_⟩
    change _ = ZFSet.pair (otup (pl c t)) (f (τ ∘ t))
    rw [es, show pl c t = pl c' s from funext ht]
  · rw [show pl c' (τ ∘ t) = pl c t from funext fun i => hτ (t i)]

/-- **Descending chains go up.** -/
theorem wf_up (I : Type u) [LinearOrder I] (wf : WellFounded (SIter.mem hE H I)) : WellFounded (SIter.mem hE' H' I) := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨g, hg⟩ => ?_⟩
  choose F hF using fun i => Quotient.exists_rep (g i)
  let G (i : ℕ) : SName c W I := ⟨fun s => (F i).1 (τ ∘ s), by
    obtain ⟨n, f, a, hf, e⟩ := (F i).2
    exact ⟨n, fun t => f (τ ∘ t), a, sfun_up le ec τ hτ hf, funext fun s => by rw [e]; rfl⟩⟩
  refine (wellFounded_iff_isEmpty_descending_chain.mp wf).false ⟨fun i => SIter.cl hE H (G i), fun i => ?_⟩
  have h1 : Lg hE' H' I {s | (F (i+1)).1 s ∈ (F i).1 s} := by
    have : SIter.mem hE' H' I (g (i+1)) (g i) := hg i
    rw [← hF, ← hF] at this; exact this
  change Lg hE H I {s | (F (i+1)).1 (τ ∘ s) ∈ (F i).1 (τ ∘ s)}
  let K : Fin 2 → SName c' W I := ![F (i+1), F i]
  choose n f a _ e using fun j => (K j).2
  obtain ⟨N, b, ρ, hb, k⟩ := increasing_common a
  have e0 (s : I → Iio c') : (F (i+1)).1 s = f 0 ((s ∘ b) ∘ ρ 0) := by
    have := congrFun (e 0) s
    rw [k 0] at this; exact this
  have e1 (s : I → Iio c') : (F i).1 s = f 1 ((s ∘ b) ∘ ρ 1) := by
    have := congrFun (e 1) s
    rw [k 1] at this; exact this
  let R : Set (Fin N → Iio c') := {t | f 0 (t ∘ ρ 0) ∈ f 1 (t ∘ ρ 1)}
  have h2 : Lg hE' H' I {s | s ∘ b ∈ R} := by
    refine AE.mono h1 fun s hs => ?_
    change f 0 ((s ∘ b) ∘ ρ 0) ∈ f 1 ((s ∘ b) ∘ ρ 1)
    rw [← e0, ← e1]; exact hs
  have h3 := itD_up hE H hE' H' le ec τ hτ ((ae_itD' (inn hE' H') R hb).mp h2)
  refine AE.mono ((ae_itD' (inn hE H) {t | τ ∘ t ∈ R} hb).mpr h3) fun s hs => ?_
  have hs : f 0 (((τ ∘ s) ∘ b) ∘ ρ 0) ∈ f 1 (((τ ∘ s) ∘ b) ∘ ρ 1) := hs
  rw [← e0, ← e1] at hs; exact hs

end Cut

/-- **Well-founded iterates at length D give well-founded iterates at each length d ≤ D.** -/
theorem wf_cut {W : Set ZFSet.{u}} {κ d D : Ordinal.{u}} (hD : Ample D) (κD : κ < D) (H : NormalAt W κ D) (wf : WfAll W κ D) (le : d ≤ D) : WfAll W κ d := by
  obtain ⟨A, _, _, c, rfl, rfl⟩ := exists_type κD
  intro A' _ _ c' hE' H' eA ec I _ _
  subst eA
  choose τ hτ using fun x : Iio c => below (c := c') (o := place x.1) (ec ▸ place_lt.mpr x.2)
  exact wf_up hD H hE' H' le ec τ hτ I (wf A c hD H rfl rfl I)

/-- A small level is small at each shorter ample length above κ. -/
theorem sml_cut {W : Set ZFSet.{u}} {κ d D : Ordinal.{u}} (s : SmL W κ D) (le : d ≤ D) (κd : κ < d) (hd : Ample d) : SmL W κ d :=
  ⟨κd, (Ordinal.card_le_card le).trans s.card, hd, NormalAt.anti le s.normal, wf_cut s.ample s.lt s.normal s.wf le⟩

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- **At the exact length.** If μ = `plus V κ` has cofinality ω, then a small level L_μ[W] at κ disagrees with V; and then the κ⁺ of L[W] is larger than μ. -/
theorem gap_exact (c : (plus (fam U) (typeLT Ω)).cof = ℵ₀) : ∃ W y, Bad U W (plus (fam U) (typeLT Ω)) y ∧ plus (fam U) (typeLT Ω) < plus W (typeLT Ω) := by
  obtain ⟨W, d, y, b, le, h1, h2⟩ := gap_cof U c
  have T := fam_topd U
  have hc := fam_closed U
  have l := long_plus T hc
  have s := sml_cut b.small le (kap_plus T hc) l.ample
  refine ⟨W, y, ⟨s, l, h1, h2, b.big, b.not⟩, not_le.mp fun k => ?_⟩
  exact b.not (((agree_iff U s.normal le_rfl).mpr k y h1 h2).mp b.big)

/-- **The length does not matter**: if a small level L_d[W] of some length d ≥ μ disagrees with V, then so does L_μ[W]. No condition on the cofinality of μ. -/
theorem cut_exact {W : Set ZFSet.{u}} {d : Ordinal.{u}} {y : ZFSet.{u}} (b : Bad U W d y) (le : plus (fam U) (typeLT Ω) ≤ d) :
    SmL W (typeLT Ω) (plus (fam U) (typeLT Ω)) ∧ ∃ x ∈ Lev W (plus (fam U) (typeLT Ω)), x ∈ Lev (fam U) (plus (fam U) (typeLT Ω)) ∧ ¬ (x ∈ W ↔ x ∈ fam U) := by
  have T := fam_topd U
  have hc := fam_closed U
  have s := sml_cut b.small le (kap_plus T hc) (long_plus T hc).ample
  refine ⟨s, ?_⟩
  by_contra no
  push Not at no
  have k := (agree_iff U s.normal le_rfl).mp fun x h1 h2 => by have := no x h1 h2; tauto
  exact b.not (((agree_iff U b.small.normal le).mpr (k.trans le) y b.mem b.memV).mp b.big)

end Main

end Gap
end LogicUnity.CrossRepo.MainCoitPart
