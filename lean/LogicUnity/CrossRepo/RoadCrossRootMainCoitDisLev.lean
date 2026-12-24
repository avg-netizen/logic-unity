import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisSet

/-!
# The level at ξ, and its uniqueness

`SmG W ξ d`: L_d[W] is a small level at ξ in the sense of `SmL`, without the condition on the cardinality of d, and with d long, not only ample. `exists_col`: for a witness (ξ, e, p) of a trace, the part of L_e[V] that is definable from κ, p and the elements of
rank < ξ collapses to such a level, with p ∩ V_ξ in it. `same_level`: **if small levels at ξ always agree, then p ∩ V_ξ determines this level.** `trace_iff`: so the truth of a program at p depends on p ∩ V_ξ only.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff Full)
open Sam (Sp dfS_sub fam place_iso sp_elm)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Dis

/-- **A small level at ξ**, of any size. -/
structure SmG (W : Set ZFSet.{u}) (ξ d : Ordinal.{u}) : Prop where
  lt : ξ < d
  long : LongC ξ d
  normal : NormalAt W ξ d
  wf : WfAll W ξ d

/-- **Small levels at ξ agree.** -/
def Agr (ξ : Ordinal.{u}) : Prop := ∀ W d W' d', SmG W ξ d → SmG W' ξ d' → ∀ y, y ∈ Lev W d → y ∈ Lev W' d' → y ∈ W → y ∈ W'

/-! ### A normal measure below a longer order -/

section Amb
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem amb (U : NormalMeasure Ω) {e : Ordinal.{u}} (h : typeLT Ω < e) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (U' : NormalMeasure (Iio c)), typeLT A = e ∧ place c = typeLT Ω ∧ ofZ U' = fam U := by
  let A := e.ToType
  have tA : typeLT A = e := Ordinal.type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := A) (o := typeLT Ω) (by rw [tA]; exact h)
  obtain ⟨e0⟩ := Ordinal.type_eq.mp (show typeLT Ω = typeLT (Iio c) from hc.symm.trans (type_below c).symm)
  let e : Ω ≃o Iio c := OrderIso.ofRelIsoLT e0
  refine ⟨A, inferInstance, inferInstance, c, U.along e, tA, hc, ?_⟩
  ext y
  change (y ⊆ (place c).toZFSet ∧ e ⁻¹' {x : Iio c | (place x.1).toZFSet ∈ y} ∈ U.U) ↔ _
  rw [hc]
  have : e ⁻¹' {x : Iio c | (place x.1).toZFSet ∈ y} = {x : Ω | (place x).toZFSet ∈ y} := by
    ext x; simp only [mem_preimage, mem_setOf_eq, place_iso]
  rw [this]; rfl

theorem fam_normal (U : NormalMeasure Ω) (e : Ordinal.{u}) : NormalAt (fam U) (typeLT Ω) e := by
  obtain ⟨A, _, _, c, U', -, h1, h2⟩ := amb U (Order.lt_succ (typeLT Ω))
  rw [← h1, ← h2]; exact normalAt_ofZ U' e

theorem fam_card (U : NormalMeasure Ω) : ∃ θ : Cardinal.{u}, θ.IsRegular ∧ ℵ₀ < θ ∧ θ.ord = typeLT Ω := by
  obtain ⟨A, _, _, c, U', -, h1, -⟩ := amb U (Order.lt_succ (typeLT Ω))
  rw [← h1]; exact nm_card U'

end Amb

/-! ### The collapse -/

section Col
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c)) (l : LongC (place c) (typeLT A))
include l

theorem col_ofZ {p : ZFSet.{u}} (hp : p ∈ Lev (ofZ U) (typeLT A)) (sub : ∀ z ∈ p, z.rank < place c) {ξ : Ordinal.{u}} (ξκ : ξ < place c)
    (cl : ∀ x ∈ Sp (Gs (ofZ U) (place c) (typeLT A) p ξ), x.rank < place c → x.rank < ξ) :
    ∃ (W : Set ZFSet.{u}) (d : Ordinal.{u}) (J : Lev W d → Lev (ofZ U) (typeLT A)), EMap W d (ofZ U) (typeLT A) J ∧ SmG W ξ d ∧
      (∀ x : Lev W d, x.1 = ξ.toZFSet → (J x).1 = (place c).toZFSet) ∧ (∀ y : Lev (ofZ U) (typeLT A), y.1.rank < ξ → ∃ x : Lev W d, x.1 = y.1 ∧ J x = y) ∧ ∃ q : Lev W d, q.1 = tr p ξ ∧ (J q).1 = p := by
  have hE := l.ample
  have κδ : place c < typeLT A := typein_lt_type _ c
  have H := normalAt_ofZ U (typeLT A)
  have LE := (hE.closed (pos_type c)).limit
  set V := ofZ U with eV
  set δ := typeLT A with eδ
  have tV := lev_transitive (V := V) δ
  let G := Gs V (place c) δ p ξ
  have kG : (place c).toZFSet ∈ Sp G := Sp.self (y := ⟨(place c).toZFSet, (ord_mem _ _).mpr κδ⟩) (.inl rfl)
  have pG : p ∈ Sp G := Sp.self (y := ⟨p, hp⟩) (.inr (.inl rfl))
  have lG {y : Lev V δ} (h : y.1.rank < ξ) : y.1 ∈ Sp G := Sp.self (.inr (.inr h))
  obtain ⟨W, κ', d, J, h, h1, h2, Ld, h4, h5, ⟨h6, h7⟩, h8⟩ := level_of_elm H.sub hE κδ (sp_elm hE κδ H G) kG
  have tW := lev_transitive (V := W) d
  -- elements of small rank do not move
  have fx : ∀ x : ZFSet.{u}, ∀ hx : x ∈ Lev W d, (J ⟨x, hx⟩).1.rank < ξ → (J ⟨x, hx⟩).1 = x := by
    intro x
    induction x using ZFSet.inductionOn with
    | _ x ih =>
    intro hx r
    ext w
    constructor
    · intro hw
      have hw' := tV _ (J ⟨x, hx⟩).2 _ hw
      have rw' := (ZFSet.rank_lt_of_mem hw).trans r
      obtain ⟨y, hy⟩ := (h8 ⟨w, hw'⟩).mpr (lG rw')
      have hy1 : (J y).1 = w := congrArg Subtype.val hy
      have m : y.1 ∈ x := (h.mem y ⟨x, hx⟩).mpr (by rw [hy1]; exact hw)
      have := ih y.1 m y.2 (by change (J y).1.rank < ξ; rw [hy1]; exact rw')
      have this : (J y).1 = y.1 := this
      rw [← hy1, this]; exact m
    · intro hw
      have hw' := tW _ hx _ hw
      have m := (h.mem ⟨w, hw'⟩ ⟨x, hx⟩).mp hw
      have := ih w hw hw' ((ZFSet.rank_lt_of_mem m).trans r)
      rw [this] at m; exact m
  have ek : κ' = ξ := by
    refine le_antisymm (le_of_forall_lt fun a ha => ?_) (le_of_forall_lt fun a ha => ?_)
    · let a' : Lev W d := ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans h6)⟩
      have m := (h.mem a' ⟨κ'.toZFSet, (ord_mem _ _).mpr h6⟩).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
      rw [h7] at m
      obtain ⟨b, hb, eb⟩ := Ordinal.mem_toZFSet_iff.mp m
      have rb : (J a').1.rank = b := by rw [← eb, Ordinal.rank_toZFSet]
      have r := cl _ ((h8 (J a')).mp ⟨_, rfl⟩) (by rw [rb]; exact hb)
      have e := fx _ a'.2 r
      have e : (J a').1 = a.toZFSet := e
      rw [e, Ordinal.rank_toZFSet] at r; exact r
    · have ma : a.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr ((ha.trans ξκ).trans κδ)
      have r : (a.toZFSet : ZFSet.{u}).rank < ξ := by rwa [Ordinal.rank_toZFSet]
      obtain ⟨y, hy⟩ := (h8 ⟨_, ma⟩).mpr (lG (y := ⟨_, ma⟩) r)
      have hy1 : (J y).1 = a.toZFSet := congrArg Subtype.val hy
      have e : (J y).1 = y.1 := fx y.1 y.2 (by change (J y).1.rank < ξ; rw [hy1]; exact r)
      have m : y.1 ∈ κ'.toZFSet := (h.mem y ⟨κ'.toZFSet, (ord_mem _ _).mpr h6⟩).mpr (by rw [h7, hy1]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ha.trans ξκ))
      rw [← e, hy1] at m; exact Ordinal.toZFSet_mem_toZFSet_iff.mp m
  subst ek
  refine ⟨W, d, J, h, ⟨h6, h.long Ld LE H.sub h6 h7 l, h.normal Ld LE h4 h6 h7 H, fun A' _ _ c' hE' H' eA ec I _ _ => ?_⟩, fun x hx => ?_, fun y hy => ?_, ?_⟩
  · subst eA ec
    exact wf_down hE H hE' H' h (Subtype.ext h7) I (siter_wf_of_common hE H I fun S hS => by
      choose Y h1 _ h2 using hS
      obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable Y fun n => (mem_ofZ U (Y n)).mp (h2 n))
      exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩)
  · have : x = ⟨κ'.toZFSet, (ord_mem _ _).mpr h6⟩ := Subtype.ext hx
    rw [this]; exact h7
  · obtain ⟨x, hx⟩ := (h8 y).mpr (lG hy)
    exact ⟨x, (fx x.1 x.2 (by change (J x).1.rank < _; rw [hx]; exact hy)).symm.trans (congrArg Subtype.val hx), hx⟩
  · obtain ⟨q, hq⟩ := (h8 ⟨p, hp⟩).mpr pG
    have hq1 : (J q).1 = p := congrArg Subtype.val hq
    refine ⟨q, ?_, hq1⟩
    ext z
    rw [mem_tr]
    constructor
    · intro hz
      have mz := tW _ q.2 _ hz
      have m := (h.mem ⟨z, mz⟩ q).mp hz
      rw [hq1] at m
      have r := cl _ ((h8 (J ⟨z, mz⟩)).mp ⟨_, rfl⟩) (sub _ m)
      have e := fx z mz r
      rw [e] at m r; exact ⟨m, r⟩
    · rintro ⟨m, r⟩
      have mz := tV _ hp _ m
      obtain ⟨y, hy⟩ := (h8 ⟨z, mz⟩).mpr (lG (y := ⟨z, mz⟩) r)
      have hy1 : (J y).1 = z := congrArg Subtype.val hy
      have e : (J y).1 = y.1 := fx y.1 y.2 (by change (J y).1.rank < κ'; rw [hy1]; exact r)
      have := (h.mem y q).mpr (by rw [hy1, hq1]; exact m)
      rw [← e, hy1] at this; exact this

end Col

section Fam
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

theorem Wt.lt {V : Set ZFSet.{u}} {κ ξ e : Ordinal.{u}} {p : ZFSet.{u}} (w : Wt V κ ξ e p) : κ < e := w.lst.1.lt (pos_of_gt (rank_lt w.mem))

/-- **The level at ξ.** -/
theorem exists_col {ξ e : Ordinal.{u}} {p : ZFSet.{u}} (ξκ : ξ < typeLT Ω) (w : Wt (fam U) (typeLT Ω) ξ e p) :
    ∃ (W : Set ZFSet.{u}) (d : Ordinal.{u}) (J : Lev W d → Lev (fam U) e), EMap W d (fam U) e J ∧ SmG W ξ d ∧
      (∀ x : Lev W d, x.1 = ξ.toZFSet → (J x).1 = (typeLT Ω).toZFSet) ∧ (∀ y : Lev (fam U) e, y.1.rank < ξ → ∃ x : Lev W d, x.1 = y.1 ∧ J x = y) ∧ ∃ q : Lev W d, q.1 = tr p ξ ∧ (J q).1 = p := by
  obtain ⟨A, _, _, c, U', rfl, h1, h2⟩ := amb U w.lt
  obtain ⟨⟨l, -⟩, h3, h4, h5⟩ := w
  have ξκ' : ξ < place c := by rw [h1]; exact ξκ
  rw [← h1] at l h4 h5 ⊢
  rw [← h2] at h3 h5 ⊢
  exact col_ofZ U' l h3 h4 ξκ' h5

end Fam

/-! ### Uniqueness -/

theorem agr_level {ξ : Ordinal.{u}} (ag : Agr ξ) {W W' : Set ZFSet.{u}} {d d' : Ordinal.{u}} (s : SmG W ξ d) (s' : SmG W' ξ d') :
    ∀ a ≤ d, a ≤ d' → Lev W a = Lev W' a ∧ ∀ x ∈ Lev W a, x ∈ W ↔ x ∈ W' := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
  intro ha ha'
  have e1 : Lev W a = Lev W' a := by
    ext y
    rw [mem_lev, mem_lev]
    refine exists_congr fun b => and_congr_right fun hb => ?_
    obtain ⟨h1, h2⟩ := ih b hb (hb.le.trans ha) (hb.le.trans ha')
    rw [← h1, def_congr h2]
  refine ⟨e1, fun x hx => ?_⟩
  have m := lev_mono ha hx
  have m' := lev_mono ha' (e1 ▸ hx)
  exact ⟨ag _ _ _ _ s s' x m m', ag _ _ _ _ s' s x m' m⟩

/-- **The level is determined by q**, if it is the least long one with q. -/
theorem same_level {ξ : Ordinal.{u}} (ag : Agr ξ) {W W' : Set ZFSet.{u}} {d d' : Ordinal.{u}} (s : SmG W ξ d) (s' : SmG W' ξ d') {q : ZFSet.{u}} (m : q ∈ Lev W d) (m' : q ∈ Lev W' d') (l : Lst W ξ d q) (l' : Lst W' ξ d' q) :
    d = d' ∧ Lev W d = Lev W' d' ∧ ∀ y ∈ Lev W d, y ∈ W ↔ y ∈ W' := by
  have e : d = d' := by
    rcases lt_trichotomy d d' with h | h | h
    · exact absurd ((agr_level ag s s' d le_rfl h.le).1 ▸ m) (l'.2 d h s.long)
    · exact h
    · exact absurd ((agr_level ag s' s d' le_rfl h.le).1 ▸ m') (l.2 d' h s'.long)
  subst e
  exact ⟨rfl, agr_level ag s s' d le_rfl le_rfl⟩

section Trace
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- **What is true at p depends only on p ∩ V_ξ.** -/
theorem trace_iff {ξ : Ordinal.{u}} (ag : Agr ξ) (inf : ω ≤ ξ) (ξκ : ξ < typeLT Ω) {e e' : Ordinal.{u}} {p p' : ZFSet.{u}} (w : Wt (fam U) (typeLT Ω) ξ e p) (w' : Wt (fam U) (typeLT Ω) ξ e' p') (eq : tr p ξ = tr p' ξ) (c : Pg) :
    ev (fam U) (lz (fam U) e) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, p]) (gc c)) ↔ ev (fam U) (lz (fam U) e') c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, p']) (gc c)) := by
  obtain ⟨Q, hQ, kQ⟩ := exists_lst.{u}
  have hV := (fam_normal U 0).sub
  -- each side is a truth in the level at ξ
  have down {e : Ordinal.{u}} {p : ZFSet.{u}} (w : Wt (fam U) (typeLT Ω) ξ e p) : ∃ W d, SmG W ξ d ∧ tr p ξ ∈ Lev W d ∧ Lst W ξ d (tr p ξ) ∧
      (ev (fam U) (lz (fam U) e) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, p]) (gc c)) ↔ ev W (lz W d) c (ZFSet.pair (vt ![ξ.toZFSet, tr p ξ]) (gc c))) := by
    have Le := (w.lst.1.ample.closed (pos_of_gt w.lt)).limit
    obtain ⟨W, d, J, h, s, h1, h2, q, h3, h4⟩ := exists_col U ξκ w
    have Ld := (s.long.ample.closed (pos_of_gt s.lt)).limit
    let x : Lev W d := ⟨ξ.toZFSet, (ord_mem _ _).mpr s.lt⟩
    have hx : (J x).1 = (typeLT Ω).toZFSet := h1 x rfl
    obtain ⟨g, g1, g2⟩ := h2 ⟨gc c, (mem_lz _ e).mp (Tru.gc_mem (goo_lz (V := fam U) Le) c)⟩ ((gc_rank c).trans_le inf)
    refine ⟨W, d, s, h3 ▸ q.2, ?_, ?_⟩
    · have := (h.uf Ld Le hQ ![x, q]).mpr ((kQ _ (typeLT Ω) e hV Le _ hx).mpr (by change Lst _ _ _ (J q).1; rw [h4]; exact w.lst))
      have := (kQ W ξ d s.normal.sub Ld ![x, q] rfl).mp this
      have this : Lst W ξ d q.1 := this
      rwa [h3] at this
    · have := h.uf Ld Le (uf_evv c 3) ![x, q, g]
      have this : ev W (lz W d) c (ZFSet.pair (vt ![x.1, q.1]) g.1) ↔ ev (fam U) (lz (fam U) e) c (ZFSet.pair (vt ![(J x).1, (J q).1]) (J g).1) := this
      rw [hx, h4, g2, g1, h3] at this
      exact this.symm
  obtain ⟨W, d, s, m, l, k⟩ := down w
  obtain ⟨W', d', s', m', l', k'⟩ := down w'
  rw [k, k', eq]
  rw [eq] at m l
  obtain ⟨rfl, h1, h2⟩ := same_level ag s s' m m' l l'
  have Ld := (s.long.ample.closed (pos_of_gt s.lt)).limit
  obtain ⟨φ, hφ⟩ := uf_evv.{u} c 3
  have gm (W : Set ZFSet.{u}) : gc c ∈ Lev W d := (mem_lz _ d).mp (Tru.gc_mem (goo_lz (V := W) Ld) c)
  have a1 := hφ W d Ld ![⟨ξ.toZFSet, (ord_mem _ _).mpr s.lt⟩, ⟨_, m⟩, ⟨_, gm W⟩]
  have a2 := hφ W' d Ld ![⟨ξ.toZFSet, (ord_mem _ _).mpr s.lt⟩, ⟨_, m'⟩, ⟨_, gm W'⟩]
  exact a1.trans ((Tru.in_same h1 h2 φ _ _ fun i => by fin_cases i <;> rfl).trans a2.symm)

end Trace

end Dis
end LogicUnity.CrossRepo.MainCoitPart
