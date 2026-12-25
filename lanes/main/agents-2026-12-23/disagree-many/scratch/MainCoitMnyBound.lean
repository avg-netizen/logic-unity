import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixKap

/-!
# Where the disagreement is found

U is a normal measure on all subsets of κ, V = `fam U`, S ∈ L[V] a list of sets of V, P the set of the traces together with S, and d the least long ordinal with P ∈ L_d[V].
`disagree_bound`: **some small level at κ contains all rows of S and disagrees with V on a set that is an element of L_d[V].** (`disagree_list` gives no bound.)

Proof. The part of L_d[V] that is definable from κ, P and the elements of rank < ξ collapses to a level at ξ. For almost all ξ this level disagrees with another small level at ξ that contains S ∩ V_ξ (`no_agr_tr`, the argument of `no_agr_rel`).
The set on which they disagree is the image under the collapse of a definable set; this set does not depend on ξ, almost everywhere (`fix_ae`). The limit of the second levels disagrees with V on it.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff Full)
open Sam (Sp dfS_sub fam place_iso sp_elm sp_card SmL)
open Dis Mix

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Mny

/-! ### The collapse, with the range of the map -/

section Col
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (U : NormalMeasure (Iio c)) (l : LongC (place c) (typeLT A))
include l

/-- `Dis.col_ofZ`, and the values of J are in the hull. -/
theorem col_hull {p : ZFSet.{u}} (hp : p ∈ Lev (ofZ U) (typeLT A)) (sub : ∀ z ∈ p, z.rank < place c) {ξ : Ordinal.{u}} (ξκ : ξ < place c)
    (cl : ∀ x ∈ Sp (Gs (ofZ U) (place c) (typeLT A) p ξ), x.rank < place c → x.rank < ξ) :
    ∃ (W : Set ZFSet.{u}) (d : Ordinal.{u}) (J : Lev W d → Lev (ofZ U) (typeLT A)), EMap W d (ofZ U) (typeLT A) J ∧ SmG W ξ d ∧
      (∀ x : Lev W d, x.1 = ξ.toZFSet → (J x).1 = (place c).toZFSet) ∧ (∀ y : Lev (ofZ U) (typeLT A), y.1.rank < ξ → ∃ x : Lev W d, x.1 = y.1 ∧ J x = y) ∧ (∃ q : Lev W d, q.1 = tr p ξ ∧ (J q).1 = p) ∧ ∀ x, (J x).1 ∈ Sp (Gs (ofZ U) (place c) (typeLT A) p ξ) := by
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
  refine ⟨W, d, J, h, ⟨h6, h.long Ld LE H.sub h6 h7 l, h.normal Ld LE h4 h6 h7 H, fun A' _ _ c' hE' H' eA ec I _ _ => ?_⟩, fun x hx => ?_, fun y hy => ?_, ?_, fun x => (h8 _).mp ⟨x, rfl⟩⟩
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

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- `Dis.exists_col`, and the values of J are in the hull. -/
theorem exists_col_hull {ξ e : Ordinal.{u}} {p : ZFSet.{u}} (ξκ : ξ < typeLT Ω) (w : Wt (fam U) (typeLT Ω) ξ e p) :
    ∃ (W : Set ZFSet.{u}) (d : Ordinal.{u}) (J : Lev W d → Lev (fam U) e), EMap W d (fam U) e J ∧ SmG W ξ d ∧
      (∀ x : Lev W d, x.1 = ξ.toZFSet → (J x).1 = (typeLT Ω).toZFSet) ∧ (∀ y : Lev (fam U) e, y.1.rank < ξ → ∃ x : Lev W d, x.1 = y.1 ∧ J x = y) ∧ (∃ q : Lev W d, q.1 = tr p ξ ∧ (J q).1 = p) ∧ ∀ x, (J x).1 ∈ Sp (Gs (fam U) (typeLT Ω) e p ξ) := by
  obtain ⟨A, _, _, c, U', rfl, h1, h2⟩ := amb U w.lt
  obtain ⟨⟨l, -⟩, h3, h4, h5⟩ := w
  have ξκ' : ξ < place c := by rw [h1]; exact ξκ
  rw [← h1] at l h4 h5 ⊢
  rw [← h2] at h3 h5 ⊢
  exact col_hull U' l h3 h4 ξκ' h5

/-- What the collapse tells about P (as in `trace_down`, for a given map). -/
theorem trace_of {ξ : Ordinal.{u}} (inf : ω ≤ ξ) {e : Ordinal.{u}} {p : ZFSet.{u}} (lst : Lst (fam U) (typeLT Ω) e p) (κe : typeLT Ω < e) {W : Set ZFSet.{u}} {d : Ordinal.{u}} {J : Lev W d → Lev (fam U) e} (h : EMap W d (fam U) e J) (s : SmG W ξ d)
    (h1 : ∀ x : Lev W d, x.1 = ξ.toZFSet → (J x).1 = (typeLT Ω).toZFSet) (h2 : ∀ y : Lev (fam U) e, y.1.rank < ξ → ∃ x : Lev W d, x.1 = y.1 ∧ J x = y) {q : Lev W d} (h3 : q.1 = tr p ξ) (h4 : (J q).1 = p) :
    tr p ξ ∈ Lev W d ∧ Lst W ξ d (tr p ξ) ∧
      (∀ c, ev (fam U) (lz (fam U) e) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, p]) (gc c)) ↔ ev W (lz W d) c (ZFSet.pair (vt ![ξ.toZFSet, tr p ξ]) (gc c))) ∧
      ∀ {Q : LvR.{u} 2}, UF 2 Q → ∀ (x : Fin 2 → Lev (fam U) e) (v : Fin 2 → Lev W d), (x 0).1 = (typeLT Ω).toZFSet → (x 1).1 = p → (v 0).1 = ξ.toZFSet → (v 1).1 = tr p ξ → (Q (fam U) e x ↔ Q W d v) := by
  obtain ⟨Q, hQ, kQ⟩ := exists_lst.{u}
  have hV := (fam_normal U 0).sub
  have Le := (lst.1.ample.closed (pos_of_gt κe)).limit
  have Ld := (s.long.ample.closed (pos_of_gt s.lt)).limit
  let x : Lev W d := ⟨ξ.toZFSet, (ord_mem _ _).mpr s.lt⟩
  have hx : (J x).1 = (typeLT Ω).toZFSet := h1 x rfl
  refine ⟨h3 ▸ q.2, ?_, fun c => ?_, fun {R} hR y v y0 y1 v0 v1 => ?_⟩
  · have := (h.uf Ld Le hQ ![x, q]).mpr ((kQ _ (typeLT Ω) e hV Le _ hx).mpr (by change Lst _ _ _ (J q).1; rw [h4]; exact lst))
    have := (kQ W ξ d s.normal.sub Ld ![x, q] rfl).mp this
    have this : Lst W ξ d q.1 := this
    rwa [h3] at this
  · obtain ⟨g, g1, g2⟩ := h2 ⟨gc c, (mem_lz _ e).mp (Tru.gc_mem (goo_lz (V := fam U) Le) c)⟩ ((gc_rank c).trans_le inf)
    have := h.uf Ld Le (uf_evv c 3) ![x, q, g]
    have this : ev W (lz W d) c (ZFSet.pair (vt ![x.1, q.1]) g.1) ↔ ev (fam U) (lz (fam U) e) c (ZFSet.pair (vt ![(J x).1, (J q).1]) (J g).1) := this
    rw [hx, h4, g2, g1, h3] at this
    exact this.symm
  · obtain rfl : v = ![x, q] := funext (Fin.forall_fin_two.mpr ⟨Subtype.ext v0, Subtype.ext (v1.trans h3.symm)⟩)
    obtain rfl : y = fun i => J (![x, q] i) := funext (Fin.forall_fin_two.mpr ⟨Subtype.ext (y0.trans hx.symm), Subtype.ext (y1.trans h4.symm)⟩)
    exact (h.uf Ld Le hR ![x, q]).symm

/-! ### Definable choices are constant -/

/-- What is definable from κ, p and the elements of rank < ξ needs only the elements of rank < b, for some b < ξ. -/
theorem sp_below {V : Set ZFSet.{u}} {κ e : Ordinal.{u}} {p : ZFSet.{u}} {ξ : Ordinal.{u}} (L : Order.IsSuccLimit ξ) {z : ZFSet.{u}} (h : z ∈ Sp (Gs V κ e p ξ)) : ∃ b < ξ, z ∈ Sp (Gs V κ e p b) := by
  obtain ⟨m, q, hq, k⟩ := h
  have h4 (i) : ∃ b < ξ, q i ∈ Gs V κ e p b := by
    rcases hq i with h | h | h
    · exact ⟨0, L.bot_lt, .inl h⟩
    · exact ⟨0, L.bot_lt, .inr (.inl h)⟩
    · exact ⟨_, L.succ_lt h, .inr (.inr (Order.lt_succ _))⟩
  choose b hb hb' using h4
  refine ⟨Finset.univ.sup b, (Finset.sup_lt_iff L.bot_lt).mpr fun i _ => hb i, m, q, fun i => ?_, k⟩
  exact (hb' i).imp id (Or.imp id fun h => h.trans_le (Finset.le_sup (Finset.mem_univ i)))

/-- **A choice of definable elements is constant**, almost everywhere. -/
theorem fix_ae {V : Set ZFSet.{u}} {e : Ordinal.{u}} {p : ZFSet.{u}} {t : Ω → ZFSet.{u}} (h : ∀ᶠ x in (U.U : Filter Ω), t x ∈ Sp (Gs V (typeLT Ω) e p (place x))) : ∃ Y, ∀ᶠ x in (U.U : Filter Ω), t x = Y := by
  obtain ⟨θ, I, eθ⟩ := fam_inacc U
  obtain ⟨hθ, r, -⟩ := isInaccessible_def.mp I
  obtain ⟨a, ha⟩ := press' U (Q := fun x a => t x ∈ Sp (Gs V (typeLT Ω) e p (place a))) (by
    filter_upwards [h, closure_ae U V e p] with x h1 h0
    have h2 := h0.2.1
    obtain ⟨b, hb, k⟩ := sp_below h2 h1
    obtain ⟨a, rfl⟩ := place_onto (A := Ω) (hb.trans (typein_lt_type _ x))
    exact ⟨a, place_lt.mp hb, k⟩)
  -- fewer than κ elements
  let X := Sp (Gs V (typeLT Ω) e p (place a))
  let c : Cardinal.{u} := max ℵ₀ (preBeth (place a))
  have cθ : c < θ := max_lt hθ (by rw [← I.preBeth_ord, preBeth_lt_preBeth, eθ]; exact typein_lt_type _ a)
  have cX : #X ≤ Cardinal.lift.{u+1} c := by
    have : #X ≤ max ℵ₀ (Cardinal.lift.{u+1} (preBeth (place a))) := (sp_card _).trans (gs_card _ _ _ _ _)
    simpa [c, Cardinal.lift_max] using this
  obtain ⟨b, hb⟩ := place_onto (A := Ω) (o := c.ord) (by rw [← eθ]; exact Cardinal.ord_lt_ord.mpr cθ)
  have cb : #(Iio b) = c := by rw [show #(Iio b) = (place b).card from card_place b, hb, Cardinal.card_ord]
  obtain ⟨i⟩ : Nonempty (X ↪ Iio b) := by
    rw [← cb] at cX
    exact Cardinal.lift_mk_le'.mp (by rw [Cardinal.lift_id'.{u, u+1}]; exact cX)
  obtain ⟨j, hj⟩ := press' U (Q := fun x j => ∃ k : t x ∈ X, (i ⟨t x, k⟩).1 = j) (by
    filter_upwards [ha, U.tail b] with x h1 h2
    exact ⟨_, lt_trans (i ⟨t x, h1⟩).2 h2, h1, rfl⟩)
  obtain ⟨x0, k0, e0⟩ := hj.exists
  refine ⟨t x0, hj.mono fun x ⟨k, e⟩ => ?_⟩
  exact congrArg Subtype.val (i.injective (Subtype.ext (e.trans e0.symm)))

/-! ### The level of the traces disagrees with a small level -/

/-- The collapse of the part of L_d[V] over ξ agrees with all small levels at ξ that contain the rows of S. -/
def AgT (S P : ZFSet.{u}) (d : Ordinal.{u}) (x : Ω) : Prop :=
  ∀ (W : Set ZFSet.{u}) (dW : Ordinal.{u}) (J : Lev W dW → Lev (fam U) d), EMap W dW (fam U) d J → SmG W (place x) dW → (∀ z : Lev W dW, z.1 = (place x).toZFSet → (J z).1 = (typeLT Ω).toZFSet) → (∀ y : Lev (fam U) d, y.1.rank < place x → ∃ z : Lev W dW, z.1 = y.1 ∧ J z = y) →
      (∃ q : Lev W dW, q.1 = tr P (place x) ∧ (J q).1 = P) → (∀ z, (J z).1 ∈ Sp (Gs (fam U) (typeLT Ω) d P (place x))) → ∀ W' d', SmG.{u} W' (place x) d' → Rc S (place x) W' d' → ∀ y ∈ Lev W dW, y ∈ Lev W' d' → (y ∈ W ↔ y ∈ W')

variable {S : ZFSet.{u}} (Sκ : ∀ s ∈ S, s.rank < typeLT Ω) {K P : ZFSet.{u}} (eK : ∀ z, z ∈ K ↔ Kp U S z) (eP : ∀ w, w ∈ P ↔ ∃ z ∈ K, w = ZFSet.pair z.rank.toZFSet z)
include Sκ eK eP

theorem no_agr_tr (rows : ∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) {d : Ordinal.{u}} (lst : Lst (fam U) (typeLT Ω) d P) (mP : P ∈ Lev (fam U) d) : {x : Ω | AgT U S P d x} ∉ U.U := by
  intro G
  have hV := (fam_normal U 0).sub
  obtain ⟨θ, r, hθ, eθ⟩ := fam_card U
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  have ld := lst.1
  have d0 : 0 < d := pos_of_gt (rank_lt mP)
  have κd := ld.lt d0
  have Ld := (ld.ample.closed d0).limit
  have κm : (typeLT Ω).toZFSet ∈ Lev (fam U) d := (ord_mem _ _).mpr κd
  have sub : ∀ z ∈ P, z.rank < typeLT Ω := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := (eP w).mp hw
    have : z.rank < typeLT Ω := by
      rcases (eK z).mp hz with h | ⟨s, -, h, rfl⟩
      · exact kp_rank Lκ h
      · exact pair_rank Lκ (by rw [ZFSet.rank_empty]; exact Lκ.bot_lt) h
    exact pair_rank Lκ (by rwa [Ordinal.rank_toZFSet]) this
  -- the formula
  have UF3 : UF.{u} 3 fun V δ v => Phi V δ ![v 0, v 1] ∧ ¬ ∃ u : Lev V δ, u.1 ∈ V ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV V) (v 1).1 ξ (v 2).1 := by
    have b : Bd.{u+1} 4 fun S x => ∀ ξ, S.E ξ (x 3) → Rl S (x 1) ξ (x 2) := Bd.all (Q := fun S x ξ => Rl S (x 1) ξ (x 2)) ⟨3, fun _ _ => rfl⟩ ((bd_rl.rename (![1, 4, 2] : Fin 3 → Fin 5)).congr fun S x => Iff.rfl)
    refine UF.and ((uf_phi.rename (![0, 1] : Fin 2 → Fin 3)).congr fun V δ _ v => iff_of_eq (congrArg (Phi V δ) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)))) ?_
    exact (UF.ex (Q := fun V δ (v : Fin 3 → Lev V δ) (u : Lev V δ) => u.1 ∈ V ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV V) (v 1).1 ξ (v 2).1) ((UF.big 3).and ((UF.bd b).congr fun V δ _ v => Iff.rfl))).not
  obtain ⟨φ, hφ⟩ := UF3
  obtain ⟨c, hc⟩ := Tru.exists_pg 3 φ
  have gm {V : Set ZFSet.{u}} {d : Ordinal.{u}} (Ld : Order.IsSuccLimit d) : gc c ∈ Lev V d := (mem_lz _ d).mp (Tru.gc_mem (goo_lz (V := V) Ld) c)
  have self {V : Set ZFSet.{u}} {d : Ordinal.{u}} (Ld : Order.IsSuccLimit d) (k p : Lev V d) : ev V (lz V d) c (ZFSet.pair (vt ![k.1, p.1]) (gc c)) ↔ Phi V d ![k, p] ∧ ¬ ∃ u : Lev V d, u.1 ∈ V ∧ ∀ ξ, ξ ∈ u.1 → Rl (ZV V) p.1 ξ (gc c) :=
    (hc V (Lev V d) (lz V d) (fun z => mem_lz _ d) ![k, p, ⟨_, gm Ld⟩]).trans (hφ V d Ld _).symm
  have top : Phi (fam U) d ![⟨_, κm⟩, ⟨P, mP⟩] := phi_top U Sκ eK eP Ld κd mP rows rfl rfl
  have self0 := self Ld ⟨_, κm⟩ ⟨P, mP⟩
  have key : ∀ x ∈ {x : Ω | AgT U S P d x} ∩
      {x : Ω | ω ≤ place x ∧ Order.IsSuccLimit (place x) ∧ ∀ y ∈ Sp (Gs (fam U) (typeLT Ω) d P (place x)), y.rank < typeLT Ω → y.rank < place x},
      (Rl (ZV (fam U)) P (place x).toZFSet (gc c) ↔ ev (fam U) (lz (fam U) d) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, P]) (gc c))) := by
    rintro x ⟨ag, inf, Lx, cl⟩
    have ξκ : place x < typeLT Ω := typein_lt_type _ x
    have w : Wt (fam U) (typeLT Ω) (place x) d P := ⟨lst, mP, sub, cl⟩
    rw [rl_iff eP Lx, eK]
    constructor
    · rintro (⟨ξ, -, -, e, p, c', w', e1, h⟩ | ⟨s, -, -, e1⟩)
      · obtain ⟨e1, e2⟩ := pair_iff.mp e1
        obtain ⟨e4, e3⟩ := pair_iff.mp e2
        obtain rfl := Ordinal.toZFSet_injective e1
        obtain rfl := Tru.gc_inj e3
        obtain ⟨W, dW, J, j1, s, j2, j3, ⟨q0, j4, j5⟩, j6⟩ := exists_col_hull U ξκ w
        obtain ⟨m, l, k, q⟩ := trace_of U inf lst κd j1 s j2 j3 j4 j5
        obtain ⟨W', dW', s', m', l', k', -⟩ := trace_down U inf ξκ w'
        have h := (k' c).mp h
        rw [← e4] at m' l' h
        have k := k c
        have o := (ord_mem (V := W) dW _).mpr s.lt
        have o' := (ord_mem (V := W') dW' _).mpr s'.lt
        have R' := rc_of_phi U Sκ eK eP Lx s' (v := ![⟨_, o'⟩, ⟨_, m'⟩]) rfl rfl ((self s'.limit ⟨_, o'⟩ ⟨_, m'⟩).mp h).1
        obtain ⟨rfl, h1, h2⟩ := same_pair (fun y hy hy' => ag W dW J j1 s j2 j3 ⟨q0, j4, j5⟩ j6 _ _ s' R' y hy hy') s s' m m' l l'
        refine k.mpr ?_
        obtain ⟨φ', hφ'⟩ := uf_evv.{u} c 3
        have a1 := hφ' W dW s.limit ![⟨_, o⟩, ⟨_, m⟩, ⟨_, gm s.limit⟩]
        have a2 := hφ' W' dW s.limit ![⟨_, o'⟩, ⟨_, m'⟩, ⟨_, gm s.limit⟩]
        exact (a1.trans ((Tru.in_same h1 h2 φ' _ _ fun i => by fin_cases i <;> rfl).trans a2.symm)).mpr h
      · have := (pair_iff.mp e1).1
        have : place x = (∅ : ZFSet.{u}).rank := by rw [← this, Ordinal.rank_toZFSet]
        rw [ZFSet.rank_empty] at this
        exact absurd (omega0_pos.trans_le inf) (this ▸ lt_irrefl _)
    · intro h
      exact .inl ⟨_, ξκ, inf, d, P, c, w, rfl, h⟩
  have big := Filter.inter_mem G (closure_ae U (fam U) d P)
  by_cases h : ev (fam U) (lz (fam U) d) c (ZFSet.pair (vt ![(typeLT Ω).toZFSet, P]) (gc c))
  · refine (self0.mp h).2 ?_
    obtain ⟨b1, l1, m1⟩ := gen_lim Ld mP
    obtain ⟨b2, l2, m2⟩ := gen_lim Ld (gm (V := fam U) Ld)
    let b := max (max b1 b2) (Order.succ (typeLT Ω))
    have bd : b < d := max_lt (max_lt l1 l2) (Ld.succ_lt κd)
    have n1 : P ∈ Lev (fam U) b := lev_mono ((le_max_left _ _).trans (le_max_left _ _)) m1
    have n2 : gc c ∈ Lev (fam U) b := lev_mono ((le_max_right _ _).trans (le_max_left _ _)) m2
    have n3 : (typeLT Ω).toZFSet ∈ Lev (fam U) b := (ord_mem _ _).mpr ((Order.lt_succ _).trans_le (le_max_right _ _))
    obtain ⟨u, hu, eu⟩ := Dl.cut (V := fam U) (a := b) (Q := fun ξ => ξ ∈ (typeLT Ω).toZFSet ∧ Rl (ZV (fam U)) P ξ (gc c)) ((Dl.memc n3 0).and
      ((((((bd_rl.{u+1}.dl (V := fam U) b).rename (![1, 0, 2] : Fin 3 → Fin 3)).fix (⟨_, n2⟩ : Lev (fam U) b)).fix (⟨_, n1⟩ : Lev (fam U) b))).congr fun v => Iff.rfl))
    refine ⟨⟨u, lev_mono (Ld.succ_lt bd).le hu⟩, ⟨fun z hz => ((eu z).mp hz).2.1, Filter.mem_of_superset big fun x hx => ?_⟩, fun ξ hξ => ((eu ξ).mp hξ).2.2⟩
    have m : (place x).toZFSet ∈ (typeLT Ω).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ x)
    exact (eu _).mpr ⟨lev_transitive (V := fam U) b _ n3 _ m, m, (key x hx).mpr h⟩
  · obtain ⟨u, hu, k⟩ := not_not.mp fun no => h (self0.mpr ⟨top, no⟩)
    obtain ⟨x, hx, h1⟩ := U.U.nonempty_of_mem (Filter.inter_mem big hu.2)
    exact h ((key x hx).mp (k _ h1))

/-- **The disagreement with V is found in L_d[V]**, if d is the least long ordinal such that the traces with S are in L_d[V]. -/
theorem disagree_bound (rows : ∀ a < typeLT Ω, row S (typeLT Ω) a ∈ fam U) {d : Ordinal.{u}} (lst : Lst (fam U) (typeLT Ω) d P) (mP : P ∈ Lev (fam U) d) :
    ∃ W d' y, Bad U W d' y ∧ Rk S (typeLT Ω) W d' ∧ y ∈ Lev (fam U) d := by
  have ld := lst.1
  have d0 : 0 < d := pos_of_gt (rank_lt mP)
  have κd := ld.lt d0
  have Ld := (ld.ample.closed d0).limit
  have tV := lev_transitive (V := fam U) d
  have hV := (fam_normal U 0).sub
  -- the data at almost all ξ
  have h : ∀ᶠ x in (U.U : Filter Ω), ∃ q : Set ZFSet.{u} × Ordinal.{u} × ZFSet.{u} × ZFSet.{u}, (SmL q.1 (place x) q.2.1 ∧ LongC (place x) q.2.1) ∧ Rc S (place x) q.1 q.2.1 ∧
      q.2.2.1 ∈ Lev q.1 q.2.1 ∧ q.2.2.1 = tr q.2.2.2 (place x) ∧ q.2.2.2 ⊆ (typeLT Ω).toZFSet ∧ q.2.2.2 ∈ Sp (Gs (fam U) (typeLT Ω) d P (place x)) ∧ (q.2.2.1 ∈ q.1 ↔ q.2.2.2 ∉ fam U) := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.mpr (no_agr_tr U Sκ eK eP rows lst mP)] with x hx
    have hx : ¬ AgT U S P d x := hx
    unfold AgT at hx
    push Not at hx
    obtain ⟨W, dW, J, j1, s, j2, j3, -, j6, W', d', s', R', y, m, m', k⟩ := hx
    have k : ¬ (y ∈ W ↔ y ∈ W') := by tauto
    have κW : (place x).toZFSet ∈ Lev W dW := (ord_mem _ _).mpr s.lt
    have LW := (s.long.ample.closed (pos_of_gt s.lt)).limit
    -- y is a subset of ξ
    have yξ : y ⊆ (place x).toZFSet := by
      by_cases h : y ∈ W
      · exact s.normal.sub _ h
      · exact s'.normal.sub _ (by tauto)
    let T : Set ZFSet.{u} := insert y ((fun a => row S (place x) a) '' Iio (place x))
    have sT : ∀ t ∈ T, t ⊆ (place x).toZFSet := by
      rintro t (rfl | ⟨a, -, rfl⟩)
      · exact yξ
      · exact row_sub
    have cT : #T ≤ Cardinal.lift.{u+1} (place x).card := by
      have inf : ℵ₀ ≤ Cardinal.lift.{u+1} (place x).card := by rw [Cardinal.aleph0_le_lift]; simpa using Ordinal.card_le_card s.inf.le
      refine Cardinal.mk_insert_le.trans ((add_le_add_left (Cardinal.mk_image_le.trans (Cardinal.mk_Iio_ordinal _).le) _).trans ?_)
      exact (Cardinal.add_le_max _ _).trans (max_le (max_le le_rfl (Cardinal.one_le_aleph0.trans inf)) inf)
    obtain ⟨W₂, d₂, s2, l2, h2⟩ := shrink_keep s' (T := T) (by rintro t (rfl | ⟨a, ha, rfl⟩); exacts [m', (R' a ha).1]) sT cT
    have ra (a) (ha : a < place x) : row S (place x) a ∈ T := .inr ⟨a, ha, rfl⟩
    have eJ : (J ⟨_, κW⟩).1 = (typeLT Ω).toZFSet := j2 _ rfl
    refine ⟨⟨W₂, d₂, y, (J ⟨y, m⟩).1⟩, ⟨s2, l2⟩, fun a ha => ⟨(h2 _ (ra a ha)).1, (h2 _ (ra a ha)).2.mpr (R' a ha).2⟩, (h2 y (.inl rfl)).1, ?_, ?_, j6 _, ?_⟩
    · -- y is the part of J y below ξ
      ext z
      rw [mem_tr]
      constructor
      · intro hz
        have hzξ := yξ hz
        have r : z.rank < place x := rank_mem_ord hzξ
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hzξ
        obtain ⟨z', e1, e2⟩ := j3 ⟨o.toZFSet, (ord_mem _ _).mpr ((ho.trans (typein_lt_type _ x)).trans κd)⟩ r
        have := (j1.mem z' ⟨y, m⟩).mp (by rw [e1]; exact hz)
        rw [e2] at this; exact ⟨this, r⟩
      · rintro ⟨hz, r⟩
        obtain ⟨z', e1, e2⟩ := j3 ⟨z, tV _ (J ⟨y, m⟩).2 _ hz⟩ r
        have := (j1.mem z' ⟨y, m⟩).mpr (by rw [e2]; exact hz)
        rw [e1] at this; exact this
    · -- a subset of ξ is sent to a subset of κ
      have us : UF.{u} 2 fun V δ v => ∀ z : Lev V δ, z.1 ∈ (v 0).1 → z.1 ∈ (v 1).1 := UF.all (Q := fun V δ (v : Fin 2 → Lev V δ) (z : Lev V δ) => z.1 ∈ (v 0).1 → z.1 ∈ (v 1).1) ((UF.mem 2 0).imp (UF.mem 2 1))
      have := (j1.uf LW Ld us ![⟨y, m⟩, ⟨_, κW⟩]).mp fun z hz => yξ hz
      have this : ∀ z : Lev (fam U) d, z.1 ∈ (J ⟨y, m⟩).1 → z.1 ∈ (J ⟨_, κW⟩).1 := this
      rw [eJ] at this
      exact fun z hz => this ⟨z, tV _ (J ⟨y, m⟩).2 _ hz⟩ hz
    · have := j1.big ⟨y, m⟩
      have e := (h2 y (.inl rfl)).2
      change y ∈ W₂ ↔ (J ⟨y, m⟩).1 ∉ fam U
      rw [e, ← this]; tauto
  haveI : Nonempty (Set ZFSet.{u} × Ordinal.{u} × ZFSet.{u} × ZFSet.{u}) := ⟨⟨∅, 0, ∅, ∅⟩⟩
  obtain ⟨q, hq⟩ := h.choice
  obtain ⟨Y, hY⟩ := fix_ae U (hq.mono fun x h => h.2.2.2.2.2.1)
  obtain ⟨W', d', s, l, t⟩ := exists_lim U (W := fun x => (q x).1) (d := fun x => (q x).2.1) (hq.mono fun x h => h.1)
  have Lκ : Order.IsSuccLimit (typeLT Ω) := by obtain ⟨θ, r, hθ, eθ⟩ := fam_card U; rw [← eθ]; exact isSuccLimit_ord hθ.le
  -- the limit of parts of one set
  have lim {t' : Ω → ZFSet.{u}} {Z : ZFSet.{u}} (hZ : Z ⊆ (typeLT Ω).toZFSet) (e : ∀ᶠ x in (U.U : Filter Ω), ∀ b < x, (place b).toZFSet ∈ t' x ↔ (place b).toZFSet ∈ Z) (z : ZFSet.{u}) : (∃ b : Ω, z = (place b).toZFSet ∧ ∀ᶠ x in (U.U : Filter Ω), (place b).toZFSet ∈ t' x) ↔ z ∈ Z := by
    constructor
    · rintro ⟨b, rfl, h⟩
      obtain ⟨x, h1, h2, h3⟩ := (h.and (e.and (U.tail b))).exists
      exact (h2 b h3).mp h1
    · intro hz
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hZ hz)
      obtain ⟨b, rfl⟩ := place_onto (A := Ω) ho
      refine ⟨b, rfl, ?_⟩
      filter_upwards [e, U.tail b] with x h1 h2
      exact (h1 b h2).mpr hz
  have R : Rk S (typeLT Ω) W' d' := by
    intro a ha
    obtain ⟨a, rfl⟩ := place_onto (A := Ω) ha
    have R : ∀ᶠ x in (U.U : Filter Ω), row S (place x) (place a) ∈ Lev (q x).1 (q x).2.1 ∧ row S (place x) (place a) ∈ (q x).1 := by
      filter_upwards [hq, U.tail a] with x h1 h2; exact h1.2.1 _ (place_lt.mpr h2)
    obtain ⟨y, m, h1, h2⟩ := t (fun x => row S (place x) (place a)) (R.mono fun x h => ⟨h.1, row_sub⟩)
    have e : y = row S (typeLT Ω) (place a) := ZFSet.ext fun z => (h1 z).trans (lim row_sub (Filter.Eventually.of_forall fun x b hb => by
      rw [mem_row, mem_row]
      exact and_congr_left fun _ => iff_of_true (Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hb)) (Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ b))) z)
    exact e ▸ ⟨m, h2.mpr (R.mono fun x h => h.2)⟩
  obtain ⟨x0, hx0, ex0⟩ := (hq.and hY).exists
  have Yκ : Y ⊆ (typeLT Ω).toZFSet := ex0 ▸ hx0.2.2.2.2.1
  have Yd : Y ∈ Lev (fam U) d := by
    obtain ⟨_, _, _, h, -⟩ := ex0 ▸ hx0.2.2.2.2.2.1; exact h
  obtain ⟨y, m, h1, h2⟩ := t (fun x => (q x).2.2.1) (hq.mono fun x h => ⟨h.2.2.1, by rw [h.2.2.2.1]; intro z hz; obtain ⟨hz, r⟩ := mem_tr.mp hz; obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (h.2.2.2.2.1 hz); rw [Ordinal.rank_toZFSet] at r; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr r⟩)
  have e : y = Y := ZFSet.ext fun z => (h1 z).trans (lim Yκ (by
    filter_upwards [hq, hY] with x h1 h2 b hb
    rw [h1.2.2.2.1, h2, mem_tr, Ordinal.rank_toZFSet]
    exact and_iff_left (place_lt.mpr hb)) z)
  subst e
  have k : y ∈ W' ↔ y ∉ fam U := by
    rw [h2]
    constructor
    · intro h
      obtain ⟨x, k1, k2, k3⟩ := (h.and (hq.and hY)).exists
      rw [← k3]; exact k2.2.2.2.2.2.2.mp k1
    · intro h
      filter_upwards [hq, hY] with x k2 k3
      exact k2.2.2.2.2.2.2.mpr (by rw [k3]; exact h)
  have Ld' : Order.IsSuccLimit d' := (l.ample.closed (pos_of_gt s.lt)).limit
  rcases le_total d d' with le | le
  · -- d ≤ d': y or its complement
    by_cases h : y ∈ fam U
    · have kW : (typeLT Ω).toZFSet ∈ Lev W' d' := (ord_mem _ _).mpr s.lt
      have kV : (typeLT Ω).toZFSet ∈ Lev (fam U) d := (ord_mem _ _).mpr κd
      have mV := lev_sdiff Ld kV Yd
      exact ⟨W', d', _, ⟨s, l, lev_sdiff Ld' kW m, lev_mono le mV, (s.normal.ultra y m Yκ).resolve_left fun h' => k.mp h' h, not_both (fam_normal U d) Ld κd Yd h⟩, R, mV⟩
    · exact ⟨W', d', y, ⟨s, l, m, lev_mono le Yd, k.mpr h, h⟩, R, Yd⟩
  · obtain ⟨z, h1, h2, h3, h4⟩ := first_common s.normal (fam_normal U d') Ld' s.lt m (by tauto)
    exact ⟨W', d', z, ⟨s, l, h1, h2, h3, h4⟩, R, lev_mono le h2⟩

end Main

end Mny
end LogicUnity.CrossRepo.MainCoitPart
