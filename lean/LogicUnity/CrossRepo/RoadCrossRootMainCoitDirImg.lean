import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirSem

/-!
# A transitive image of L_δ[V] is again a level

δ is a closed limit of closed ordinals, V ⊆ P(κ), κ < δ. T is a transitive class of sets, V' ⊆ T, and j : L_δ[V] → T keeps bounded formulas in ∈
and V, V' in both directions. Each element of T is an element of some j(x).

`image_level`: **then T = L_δ'[V'] for a closed limit δ' of closed ordinals**, j(κ) = κ' is an ordinal below δ', and V' ⊆ P(κ').
`image_sets`: j sends L_D[V] to L_{j(D)}[V'] for each closed D between κ and δ. `image_normal`: if V is normal for the sets and functions in L_δ[V],
then V' is normal on κ' for the sets and functions in L_δ'[V'].

Where δ is used: `exists_src` puts truth and names for the levels below a closed D < δ into L_δ[V]. This needs a closed D above each b < δ, and room
of the length D·D above D.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
namespace Dir
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### The numbering of pairs satisfies `NpX` -/

theorem np_of_par {X : Set ZFSet.{u}} (t : Trans' X) {D : Ordinal.{u}} (hc : Closed D) {P d : X} (e : d.1 = D.toZFSet) (hP : Par P D) : NpX X P d := by
  have dX : D.toZFSet ∈ X := e ▸ d.2
  have oX {x : Ordinal.{u}} (hx : x < D) : x.toZFSet ∈ X := ord_in t dX hx
  have pX {x y : Ordinal.{u}} (hx : x < D) (hy : y < D) : PrX X P ⟨_, oX hx⟩ ⟨_, oX hy⟩ ⟨_, oX (hc.pr hx hy)⟩ := (prx' t hP hx hy).mpr rfl
  refine ⟨by rw [e]; exact ZFSet.isOrdinal_toZFSet D, by rw [e]; exact (limX_iff t dX).mpr hc.1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨a, _⟩ ha ⟨b, _⟩ hb
    rw [e] at ha hb
    obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨b, hb', rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    exact ⟨⟨_, oX (hc.pr ha' hb')⟩, by rw [e]; exact zmem.mpr (hc.pr ha' hb'), (limX_iff t (oX (hc.pr ha' hb'))).mpr (lim_pr a b), pX ha' hb'⟩
  · intro x y x' y' p p' q q' e1 e2 m m' l
    obtain ⟨a1, h1, a2, h2, k1, k2, k3⟩ := (prx t hP (a := x) (b := y) (p := p)).mp ⟨q, e1, m⟩
    obtain ⟨b1, h1', b2, h2', k1', k2', k3'⟩ := (prx t hP (a := x') (b := y') (p := p')).mp ⟨q', e2, m'⟩
    rw [k1, k2, k1', k2', gz_iff] at l
    rw [k3, k3', zmem]
    have l := (key_lt (a1, a2) (b1, b2)).mpr l
    rw [← g_pr a1 a2, ← g_pr b1 b2] at l
    refine not_le.mp fun c => ?_
    rcases c.lt_or_eq with c | c
    · exact lt_asymm l (g_mono (lim_pr b1 b2) c)
    · rw [c] at l; exact lt_irrefl _ l
  · rintro ⟨p, hp⟩ h l
    rw [e] at h
    obtain ⟨p, hp', rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    have l := (limX_iff t hp).mp l
    refine ⟨⟨_, oX (pi1_bd hp')⟩, by rw [e]; exact zmem.mpr (pi1_bd hp'), ⟨_, oX (pi2_bd hp')⟩, by rw [e]; exact zmem.mpr (pi2_bd hp'), ?_⟩
    exact (prx' t hP (pi1_bd hp') (pi2_bd hp')).mpr (congrArg Ordinal.toZFSet (pr_unique l rfl rfl))
  · intro a b p p' h h'
    obtain ⟨x, hx, y, hy, k1, k2, k3⟩ := (prx t hP).mp h
    obtain ⟨x', hx', y', hy', k1', k2', k3'⟩ := (prx t hP).mp h'
    rw [k1] at k1'; rw [k2] at k2'
    obtain rfl := Ordinal.toZFSet_injective k1'
    obtain rfl := Ordinal.toZFSet_injective k2'
    exact Subtype.ext (k3.trans k3'.symm)
  · intro z hz
    obtain ⟨x, hx, y, hy, k⟩ := (hP z.1).mp hz
    have m := (hP _).mpr ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨_, oX hx⟩, by rw [e]; exact zmem.mpr hx, ⟨_, oX hy⟩, by rw [e]; exact zmem.mpr hy, ⟨_, oX (hc.pr hx hy)⟩, by rw [e]; exact zmem.mpr (hc.pr hx hy),
      (limX_iff t (oX (hc.pr hx hy))).mpr (lim_pr x y), ⟨_, fst_mem t m⟩, rfl, k⟩

/-! ### Truth and names in L_δ[V] -/

theorem Tw.congr {W : ZFSet.{u} → Prop} {D : Ordinal.{u}} (hc : Closed D) {Rl Rl' : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop} {n : Ordinal.{u} → ZFSet.{u}}
    (h : Tw W D Rl n) (k : ∀ b < D, ∀ e < D, ∀ w < D, Rl' b e w ↔ Rl b e w) : Tw W D Rl' n where
  nm a ha y := by
    rw [h.nm a ha]
    refine exists_congr fun c => and_congr_right fun hc' => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact (k _ (pi1_bd ha) _ (pi1_bd (pi2_bd ha)) _ (hc.pr (pi2_bd (pi2_bd ha)) hc')).symm
  tr b hb e he w hw := by
    have c1 := pi1_bd (pi1_bd he)
    have c2 := pi2_bd (pi1_bd he)
    have w1 := pi1_bd hw
    rw [k b hb e he w hw, h.tr b hb e he w hw]
    refine and_congr_right fun _ => ?_
    unfold SC
    refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))))))
    · exact and_congr_right fun _ => (imp_congr (k b hb _ c1 w hw) (k b hb _ c2 w hw)).symm
    · exact and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun ha => imp_congr_right fun _ => (k b hb _ c1 _ (hc.pr hw ha)).symm
    · exact and_congr_right fun _ => (k b hb _ c1 _ w1).symm
    · exact and_congr_right fun _ => (k b hb _ c1 _ (hc.pr (pi1_bd w1) (pi2_bd hw))).symm

/-- Finitely many elements of L_δ[V] are in one limit level. -/
theorem one_level {V : Set ZFSet.{u}} {δ : Ordinal.{u}} (hL : Lims δ) (h0 : 0 < δ) {m : ℕ} (f : Fin m → ZFSet.{u}) (hf : ∀ i, f i ∈ Lev V δ) :
    ∃ σ < δ, Order.IsSuccLimit σ ∧ ∀ i, f i ∈ Lev V σ := by
  have : ∃ b < δ, ∀ i, f i ∈ Lev V b := by
    induction m with
    | zero => exact ⟨0, h0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨b, h1, h2⟩ := ih (fun i => f i.castSucc) fun i => hf _
      obtain ⟨b', h3, h4⟩ := lev_lt (hL.limit h0) (hf (Fin.last m))
      exact ⟨max b b', max_lt h1 h3, Fin.forall_fin_succ'.mpr ⟨fun i => lev_mono (le_max_left _ _) (h2 i), lev_mono (le_max_right _ _) h4⟩⟩
  obtain ⟨b, h1, h2⟩ := this
  obtain ⟨σ, h3, h4, h5⟩ := hL b h1
  exact ⟨σ, h4, h5, fun i => lev_mono h3.le (h2 i)⟩

/-- The numbering of the pairs below D is a set of L_δ[V]. -/
theorem par_mem {V : Set ZFSet.{u}} {κ δ D : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hδ : Closed δ) (hc : Closed D) (h : D < δ) :
    ∃ P ∈ Lev V δ, ∀ z, z ∈ P ↔ ∃ x < D, ∃ y < D, z = ZFSet.pair (ZFSet.pair x.toZFSet y.toZFSet) (pr x y).toZFSet := by
  let a := D + 2
  have h2 : a < δ := by exact_mod_cast hδ.nat h 2
  let N := low κ V
  have ta := lev_transitive (V := cls N) a
  have da : D ≤ a := le_self_add
  have LD := hc.limit
  have R := dt_dl (N := N) hc (le_refl a) (Q := fun v : Fin 3 → Iio D => (v 2).1 = pr (v 0).1 (v 1).1)
      (Dt.eq (.proj 2 fun _ => rfl) (Fnc.pr hc (.proj 0 fun _ => rfl) (.proj 1 fun _ => rfl)))
  let P (z : ZFSet.{u}) : Prop := ∃ x < D, ∃ y < D, z = ZFSet.pair (ZFSet.pair x.toZFSet y.toZFSet) (pr x y).toZFSet
  have ordd {x : Ordinal.{u}} (hx : x < D) : x.toZFSet ∈ Lev (cls N) D := (ord_mem _ _).mpr hx
  have DP : Dl (cls N) (Lev (cls N) a) 1 fun v => P (v 0).1 := by
    refine (Df.exN (n := 1) (k := 4) (R := fun v => (v 0).1 = ZFSet.pair (v 4).1 (v 3).1 ∧ (v 4).1 = ZFSet.pair (v 1).1 (v 2).1 ∧
      ∃ w : Fin 3 → Iio D, (∀ i, (v (![1, 2, 3] i)).1 = (w i).1.toZFSet) ∧ (w 2).1 = pr (w 0).1 (w 1).1)
      ((Dl.pair ta _ _ _).and ((Dl.pair ta _ _ _).and (R.rename ![1, 2, 3])))).congr fun v => ?_
    constructor
    · rintro ⟨x, hx, y, hy, e⟩
      have h3 := pair_lim LD (ordd hx) (ordd hy)
      have hp := hc.pr hx hy
      refine ⟨![⟨_, lev_mono da (ordd hx)⟩, ⟨_, lev_mono da (ordd hy)⟩, ⟨_, lev_mono da (ordd hp)⟩, ⟨_, lev_mono da h3⟩], e, rfl, ![⟨x, hx⟩, ⟨y, hy⟩, ⟨_, hp⟩], ?_, rfl⟩
      exact Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨x, e1, e2, w, e3, e4⟩
      refine ⟨(w 0).1, (w 0).2, (w 1).1, (w 1).2, ?_⟩
      have h0 : (x 0).1 = (w 0).1.toZFSet := e3 0
      have h1 : (x 1).1 = (w 1).1.toZFSet := e3 1
      have h2 : (x 2).1 = (w 2).1.toZFSet := e3 2
      have e1 : (v 0).1 = ZFSet.pair (x 3).1 (x 2).1 := e1
      have e2 : (x 3).1 = ZFSet.pair (x 0).1 (x 1).1 := e2
      rw [e1, e2, h0, h1, h2, e4]
  obtain ⟨G, hG, kG⟩ := Dl.cut (Q := P) DP
  rw [lev_low hV] at hG
  exact ⟨G, lev_mono (hδ.limit.succ_lt h2).le hG, fun z => (kG z).trans (and_iff_right_of_imp fun ⟨x, hx, y, hy, e⟩ =>
    e ▸ lev_mono da (pair_lim LD (pair_lim LD (ordd hx) (ordd hy)) (ordd (hc.pr hx hy))))⟩

/-- **Truth and names for L_D[V] are in L_δ[V].** -/
theorem exists_src {V : Set ZFSet.{u}} {κ δ D : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hδ : LimC δ) (hc : Closed D) (hκ : κ < D) (hD : D < δ) :
    ∃ σ < δ, Order.IsSuccLimit σ ∧ ∃ P A G d B k : Lev V σ, d.1 = D.toZFSet ∧ k.1 = κ.toZFSet ∧ (∀ y, y ∈ B.1 ↔ y ∈ Lev V D) ∧ NpX (Lev V σ) P d ∧
      SmX V (Lev V σ) P A G d B k := by
  have LE := hδ.1.limit
  obtain ⟨B₀, h3, h4, hB₀⟩ := hδ.2 D hD
  have lB : B₀ ∈ LS D := ⟨hB₀.limit, h3⟩
  obtain ⟨eo, he, hEo⟩ := exists_eo (N := low κ V) hc
  obtain ⟨P, hP, kP⟩ := par_mem hV hδ.1 hc hD
  obtain ⟨A, hA, kA⟩ := truth_set (N := low κ V) hc he lB
  rw [lev_low hV] at hA
  have hA : A ∈ Lev V δ := lev_mono (LE.succ_lt (lv_hi hδ.1 h4 (hδ.1.mul hD hD))).le hA
  obtain ⟨G, g⟩ := names_at hV hδ.1 hc lB h4 he hEo
  obtain ⟨B, hB, kB⟩ := lev_set V D
  have oδ {x : Ordinal.{u}} (hx : x < δ) : x.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr hx
  obtain ⟨σ, h5, h6, h7⟩ := one_level hδ.lims (pos_of_gt hD) ![P, A, G, D.toZFSet, B, κ.toZFSet] (by
    intro i; fin_cases i
    exacts [hP, hA, g.mem, oδ hD, lev_mono (LE.succ_lt hD).le hB, oδ (hκ.trans hD)])
  have t := lev_transitive (V := V) σ
  have Dσ : D < σ := (ord_mem _ _).mp (h7 3)
  have kP' : Par (⟨P, h7 0⟩ : Lev V σ) D := kP
  refine ⟨σ, h5, h6, ⟨P, h7 0⟩, ⟨A, h7 1⟩, ⟨G, h7 2⟩, ⟨_, h7 3⟩, ⟨B, h7 4⟩, ⟨_, h7 5⟩, rfl, rfl, kB, np_of_par t hc rfl kP', ?_⟩
  have into {a : Ordinal.{u}} (ha : a < D) : nam (low κ V) D eo a ∈ Lev V D := (g.onto D le_rfl _).mpr ⟨a, ha, pi1_bd ha, rfl⟩
  refine (smx t hc rfl kP' rfl).mpr ⟨nam (low κ V) D eo, fun a ha => ⟨lev_mono Dσ.le (into ha), fun x => ?_⟩, fun a ha => ?_, ?_, fun y => ?_⟩
  · change ZFSet.pair a.toZFSet x.1 ∈ G ↔ _
    rw [g.pair_iff]
    exact ⟨fun ⟨o, _, h1, h2⟩ => by rw [Ordinal.toZFSet_injective h1]; exact h2, fun h => ⟨a, ha, rfl, h⟩⟩
  · obtain ⟨y, hy, ky⟩ := Dl.cut (V := V) (a := D) (Q := fun z => z ∈ nam (low κ V) D eo a ∧ z ∈ κ.toZFSet)
      ((Dl.memc (into ha) 0).and (Dl.memc ((ord_mem _ _).mpr hκ) 0))
    exact ⟨⟨y, lev_mono (h6.succ_lt Dσ).le hy⟩, fun z => (ky z.1).trans (and_iff_right_of_imp fun h => lev_transitive (V := V) D _ (into ha) _ h.1)⟩
  · refine (tw_tru hc he hEo).congr hc fun b hb e h w hw => ?_
    change (pr (pr b e) w).toZFSet ∈ A ↔ _
    rw [kA]
    constructor
    · rintro ⟨z, _, w', h1, h2⟩
      obtain ⟨rfl, rfl⟩ := pr_inj (Ordinal.toZFSet_injective h2); exact h1
    · intro h1; exact ⟨_, hc.pr hb h, _, h1, rfl⟩
  · exact (kB y).trans ((g.onto D le_rfl y).trans (exists_congr fun a => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, pi1_bd h.1, h.2⟩⟩))

/-! ### The image -/

section Image
variable {V V' T : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hδ : LimC δ) (hκ : κ < δ)
variable (tT : Trans' T) (hT : V' ⊆ T) {j : Lev V δ → T} (hj : Bdd V V' j) (cof : ∀ y : T, ∃ x, y.1 ∈ (j x).1)

/-- An ordinal below δ as an element of L_δ[V]. -/
noncomputable def od (V : Set ZFSet.{u}) {δ x : Ordinal.{u}} (h : x < δ) : Lev V δ := ⟨x.toZFSet, (ord_mem _ _).mpr h⟩

include hδ in
theorem closed_above {x y : Ordinal.{u}} (hx : x < δ) (hy : y < δ) : ∃ D < δ, x < D ∧ y < D ∧ Closed D := by
  obtain ⟨D, h1, h2, h3⟩ := hδ.2 _ (max_lt hx hy)
  exact ⟨D, h2, (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1, h3⟩

include hj cof hT hV in
theorem image_sub : ∀ x ∈ V', x ⊆ (j (od V hκ)).1 := by
  intro x hx
  obtain ⟨y, hy⟩ := cof ⟨x, hT hx⟩
  have b : Bd.{u+1} 2 fun S v => ∀ x, S.E x (v 0) → S.P x → ∀ z, S.E z x → S.E z (v 1) := by bdf
  exact fun z hz => (hj.bd b ![y, od V hκ]).mp (fun x _ h z hz => hV x h hz) x hy hx z hz

include hV hδ hj cof hT in
/-- The image of a closed D and of L_D[V]. -/
theorem image_pre {D : Ordinal.{u}} (hc : Closed D) (hκD : κ < D) (hD : D < δ) : ∃ D' κ' : Ordinal.{u}, (j (od V hD)).1 = D'.toZFSet ∧
    (j (od V hκ)).1 = κ'.toZFSet ∧ κ' < D' ∧ Closed D' ∧ ∀ B : Lev V δ, (∀ y, y ∈ B.1 ↔ y ∈ Lev V D) → ∀ y, y ∈ (j B).1 ↔ y ∈ Lev V' D' := by
  have LE := hδ.1.limit
  obtain ⟨σ, h1, h2, src⟩ := exists_src hV hδ hc hκD hD
  obtain ⟨X₀, hX₀, kX⟩ := lev_set V σ
  let X : Lev V δ := ⟨X₀, lev_mono (LE.succ_lt h1).le hX₀⟩
  have eX : Lev V σ = {z | z ∈ X.1} := Set.ext fun z => (kX z).symm
  have tX : Trans' {z | z ∈ X.1} := eX ▸ lev_transitive σ
  rw [eX] at src
  obtain ⟨P, A, G, d, B, k, ed, ek, kB, np, sm⟩ := src
  have up (z : {z | z ∈ X.1}) : z.1 ∈ Lev V δ := lev_transitive (V := V) δ _ X.2 _ z.2
  have q1 := (ud_np.transfer hj tX (fun i => ⟨(![P, d] i).1, up _⟩) fun i => (![P, d] i).2).mp np
  have q2 := (ud_sm.transfer hj tX (fun i => ⟨(![P, A, G, d, B, k] i).1, up _⟩) fun i => (![P, A, G, d, B, k] i).2).mp sm
  have e1 : (⟨d.1, up d⟩ : Lev V δ) = od V hD := Subtype.ext ed
  have e2 : (⟨k.1, up k⟩ : Lev V δ) = od V hκ := Subtype.ext ek
  have kd : (j (od V hκ)).1 ∈ (j (od V hD)).1 := hj.mem.mp (zmem.mpr hκD)
  have tX' := hj.trans tX
  obtain ⟨D₁, e3, -, -⟩ := np_closed tX' q1
  have e3 : (j ⟨d.1, up d⟩).1 = D₁.toZFSet := e3
  rw [e1] at e3
  obtain ⟨κ', l, e4⟩ := Ordinal.mem_toZFSet_iff.mp (e3 ▸ kd)
  have hV' : ∀ x ∈ V', x ⊆ κ'.toZFSet := by rw [e4]; exact image_sub hV hκ hT hj cof
  obtain ⟨D', e5, c, h⟩ := sm_level tX' hV' (k := ⟨(j ⟨k.1, up k⟩).1, hj.mem.mp k.2⟩) (by change (j ⟨k.1, up k⟩).1 = _; rw [e2, e4]) q1 q2
  have e5 : (j ⟨d.1, up d⟩).1 = D'.toZFSet := e5
  rw [e1, e3] at e5
  obtain rfl := Ordinal.toZFSet_injective e5
  refine ⟨D₁, κ', e3, e4.symm, l, c, fun B' hB' y => ?_⟩
  have : B' = ⟨B.1, up B⟩ := Subtype.ext (ZFSet.ext fun z => (hB' z).trans (kB z).symm)
  rw [this]; exact h y

theorem limC_of_cofinal {d : Ordinal.{u}} (h0 : 0 < d) (h : ∀ x < d, ∃ c, x < c ∧ c < d ∧ Closed c) : LimC d := by
  refine ⟨⟨lim_of ⟨0, h0, trivial⟩ fun q hq => ?_, fun a ha b hb => ?_⟩, h⟩
  · obtain ⟨c, h1, h2, -⟩ := h q hq; exact ⟨c, h2, h1⟩
  · obtain ⟨c, h1, h2, h3⟩ := h _ (max_lt ha hb)
    obtain ⟨p, h4, h5⟩ := h3.2 a ((le_max_left _ _).trans_lt h1) b ((le_max_right _ _).trans_lt h1)
    exact ⟨p, h4.trans h2, h5⟩

include hV hδ hκ tT hT hj cof in
/-- **A transitive image of L_δ[V] is a level L_δ'[V'].** -/
theorem image_level : ∃ δ' κ' : Ordinal.{u}, LimC δ' ∧ T = Lev V' δ' ∧ κ' < δ' ∧ (j (od V hκ)).1 = κ'.toZFSet ∧ (∀ x ∈ V', x ⊆ κ'.toZFSet) ∧
    (∀ x < δ', ∃ D, ∃ hD : D < δ, κ < D ∧ Closed D ∧ ∃ D' < δ', x < D' ∧ Closed D' ∧ (j (od V hD)).1 = D'.toZFSet) ∧
    ∀ D, ∀ hD : D < δ, κ < D → Closed D → ∃ D' < δ', κ' < D' ∧ Closed D' ∧ (j (od V hD)).1 = D'.toZFSet ∧
      ∀ B : Lev V δ, (∀ y, y ∈ B.1 ↔ y ∈ Lev V D) → ∀ y, y ∈ (j B).1 ↔ y ∈ Lev V' D' := by
  have LE := hδ.1.limit
  let f (x : Iio δ) : Ordinal.{u} := (j (od V x.2)).1.rank
  let δ' : Ordinal.{u} := ⨆ x, f x
  have bdd : BddAbove (range f) := Ordinal.bddAbove_of_small
  -- the image of a closed ordinal
  have im {D : Ordinal.{u}} (hc : Closed D) (hκD : κ < D) (hD : D < δ) := image_pre hV hδ hκ hT hj cof hc hκD hD
  have fD {D D' : Ordinal.{u}} (hD : D < δ) (e : (j (od V hD)).1 = D'.toZFSet) : f ⟨D, hD⟩ = D' := by
    change (j (od V hD)).1.rank = D'; rw [e, Ordinal.rank_toZFSet]
  have mono {x y : Ordinal.{u}} (hx : x < δ) (hy : y < δ) (h : x < y) : f ⟨x, hx⟩ < f ⟨y, hy⟩ :=
    ZFSet.rank_lt_of_mem (hj.mem.mp (zmem.mpr h : (od V hx).1 ∈ (od V hy).1))
  have flt (x : Iio δ) : f x < δ' := (mono x.2 (LE.succ_lt x.2) (Order.lt_succ _)).trans_le (le_ciSup bdd ⟨_, LE.succ_lt x.2⟩)
  -- closed ordinals are cofinal
  have cf (x : Ordinal.{u}) (hx : x < δ') : ∃ D, ∃ hD : D < δ, κ < D ∧ Closed D ∧ ∃ D' < δ', x < D' ∧ Closed D' ∧ (j (od V hD)).1 = D'.toZFSet := by
    haveI : Nonempty (Iio δ) := ⟨⟨κ, hκ⟩⟩
    obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hx
    obtain ⟨D, h1, h2, h3, h4⟩ := closed_above hδ y.2 hκ
    obtain ⟨D', κ', e, -, -, c, -⟩ := im h4 h3 h1
    have := fD h1 e
    exact ⟨D, h1, h3, h4, D', this ▸ flt _, hy.trans (this ▸ mono y.2 h1 h2), c, e⟩
  have h0 : 0 < δ' := pos_of_gt (flt ⟨κ, hκ⟩)
  obtain ⟨D₀, h1, -, h3, h4⟩ := closed_above hδ hκ hκ
  obtain ⟨D₀', κ', e1, e2, l, -, -⟩ := im h4 h3 h1
  have lD (D : Ordinal.{u}) (hD : D < δ) (hκD : κ < D) (hc : Closed D) : ∃ D' < δ', κ' < D' ∧ Closed D' ∧ (j (od V hD)).1 = D'.toZFSet ∧
      ∀ B : Lev V δ, (∀ y, y ∈ B.1 ↔ y ∈ Lev V D) → ∀ y, y ∈ (j B).1 ↔ y ∈ Lev V' D' := by
    obtain ⟨D', κ₁, e3, e4, l', c, h⟩ := im hc hκD hD
    obtain rfl := Ordinal.toZFSet_injective (e2.symm.trans e4)
    exact ⟨D', fD hD e3 ▸ flt _, l', c, e3, h⟩
  have Bs {D : Ordinal.{u}} (hD : D < δ) : ∃ B : Lev V δ, ∀ y, y ∈ B.1 ↔ y ∈ Lev V D := by
    obtain ⟨B, hB, kB⟩ := lev_set V D
    exact ⟨⟨B, lev_mono (LE.succ_lt hD).le hB⟩, kB⟩
  refine ⟨δ', κ', limC_of_cofinal h0 fun x hx => ?_, ?_, l.trans (fD h1 e1 ▸ flt _), e2, ?_, cf, lD⟩
  · obtain ⟨_, _, _, _, D', h1, h2, h3, -⟩ := cf x hx; exact ⟨D', h2, h1, h3⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := cof ⟨y, hy⟩
      obtain ⟨b, hb, h2⟩ := lev_lt LE x.2
      obtain ⟨D, h5, h6, h7, h8⟩ := closed_above hδ hb hκ
      obtain ⟨D', h9, -, -, -, h10⟩ := lD D h5 h7 h8
      obtain ⟨B, kB⟩ := Bs h5
      have tB : Trans' {z | z ∈ B.1} := fun x hx z hz => (kB z).mpr (lev_transitive (V := V) D x ((kB x).mp hx) z hz)
      have xB : x.1 ∈ B.1 := (kB _).mpr (lev_mono h6.le h2)
      exact lev_mono h9.le ((h10 B kB y).mp (hj.trans tB _ (hj.mem.mp xB) y hx))
    · intro hy
      obtain ⟨b, hb, h2⟩ := mem_lev.mp hy
      obtain ⟨D, hD, h5, h6, D', -, h8, -, e⟩ := cf b hb
      obtain ⟨D₁, -, -, -, e', h10⟩ := lD D hD h5 h6
      obtain rfl := Ordinal.toZFSet_injective (e.symm.trans e')
      obtain ⟨B, kB⟩ := Bs hD
      exact tT _ (j B).2 y ((h10 B kB y).mpr (mem_lev.mpr ⟨b, h8, h2⟩))
  · rw [← e2]; exact image_sub hV hκ hT hj cof

end Image

/-! ### Normal measures -/

/-- V is a normal measure on k for the sets and functions in X. -/
def NrX (V X : Set ZFSet.{u}) (k : X) : Prop :=
  (∀ x : X, (∀ w : X, ¬ w.1 ∈ x.1) → ¬ x.1 ∈ V) ∧
  (∀ x y : X, x.1 ∈ V → y.1 ∈ V → ∃ z : X, (∀ w : X, w.1 ∈ z.1 ↔ w.1 ∈ x.1 ∧ w.1 ∈ y.1) ∧ z.1 ∈ V) ∧
  (∀ x : X, (∀ w : X, w.1 ∈ x.1 → w.1 ∈ k.1) → x.1 ∈ V ∨ ∃ z : X, (∀ w : X, w.1 ∈ z.1 ↔ w.1 ∈ k.1 ∧ ¬ w.1 ∈ x.1) ∧ z.1 ∈ V) ∧
  (∀ a : X, a.1 ∈ k.1 → ∃ z : X, (∀ w : X, w.1 ∈ z.1 ↔ w.1 ∈ k.1 ∧ a.1 ∈ w.1) ∧ z.1 ∈ V) ∧
  ∀ f : X, ((∀ p : X, p.1 ∈ f.1 → ∃ a b : X, a.1 ∈ k.1 ∧ b.1 ∈ k.1 ∧ p.1 = ZFSet.pair a.1 b.1) ∧
      ∀ a : X, a.1 ∈ k.1 → ∃ b : X, ZFSet.pair a.1 b.1 ∈ f.1 ∧ ∀ b' : X, ZFSet.pair a.1 b'.1 ∈ f.1 → b'.1 = b.1) →
    (∃ r : X, (∀ w : X, w.1 ∈ r.1 ↔ w.1 ∈ k.1 ∧ ∃ y : X, y.1 ∈ w.1 ∧ ZFSet.pair w.1 y.1 ∈ f.1) ∧ r.1 ∈ V) →
      ∃ a : X, a.1 ∈ k.1 ∧ ∃ s : X, (∀ w : X, w.1 ∈ s.1 ↔ w.1 ∈ k.1 ∧ ZFSet.pair w.1 a.1 ∈ f.1) ∧ s.1 ∈ V

theorem ud_nr : Ud.{u} 1 fun V X v => NrX V X (v 0) := by unfold NrX; udf

theorem ext_in {X : Set ZFSet.{u}} (t : Trans' X) {z : X} {y : ZFSet.{u}} (hy : ∀ w ∈ y, w ∈ X) (h : ∀ w : X, w.1 ∈ z.1 ↔ w.1 ∈ y) : z.1 = y :=
  ZFSet.ext fun w => ⟨fun k => (h ⟨w, t _ z.2 w k⟩).mp k, fun k => (h ⟨w, hy w k⟩).mpr k⟩

theorem func_iff {X : Set ZFSet.{u}} (t : Trans' X) {k f : X} : ((∀ p : X, p.1 ∈ f.1 → ∃ a b : X, a.1 ∈ k.1 ∧ b.1 ∈ k.1 ∧ p.1 = ZFSet.pair a.1 b.1) ∧
      ∀ a : X, a.1 ∈ k.1 → ∃ b : X, ZFSet.pair a.1 b.1 ∈ f.1 ∧ ∀ b' : X, ZFSet.pair a.1 b'.1 ∈ f.1 → b'.1 = b.1) ↔ ZFSet.IsFunc k.1 k.1 f.1 := by
  have r {a b : ZFSet.{u}} (h : ZFSet.pair a b ∈ f.1) : b ∈ X := right_mem t (t _ f.2 _ h)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · obtain ⟨a, b, ha, hb, e⟩ := h1 ⟨p, t _ f.2 p hp⟩ hp
      exact ZFSet.mem_prod.mpr ⟨a.1, ha, b.1, hb, e⟩
    · obtain ⟨b, hb, u⟩ := h2 ⟨a, t _ k.2 a ha⟩ ha
      exact ⟨b.1, hb, fun b' h => u ⟨b', r h⟩ h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun a ha => ?_⟩
    · obtain ⟨a, ha, b, hb, e⟩ := ZFSet.mem_prod.mp (h1 hp)
      exact ⟨⟨a, t _ k.2 a ha⟩, ⟨b, t _ k.2 b hb⟩, ha, hb, e⟩
    · obtain ⟨b, hb, u⟩ := h2 a.1 ha
      exact ⟨⟨b, r hb⟩, hb, fun b' h => u b'.1 h⟩

section Normal
variable {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}}

theorem mem_fiber {f w : ZFSet.{u}} {a : Ordinal.{u}} : w ∈ fiber κ f a ↔ w ∈ κ.toZFSet ∧ ZFSet.pair w a.toZFSet ∈ f := ZFSet.mem_sep
theorem mem_regr {f w : ZFSet.{u}} : w ∈ regr κ f ↔ w ∈ κ.toZFSet ∧ ∃ y ∈ w, ZFSet.pair w y ∈ f := ZFSet.mem_sep
theorem mem_tl {w a : ZFSet.{u}} : w ∈ ZFSet.sep (fun x => a ∈ x) κ.toZFSet ↔ w ∈ κ.toZFSet ∧ a ∈ w := ZFSet.mem_sep

theorem nr_of_normal (H : NormalAt V κ δ) {D : Ordinal.{u}} (hc : Order.IsSuccLimit D) (hκ : κ < D) (hD : D ≤ δ) : NrX V (Lev V D) (od V hκ) := by
  have t := lev_transitive (V := V) D
  have up {x} (h : x ∈ Lev V D) : x ∈ Lev V δ := lev_mono hD h
  have kD := (od V hκ).2
  -- sets that are definable from one element are in the level
  have cut (p : Lev V D) {Q : ZFSet.{u} → Prop} (hQ : ∀ b < D, κ < b → p.1 ∈ Lev V b → Dl V (Lev V b) 1 fun v => Q (v 0).1) {y : ZFSet.{u}}
      (hy : ∀ w, w ∈ y ↔ w ∈ κ.toZFSet ∧ Q w) : y ∈ Lev V D := by
    obtain ⟨b, h1, h2⟩ := lev_lt hc p.2
    have m := max_lt h1 hκ
    have m' := hc.succ_lt m
    obtain ⟨y', h3, h4⟩ := Dl.cut (V := V) (a := Order.succ (max b κ)) (Q := fun w => w ∈ κ.toZFSet ∧ Q w)
      ((Dl.memc ((ord_mem _ _).mpr ((le_max_right _ _).trans_lt (Order.lt_succ _))) 0).and
        (hQ _ m' ((le_max_right _ _).trans_lt (Order.lt_succ _)) (lev_mono ((le_max_left _ _).trans (Order.le_succ _)) h2)))
    have : y = y' := ZFSet.ext fun w => (hy w).trans ((h4 w).trans (and_iff_right_of_imp fun h =>
      lev_transitive (V := V) _ _ ((ord_mem _ _).mpr ((le_max_right b κ).trans_lt (Order.lt_succ _))) w h.1)).symm
    rw [this]; exact lev_mono (hc.succ_lt m').le h3
  have diff (x : Lev V D) : κ.toZFSet \ x.1 ∈ Lev V D := cut x (Q := fun w => ¬ w ∈ x.1) (fun b _ _ h => (Dl.memc h 0).not) fun w => ZFSet.mem_sdiff
  refine ⟨fun x h k => H.empty ?_, fun x y hx hy => ?_, fun x hx => ?_, fun a ha => ?_, fun f hf ⟨r, hr, k⟩ => ?_⟩
  · have : x.1 = ∅ := ZFSet.eq_empty _ |>.mpr fun z hz => h ⟨z, t _ x.2 z hz⟩ hz
    rwa [← this]
  · refine ⟨⟨x.1 ∩ y.1, ?_⟩, fun w => ZFSet.mem_inter, H.inter _ (up x.2) _ (up y.2) hx hy⟩
    obtain ⟨b, h1, h2⟩ := lev_lt hc x.2
    obtain ⟨b', h1', h2'⟩ := lev_lt hc y.2
    obtain ⟨z, h3, h4⟩ := Dl.cut (V := V) (a := max b b') (Q := fun w => w ∈ x.1 ∧ w ∈ y.1)
      ((Dl.memc (lev_mono (le_max_left _ _) h2) 0).and (Dl.memc (lev_mono (le_max_right _ _) h2') 0))
    have : x.1 ∩ y.1 = z := ZFSet.ext fun w => ZFSet.mem_inter.trans ((h4 w).trans (and_iff_right_of_imp fun h =>
      lev_mono (le_max_left _ _) (lev_transitive (V := V) b _ h2 w h.1))).symm
    rw [this]; exact lev_mono (hc.succ_lt (max_lt h1 h1')).le h3
  · rcases H.ultra x.1 (up x.2) fun w hw => hx ⟨w, t _ x.2 w hw⟩ hw with h | h
    · exact .inl h
    · exact .inr ⟨⟨_, diff x⟩, fun w => ZFSet.mem_sdiff, h⟩
  · obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp ha
    refine ⟨⟨ZFSet.sep (fun x => o.toZFSet ∈ x) κ.toZFSet, ?_⟩, fun w => ?_, H.tail o ho⟩
    · refine cut a (Q := fun w => a.1 ∈ w) (fun b _ _ h => (Df.fix (n := 1) (Dl.mem (1 : Fin 2) 0) ⟨a.1, h⟩).congr fun _ => Iff.rfl) fun w => ?_
      rw [← e]; exact ZFSet.mem_sep
    · exact mem_tl.trans (and_congr_right fun _ => by rw [e])
  · have hf' : ZFSet.IsFunc κ.toZFSet κ.toZFSet f.1 := (func_iff t (k := od V hκ)).mp hf
    have er : r.1 = regr κ f.1 := by
      refine ext_in t (fun w hw => t _ kD w (ZFSet.mem_sep.mp hw).1) fun w => (hr w).trans (Iff.trans ?_ mem_regr.symm)
      exact and_congr_right fun hw => ⟨fun ⟨y, h1, h2⟩ => ⟨y.1, h1, h2⟩, fun ⟨y, h1, h2⟩ => ⟨⟨y, t _ w.2 y h1⟩, h1, h2⟩⟩
    rw [er] at k
    obtain ⟨a, ha, h⟩ := H.normal f.1 (up f.2) hf' k
    refine ⟨⟨a.toZFSet, t _ kD _ (zmem.mpr ha)⟩, zmem.mpr ha, ⟨fiber κ f.1 a, ?_⟩, fun w => mem_fiber, h⟩
    refine cut f (Q := fun w => ZFSet.pair w a.toZFSet ∈ f.1) (fun b _ hb h => ?_) fun w => mem_fiber
    exact (Df.fix (n := 1) (Df.fix (n := 2) (Dl.at (lev_transitive (V := V) b) (2 : Fin 3) 0 1) ⟨f.1, h⟩) ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans hb)⟩).congr fun _ => Iff.rfl

/-- If the statement holds in cofinally many levels, then V is normal for the sets and functions in the union. -/
theorem normalAt_of_nr (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hT : V ⊆ Lev V δ) (hδ : Order.IsSuccLimit δ) (hκ : κ < δ)
    (h : ∀ x < δ, ∃ D, ∃ l : κ < D, x < D ∧ D < δ ∧ NrX V (Lev V D) (od V l)) : NormalAt V κ δ := by
  have two {x y : ZFSet.{u}} (hx : x ∈ Lev V δ) (hy : y ∈ Lev V δ) : ∃ D, ∃ l : κ < D, x ∈ Lev V D ∧ y ∈ Lev V D ∧ NrX V (Lev V D) (od V l) := by
    obtain ⟨b, h1, h2⟩ := lev_lt hδ hx
    obtain ⟨b', h1', h2'⟩ := lev_lt hδ hy
    obtain ⟨D, l, h3, -, h4⟩ := h _ (max_lt h1 h1')
    exact ⟨D, l, lev_mono ((le_max_left _ _).trans h3.le) h2, lev_mono ((le_max_right _ _).trans h3.le) h2', h4⟩
  have kδ : κ.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr hκ
  refine ⟨hV, fun e => ?_, fun x hx y hy hx' hy' => ?_, fun x hx hs => ?_, fun a ha => ?_, fun f hf hf' hr => ?_⟩
  · obtain ⟨D, l, h1, -, h2⟩ := two (hT e) (hT e)
    exact h2.1 ⟨_, h1⟩ (fun w => ZFSet.notMem_empty _) e
  · obtain ⟨D, l, h1, h1', h2⟩ := two hx hy
    obtain ⟨z, h3, h4⟩ := h2.2.1 ⟨x, h1⟩ ⟨y, h1'⟩ hx' hy'
    have t := lev_transitive (V := V) D
    rwa [ext_in t (y := x ∩ y) (fun w hw => t _ h1 w (ZFSet.mem_inter.mp hw).1) fun w => (h3 w).trans ZFSet.mem_inter.symm] at h4
  · obtain ⟨D, l, h1, -, h2⟩ := two hx hx
    have t := lev_transitive (V := V) D
    refine (h2.2.2.1 ⟨x, h1⟩ fun w hw => hs hw).imp id ?_
    rintro ⟨z, h3, h4⟩
    rwa [ext_in t (y := κ.toZFSet \ x) (fun w hw => t _ (od V l).2 w (ZFSet.mem_sdiff.mp hw).1) fun w => (h3 w).trans ZFSet.mem_sdiff.symm] at h4
  · obtain ⟨D, l, -, -, h2⟩ := two kδ kδ
    have t := lev_transitive (V := V) D
    obtain ⟨z, h3, h4⟩ := h2.2.2.2.1 ⟨a.toZFSet, (ord_mem _ _).mpr (ha.trans l)⟩ (zmem.mpr ha)
    rwa [ext_in t (y := ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet) (fun w hw => t _ (od V l).2 w (ZFSet.mem_sep.mp hw).1) fun w => (h3 w).trans mem_tl.symm] at h4
  · obtain ⟨D, l, h1, h1', h2⟩ := two hf (hT hr)
    have t := lev_transitive (V := V) D
    obtain ⟨⟨a, ha⟩, h3, s, h4, h5⟩ := h2.2.2.2.2 ⟨f, h1⟩ ((func_iff t (k := od V l)).mpr hf') ⟨⟨_, h1'⟩, fun w => by
      refine mem_regr.trans (and_congr_right fun hw => ?_)
      exact ⟨fun ⟨y, h1, h2⟩ => ⟨⟨y, t _ w.2 y h1⟩, h1, h2⟩, fun ⟨y, h1, h2⟩ => ⟨y.1, h1, h2⟩⟩, hr⟩
    obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp h3
    refine ⟨a, ha', ?_⟩
    rwa [ext_in t (y := fiber κ f a) (fun w hw => t _ (od V l).2 w (ZFSet.mem_sep.mp hw).1) fun w => (h4 w).trans mem_fiber.symm] at h5
end Normal

section Image
variable {V V' T : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : LimC δ) (hκ : κ < δ)
variable (tT : Trans' T) (hT : V' ⊆ T) {j : Lev V δ → T} (hj : Bdd V V' j) (cof : ∀ y : T, ∃ x, y.1 ∈ (j x).1)

include hδ hκ tT hT hj cof in
/-- **The image of a normal measure is a normal measure** on κ' for the sets and functions in L_δ'[V']. -/
theorem image_normal (H : NormalAt V κ δ) : ∃ δ' κ' : Ordinal.{u}, LimC δ' ∧ T = Lev V' δ' ∧ κ' < δ' ∧ (j (od V hκ)).1 = κ'.toZFSet ∧ NormalAt V' κ' δ' := by
  obtain ⟨δ', κ', h1, h2, h3, h4, h5, h6, h7⟩ := image_level H.sub hδ hκ tT hT hj cof
  refine ⟨δ', κ', h1, h2, h3, h4, normalAt_of_nr h5 (h2 ▸ hT) h1.1.limit h3 fun x hx => ?_⟩
  obtain ⟨D, hD, k1, k2, D', k3, k4, k5, k6⟩ := h6 x hx
  obtain ⟨D₁, -, l, -, k7, k8⟩ := h7 D hD k1 k2
  obtain rfl := Ordinal.toZFSet_injective (k6.symm.trans k7)
  refine ⟨D', l, k4, k3, ?_⟩
  obtain ⟨B₀, hB, kB⟩ := lev_set V D
  let B : Lev V δ := ⟨B₀, lev_mono (hδ.1.limit.succ_lt hD).le hB⟩
  have eB : Lev V D = {z | z ∈ B.1} := Set.ext fun z => (kB z).symm
  have eB' : Lev V' D' = {z | z ∈ (j B).1} := Set.ext fun z => (k8 B kB z).symm
  have tB : Trans' {z | z ∈ B.1} := eB ▸ lev_transitive D
  have q := nr_of_normal H k2.limit k1 hD.le
  have key {X Y : Set ZFSet.{u}} {W : Set ZFSet.{u}} (e : X = Y) {k : ZFSet.{u}} (h : k ∈ X) (h' : k ∈ Y) : NrX W X ⟨k, h⟩ ↔ NrX W Y ⟨k, h'⟩ := by subst e; exact Iff.rfl
  have kB' : κ.toZFSet ∈ B.1 := (kB _).mpr ((ord_mem _ _).mpr k1)
  have q1 := (key eB (od V k1).2 kB').mp q
  have q2 := (ud_nr.transfer hj tB (fun _ => od V hκ) fun _ => kB').mp q1
  have q3 : κ'.toZFSet ∈ (j B).1 := h4 ▸ hj.mem.mp (kB' : (od V hκ).1 ∈ B.1)
  refine (key eB' (od V' l).2 q3).mpr ?_
  convert q2 using 1
  exact Subtype.ext h4.symm
end Image
end Dir
end LogicUnity.CrossRepo.MainCoitPart
