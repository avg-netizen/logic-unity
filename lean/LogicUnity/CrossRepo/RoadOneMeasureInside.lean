import LogicUnity.CrossRepo.RoadOneMeasureInsideName

/-!
# One measure: a short first level on κ < κ' that lies in L[V']

Setting of `RoadOneMeasureShort`: θ = κ' is an uncountable regular cardinal, V' a normal measure on θ at a length from θ⁺ of L[V'] on, and N the iterate of length θ of a short level L_δ[V], δ < θ.

* **`crit_tail`**: a set of N, taken as L_e[C], that contains a closed unbounded subset of θ contains the critical points of the iteration from some point on. So the set of the critical points guides.
* **`crit_set`**: if L_δ[V] and V ∩ L_δ[V] are elements of levels of L[V'], for any V', then so is the set of the critical points above a given index. The iteration is not repeated inside L[V']; only the order of the names is used there.
* **`short_inside`**: so if L_δ[V] and V ∩ L_δ[V] are in L[V'], then N is L_e[V'] with κ ↦ θ, and the second level is not moved.

Not proved: that κ < κ' alone puts L_δ[V] into L[V']. Later `short_sets` in `RoadOneMeasureNormalShort`: it is so if V is normal at a length from κ⁺ of L[V] on, and δ < κ⁺ of L[V].
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal Set
open MainCoitPart MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale
open MainCoit (Stage ClubIn)
open Inside

set_option autoImplicit false

universe u

section Lib
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- The ordinals of the iterate below the image of κ, in a transitive copy, are their places. -/
theorem up_place {I : Type u} [LinearOrder I] [WellFoundedLT ((dm hE H).Iter I)] {T : Set ZFSet.{u}} (tr : ∀ x ∈ T, ∀ z ∈ x, z ∈ T) {k : DIter hE H I → ZFSet.{u}}
    (kT : ∀ p, k p ∈ T) (onto : ∀ x ∈ T, ∃ p, k p = x) (km : ∀ p q, Dir.Ale.mem hE H I p q ↔ k p ∈ k q) (p : (dm hE H).Iter I) : k (up hE H p) = ((dm hE H).pos p).toZFSet := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    ext z
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · intro hz
      obtain ⟨q, rfl⟩ := onto z (tr _ (kT _) z hz)
      have h1 := (km _ _).mpr hz
      obtain ⟨q, rfl⟩ := up_onto hE H (Stages.kap_trans hE H h1 (up_below hE H p))
      have l := (up_lt hE H).mp h1
      exact ⟨_, (dm hE H).pos_lt.mpr l, (ih q l).symm⟩
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨q, rfl⟩ := (dm hE H).pos_onto (ho.trans (typein_lt_type (α := (dm hE H).Iter I) (· < ·) p))
      have l := (dm hE H).pos_lt.mp ho
      rw [← ih q l]
      exact (km _ _).mp ((up_lt hE H).mpr l)

/-- **A large set of the iterate contains the critical points from some point on.** -/
theorem crit_tail {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) [WellFoundedLT ((dm hE H).Iter (Stage θ))] {T C : Set ZFSet.{u}} (tr : ∀ x ∈ T, ∀ z ∈ x, z ∈ T) {k : DIter hE H (Stage θ) → ZFSet.{u}}
    (kT : ∀ p, k p ∈ T) (onto : ∀ x ∈ T, ∃ p, k p = x) (km : ∀ p q, Dir.Ale.mem hE H (Stage θ) p q ↔ k p ∈ k q) (kb : ∀ p, Dir.Ale.big hE H (Stage θ) p ↔ k p ∈ C)
    {x : ZFSet.{u}} (hx : x ∈ T) (hC : x ∈ C) : ∃ b : Stage θ, ∀ i, b < i → ((dm hE H).pos ((dm hE H).seed i)).toZFSet ∈ x := by
  classical
  obtain ⟨p, rfl⟩ := onto x hx
  obtain ⟨⟨F, n, f, a, hf, rfl⟩, rfl⟩ := exists_cl p
  have h : Lg hE H (Stage θ) {s | f (s ∘ a) ∈ V} := (kb _).mpr hC
  obtain ⟨b, hb⟩ := MainCoit.above_finite hθ (Finset.univ.image a)
  refine ⟨b, fun i hi => ?_⟩
  rw [← up_place hE H tr kT onto km, ← km]
  have e : up hE H ((dm hE H).seed i) = cl hE H ⟨_, pt_mem_name hE i⟩ := up_el hE H _ (ae_of_forall _ fun _ => rfl)
  rw [e]
  refine (dm hE H).ae_snoc (a := a) (i := i) (fun r => (hb _ (Finset.mem_image_of_mem a (Finset.mem_univ r))).trans hi) (fun t => {x | (place x.1).toZFSet ∈ f t}) (AE.mono h fun s hs => ?_)
  have hs : f (s ∘ a) ∈ V := hs
  have z : zs c {x | (place x.1).toZFSet ∈ f (s ∘ a)} = f (s ∘ a) := by
    ext z
    rw [mem_zs]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hz
      obtain ⟨x, rfl⟩ := mem_kap.mp (H.sub _ hs hz)
      exact ⟨x, hz, rfl⟩
  obtain ⟨d, hd, m⟩ := sfun_bounded hE hf
  refine (mem_dfil hE H ?_).mpr (by rw [z]; exact hs)
  change zs c _ ∈ _
  rw [z]; exact lev_mono hd.le (m _)

/-- **The set of the critical points is in L[V']**, if L_δ[V] and V ∩ L_δ[V] are. -/
theorem crit_set {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) (hA : #A < θ) [WellFoundedLT ((dm hE H).Iter (Stage θ))] {m v : ZFSet.{u}} (hm : ∀ z, z ∈ m ↔ z ∈ Lev V (typeLT A))
    (hv : ∀ z, z ∈ v ↔ z ∈ V ∧ z ∈ Lev V (typeLT A)) {V' : Set ZFSet.{u}} {a : Ordinal.{u}} (ma : m ∈ Lev V' a) (va : v ∈ Lev V' a) (b : Stage θ) :
    ∃ d, ∃ E ∈ Lev V' d, ∀ z, z ∈ E ↔ ∃ i, b < i ∧ z = ((dm hE H).pos ((dm hE H).seed i)).toZFSet := by
  let l : Ordinal.{u} := max a (max (Order.succ (place c)) (Order.succ (typeLT (Stage θ)))) + ω
  have hl : Order.IsSuccLimit l := isSuccLimit_add _ isSuccLimit_omega0
  have la : a ≤ l := (le_max_left _ _).trans le_self_add
  have lc : place c < l := (Order.lt_succ _).trans_le (((le_max_left _ _).trans (le_max_right _ _)).trans le_self_add)
  have lI : typeLT (Stage θ) < l := (Order.lt_succ _).trans_le (((le_max_right _ _).trans (le_max_right _ _)).trans le_self_add)
  let d1 : Ordinal.{u} := Order.succ l + ω + ω + ω
  have hd1 : Order.IsSuccLimit d1 := isSuccLimit_add _ isSuccLimit_omega0
  have l2 : Order.succ l ≤ Order.succ l + ω + ω := le_self_add.trans le_self_add
  have ld : l < d1 := (Order.lt_succ l).trans_le (l2.trans le_self_add)
  let O : ZFSet.{u} := (typeLT (Stage θ)).toZFSet
  let k : ZFSet.{u} := (place c).toZFSet
  let om : ZFSet.{u} := (ω : Ordinal.{u}).toZFSet
  let G := Gs c (Stage θ) V' l
  let T := Ts m v k
  let Y := bx V' l
  have mk : k ∈ Lev V' l := (ord_mem _ _).mpr lc
  have mm := lev_mono (ld.le) (lev_mono la ma)
  have mk1 : k ∈ Lev V' d1 := lev_mono ld.le mk
  have mG : G ∈ Lev V' d1 := lev_mono le_self_add (tp_set (c := c) (I := Stage θ) V' hl lc lI)
  have mT : T ∈ Lev V' d1 := lev_mono (((add_le_add_left (add_le_add_left (Order.le_succ l) ω) ω)).trans le_self_add) (tr_set (lev_mono la ma) (lev_mono la va) mk)
  have mY : Y ∈ Lev V' d1 := lev_mono (l2.trans le_self_add) (bx_mem V' l)
  have mo : om ∈ Lev V' d1 := (ord_mem _ _).mpr ((omega0_le_of_isSuccLimit hl).trans_lt ld)
  -- the set of the names
  let N : ZFSet.{u} := ZFSet.sep (fun p => GF om Y G m k p) (ZFSet.prod Y m)
  have mN : N ∈ Lev V' d1 := by
    haveI : Fact (Order.IsSuccLimit d1) := ⟨hd1⟩
    refine set_mem (P := fun p => GF om Y G m k p) ?_ ((BF.prod (k := 0) (.cst mY) (.cst mm)).into (v := Fin.elim0) fun i => i.elim0)
    exact (uf_gf.bq (V := V') (δ := d1)).comp (F := ![fun _ => om, fun _ => Y, fun _ => G, fun _ => m, fun _ => k, fun v => v 0]) fun i => by
      fin_cases i
      · exact BF.cst mo
      · exact BF.cst mY
      · exact BF.cst mG
      · exact BF.cst mm
      · exact BF.cst mk1
      · exact BF.vr' ⟨0, fun _ => rfl⟩
  have hN (p : ZFSet.{u}) : p ∈ N ↔ Good (c := c) V (Stage θ) p := by
    rw [ZFSet.mem_sep, good_iff hE H hm V' hl lc.le lI.le]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨n, i, f, y, -, kf, fc, rfl⟩ := h
    exact ZFSet.pair_mem_prod.mpr ⟨mem_bx.mpr (itup_lev V' hl lI.le i), (hm y).mpr (fc.lev kf)⟩
  -- the order of the names
  let P (e : ZFSet.{u}) : Prop := ∃ q ∈ N, ∃ p ∈ N, e = ZFSet.pair q p ∧ RF om Y G m k T q p
  let S : ZFSet.{u} := ZFSet.sep P (ZFSet.prod N N)
  have mS : S ∈ Lev V' d1 := by
    haveI : Fact (Order.IsSuccLimit d1) := ⟨hd1⟩
    refine set_mem (P := P) ?_ ((BF.prod (k := 0) (.cst mN) (.cst mN)).into (v := Fin.elim0) fun i => i.elim0)
    have u : Uf.{u} 8 fun _ v => ∃ q ∈ v 7, ∃ p ∈ v 7, v 0 = ZFSet.pair q p ∧ RF (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) q p := by
      uf
      exact uf_rf.sub (F := ![fun v => v 1, fun v => v 2, fun v => v 3, fun v => v 4, fun v => v 5, fun v => v 6, fun v => v 8, fun v => v 9]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩)
    exact (u.bq (V := V') (δ := d1)).comp (F := ![fun v => v 0, fun _ => om, fun _ => Y, fun _ => G, fun _ => m, fun _ => k, fun _ => T, fun _ => N]) fun i => by
      fin_cases i
      · exact BF.vr' ⟨0, fun _ => rfl⟩
      · exact BF.cst mo
      · exact BF.cst mY
      · exact BF.cst mG
      · exact BF.cst mm
      · exact BF.cst mk1
      · exact BF.cst mT
      · exact BF.cst mN
  have hS : ∀ q ∈ N, ∀ p ∈ N, (ZFSet.pair q p ∈ S ↔ RF om Y G m k T q p) := fun q hq p hp => by
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨-, q', -, p', -, e, h⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e
      exact h
    · exact fun h => ⟨ZFSet.pair_mem_prod.mpr ⟨hq, hp⟩, q, hq, p, hp, rfl, h⟩
  have rank := rank_iff hE H hm hv V' hl lc.le lI.le hN hS
  -- the ranks
  let ρ := typeLT (Stage θ)
  let g : ZFSet.{u} := rg (Rk N S) N ρ
  let d := d1 + ρ + ω
  have hd : Order.IsSuccLimit d := isSuccLimit_add _ isSuccLimit_omega0
  have mg : g ∈ Lev V' d := rk_set mN mS ρ
  have dd : d1 ≤ d := le_self_add.trans le_self_add
  have mO : O ∈ Lev V' d := (ord_mem _ _).mpr ((lI.trans ld).trans_le dd)
  have mb : (place b).toZFSet ∈ Lev V' d := (ord_mem _ _).mpr (((typein_lt_type _ b).trans (lI.trans ld)).trans_le dd)
  -- the names of the critical points
  have kc : KF V fun s : Fin 1 → Iio c => s 0 := sfun_co hE 0
  obtain ⟨y0, my0, fc0⟩ := id kc
  have fc0 : FC y0 fun s : Fin 1 → Iio c => s 0 := fc0
  have m0 : y0 ∈ Lev V' d := lev_mono (ld.le.trans dd) (lev_transitive _ _ (lev_mono la ma) _ ((hm y0).mpr my0))
  have sm (i : Stage θ) : StrictMono fun _ : Fin 1 => i := fun x y h => absurd h (by rw [Subsingleton.elim x y]; exact lt_irrefl _)
  have pN (i : Stage θ) : ZFSet.pair (place i).toZFSet y0 ∈ N := (hN _).mpr ⟨0, fun _ => i, _, y0, sm i, kc, fc0, rfl⟩
  have rk (i : Stage θ) (σ : Ordinal.{u}) : ZFSet.pair σ.toZFSet (ZFSet.pair (place i).toZFSet y0) ∈ g ↔ σ < ρ ∧ σ ≤ (dm hE H).pos ((dm hE H).seed i) := by
    rw [pair_rg]
    exact ⟨fun h => ⟨h.1, (rank σ (sm i) kc fc0).mp h.2.2⟩, fun h => ⟨h.1, pN i, (rank σ (sm i) kc fc0).mpr h.2⟩⟩
  have eρ : ρ = θ.ord := type_toType _
  have pl (i : Stage θ) : (dm hE H).pos ((dm hE H).seed i) < ρ := by rw [eρ]; exact (dm hE H).pos_lt_theta hθ (dm_size hE H hθ hA) _
  let D (z : ZFSet.{u}) : Prop := ∃ j ∈ O, (place b).toZFSet ∈ j ∧ ∃ p ∈ N, p = ZFSet.pair j y0 ∧ ZFSet.pair z p ∈ g ∧ ∀ σ ∈ O, z ∈ σ → ¬ ZFSet.pair σ p ∈ g
  refine ⟨d, ZFSet.sep D O, ?_, fun z => ?_⟩
  · haveI : Fact (Order.IsSuccLimit d) := ⟨hd⟩
    refine set_mem (P := D) ?_ mO
    have u : Uf.{u} 6 fun _ v => ∃ j ∈ v 1, v 2 ∈ j ∧ ∃ p ∈ v 3, p = ZFSet.pair j (v 4) ∧ ZFSet.pair (v 0) p ∈ v 5 ∧ ∀ σ ∈ v 1, v 0 ∈ σ → ¬ ZFSet.pair σ p ∈ v 5 := by uf
    exact (u.bq (V := V') (δ := d)).comp (F := ![fun v => v 0, fun _ => O, fun _ => (place b).toZFSet, fun _ => N, fun _ => y0, fun _ => g]) fun i => by
      fin_cases i
      · exact BF.vr' ⟨0, fun _ => rfl⟩
      · exact BF.cst mO
      · exact BF.cst mb
      · exact BF.cst (lev_mono dd mN)
      · exact BF.cst m0
      · exact BF.cst mg
  · rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hz, j, hj, hb, p, -, rfl, h1, h2⟩
      obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
      obtain ⟨i, rfl⟩ := place_onto ho
      refine ⟨i, place_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hb), congrArg _ (le_antisymm ((rk i ξ).mp h1).2 (not_lt.mp fun q => ?_))⟩
      exact h2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (pl i)) (Ordinal.toZFSet_mem_toZFSet_iff.mpr q) ((rk i _).mpr ⟨pl i, le_rfl⟩)
    · rintro ⟨i, hi, rfl⟩
      refine ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (pl i), _, Ordinal.toZFSet_mem_toZFSet_iff.mpr (typein_lt_type _ i), Ordinal.toZFSet_mem_toZFSet_iff.mpr (place_lt.mpr hi), _, pN i, rfl,
        (rk i _).mpr ⟨pl i, le_rfl⟩, fun s hs h q => ?_⟩
      obtain ⟨σ, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hs
      exact absurd ((rk i σ).mp q).2 (not_le.mpr (Ordinal.toZFSet_mem_toZFSet_iff.mp h))

end Lib

/-- **A short first level that lies in L[V']**: V is a normal measure on κ for L_δ[V], δ < θ a limit, θ = κ' regular and uncountable, N the well-founded iterate of length θ, V' a normal measure on θ for
L_δ'[V'], where δ' is at least θ⁺ of L[V']. If the sets L_δ[V] and V ∩ L_δ[V] are in a level of L[V'], then N is L_e[V'], with κ ↦ θ. Here e depends on the first level only. -/
theorem short_inside (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}) (hδ : Order.IsSuccLimit δ) (h : NormalFor V κ δ) (r : θ.IsRegular) (hθ : ℵ₀ < θ) (l : δ < θ.ord)
    (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) (N : Str.{u+1}) (j : (lev V δ).M → N.M) (hN : IsIterate K θ.ord.ToType N j) (wf : WellFounded N.E) :
    ∃ e : Ordinal.{u}, Order.IsSuccLimit e ∧ δ ≤ e ∧ θ.ord < e ∧ ∀ (V' : Set ZFSet.{u}) (δ' : Ordinal.{u}), NormalFor V' θ.ord δ' → succL V' θ.ord ≤ δ' →
      (∃ d, ∃ m ∈ L V' d, ∃ v ∈ L V' d, (∀ z, z ∈ m ↔ z ∈ L V δ) ∧ ∀ z, z ∈ v ↔ z ∈ V ∧ z ∈ L V δ) → ∃ i : N.M → (lev V' e).M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet := by
  obtain ⟨e, e1, e2, e3, n, -, i, hi, hiK⟩ := limit_ultrapower_theta κ δ V θ hδ h r hθ l K hK N j hN wf
  refine ⟨e, e1, e2, e3, fun V' δ' n' l' ⟨d, m, hm, v, hv, km, kv⟩ => ?_⟩
  have cl : MainCoitPart.Closed θ.ord := closed_lim e1 e3 ((normal_iff _ _ _).mp n)
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ (kap_of K hK) h
  obtain ⟨-, s, -⟩ := toLim hc t hE H K hK hN
  have w := s.wf wf
  haveI : WellFoundedLT ((dm hE H).Iter (Stage θ)) := wf_up hE H w
  have hA : #δ.ToType < θ := by rw [mk_toType]; exact lt_ord.mp l
  have km' (z : ZFSet.{u}) : z ∈ m ↔ z ∈ Lev V (typeLT δ.ToType) := by rw [km, L_eq, t]
  have kv' (z : ZFSet.{u}) : z ∈ v ↔ z ∈ V ∧ z ∈ Lev V (typeLT δ.ToType) := by rw [kv, L_eq, t]
  rw [L_eq] at hm hv
  obtain ⟨b, -⟩ := MainCoit.above_finite hθ.le (∅ : Finset (Stage θ))
  obtain ⟨d', E, mE, hE'⟩ := crit_set hE H hθ hA km' kv' hm hv b
  have club := isClub_of hθ.le ((dm hE H).crit_club hθ (dm_size hE H hθ hA) b)
  have eq : {ξ : Ordinal.{u} | ξ.toZFSet ∈ E} = (dm hE H).crit b := Set.ext fun ξ => by
    change ξ.toZFSet ∈ E ↔ _
    rw [hE']
    exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, (Ordinal.toZFSet_injective e).symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, congrArg _ e.symm⟩⟩
  -- the iterate as L_e[C]
  let k (p : DIter hE H (Stage θ)) : ZFSet.{u} := (i (s.e p)).1
  have tail (x : ZFSet.{u}) (hx : x ∈ L (clubSets θ) e) (hC : x ∈ clubSets θ) := crit_tail hE H hθ.le (T := L (clubSets θ) e) (C := clubSets θ) (k := k) (L_trans (clubSets θ) e) (fun p => (i (s.e p)).2)
    (fun x hx => by
      obtain ⟨y, hy⟩ := hi.bij.2 ⟨x, hx⟩
      exact ⟨s.e.symm y, by change (i (s.e (s.e.symm y))).1 = x; rw [Equiv.apply_symm_apply, hy]⟩)
    (fun p q => (s.mem p q).trans (hi.mem _ _)) (fun p => (s.big p).trans (hi.pred _)) hx hC
  have g : Guides θ e E := by
    refine ⟨fun z hz => ?_, eq ▸ club, fun x hx hC => ?_⟩
    · obtain ⟨i, h, rfl⟩ := (hE' z).mp hz
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (club.1 _ ⟨i, h, rfl⟩)
    · obtain ⟨b', hb⟩ := tail x hx hC
      refine ⟨_, (dm hE H).pos_lt_theta hθ (dm_size hE H hθ hA) ((dm hE H).seed b'), fun ξ _ l h => ?_⟩
      obtain ⟨i, -, e⟩ := (hE' _).mp h
      obtain rfl := Ordinal.toZFSet_injective e
      exact hb i ((dm hE H).seed_strict.lt_iff_lt.mp ((dm hE H).pos_lt.mp l))
  obtain ⟨ag, eL⟩ := level_of_guide e1 e3 n (long_all cl n' l') g (by rw [L_eq]; exact mE)
  exact move_level (eL e le_rfl) (fun x hx => ag x hx (eL e le_rfl ▸ hx)) i hi hiK

end LogicUnity.CrossRepo.PlainMeas

#print axioms LogicUnity.CrossRepo.PlainMeas.crit_tail
#print axioms LogicUnity.CrossRepo.PlainMeas.crit_set
#print axioms LogicUnity.CrossRepo.PlainMeas.short_inside
