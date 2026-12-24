import LogicUnity.CrossRepo.RoadCrossRootMainCoitLalCond
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowNormal

/-!
# Condensation of a level with a normal measure, for each limit δ > κ

δ is a limit, κ < δ, V is normal on κ for the sets and functions in L_δ[V], and X ⊆ L_δ[V] has witnesses for the bounded formulas (`Sub1`). There is no condition on the ordinals in X.

`condensation_normal`: **the collapse of X is L_d[V'], d ≤ δ a limit, V' the image of V ∩ X, and V' is normal on κ', the image of κ, for the sets and functions in L_d[V']**; κ' ≤ κ.
The proof moves the conditions of normality themselves, for two sets B ∈ B' in X (`Ale.Nrm`), and so it needs no limit between κ and δ. `cond_kap_omega`: δ = κ + ω gives d = κ' + ω.
`same_iff`, `same_long`, `small_part`: as in `CoitLowNormal`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Lal
open Set Ordinal FirstOrder Cardinal
open Rel Dir Str Cert
open Dir.Ale (bx mem_bx bx_mem Nrm uf_nrm nrm_of normalAt_of)
open Stg (Sub1 strX mos mem_mos mos_fix mos_rank imgV)
open Low (Wit Cnd wit_sub1 sat_low back_ord ord_is ord_of fix_low same_measure)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Normal
variable {V X : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (κδ : κ < δ) (H : NormalAt V κ δ) (w : Sub1 V (Lev V δ) X)
include hδ κδ H

/-- The sets of V in L_δ[V] are not bounded in κ. -/
theorem unbdd {x : ZFSet.{u}} (hx : x ∈ Lev V δ) (hV : x ∈ V) {a : Ordinal.{u}} (ha : a < κ) : ∃ b ∈ x, a.toZFSet ∈ b := by
  by_contra no
  push Not at no
  have k : (od V κδ).1 ∈ Lev V δ := (od V κδ).2
  obtain ⟨b, hb, m⟩ := lev_lt hδ k
  have ta : ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet ∈ Lev V δ := by
    have m' := lev_mono (le_max_left b (Order.succ κ)) m
    have ma : a.toZFSet ∈ Lev V (max b (Order.succ κ)) := (ord_mem _ _).mpr ((ha.trans (Order.lt_succ κ)).trans_le (le_max_right _ _))
    obtain ⟨y, h1, h2⟩ := Dl.cut (V := V) (a := max b (Order.succ κ)) (Q := fun z => z ∈ κ.toZFSet ∧ a.toZFSet ∈ z)
      ((PlainMeas.Jh.df_mem (.vr ⟨0, fun _ => rfl⟩) (.con m')).and (PlainMeas.Jh.df_mem (.con ma) (.vr ⟨0, fun _ => rfl⟩)))
    have : y = ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet := ZFSet.ext fun z => by
      rw [h2, ZFSet.mem_sep]; exact ⟨fun h => h.2, fun h => ⟨lev_transitive _ _ m' _ h.1, h⟩⟩
    exact lev_mono (Order.succ_le_of_lt (max_lt hb (hδ.succ_lt κδ))) (this ▸ h1)
  have := H.inter x hx _ ta hV (H.tail a ha)
  rw [show x ∩ ZFSet.sep (fun x => a.toZFSet ∈ x) κ.toZFSet = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by
    rw [ZFSet.mem_inter, ZFSet.mem_sep] at hz; exact no z hz.1 hz.2.2] at this
  exact H.empty this

include w

/-- **κ is in X.** -/
theorem kap_in : κ.toZFSet ∈ X := by
  have b0 : Bd.{u+1} 1 fun S x => S.P (x 0) := by bdf
  obtain ⟨x, hx, hV⟩ := w.wit b0 (Fin.elim0 : Fin 0 → ZFSet.{u}) (fun i => i.elim0) ⟨κ.toZFSet, (ord_mem _ _).mpr κδ, kap_big H hδ.bot_lt⟩
  have hV : x ∈ V := hV
  have b1 : Bd.{u+1} 2 fun S x => (∀ a, S.E a (x 1) → ∀ b, S.E b a → S.E b (x 1)) ∧ (∀ a, S.E a (x 0) → S.E a (x 1)) ∧ ∀ a, S.E a (x 1) → ∃ b, S.E b (x 0) ∧ S.E a b := by bdf
  obtain ⟨o, ho, o1, o2, o3⟩ := w.wit b1 ![x] (fun i => by rw [Subsingleton.elim i 0]; exact hx) ⟨κ.toZFSet, (ord_mem _ _).mpr κδ, (ord_is κ).1, fun a ha => H.sub x hV ha, fun a ha => by
    obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha; exact unbdd hδ κδ H (w.1 hx) hV hc⟩
  have o1 : ∀ a, a ∈ o → ∀ b, b ∈ a → b ∈ o := o1
  have o2 : ∀ a, a ∈ x → a ∈ o := o2
  have o3 : ∀ a, a ∈ o → ∃ b, b ∈ x ∧ a ∈ b := o3
  have : o = κ.toZFSet := by
    ext z
    constructor
    · intro hz; obtain ⟨b, h1, h2⟩ := o3 z hz; exact (ord_is κ).1 _ (H.sub x hV h1) _ h2
    · intro hz
      obtain ⟨c, hc, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨b, h1, h2⟩ := unbdd hδ κδ H (w.1 hx) hV hc
      exact o1 _ (o2 b h1) _ h2
  exact this ▸ ho

/-- **Condensation, with a normal measure, for each limit δ > κ.** -/
theorem condensation_normal : ∃ d κ' : Ordinal.{u}, Cnd V X δ d ∧ mos X κ.toZFSet = κ'.toZFSet ∧ κ' ≤ κ ∧ κ' < d ∧ NormalAt (imgV V X) κ' d := by
  obtain ⟨L, hL⟩ := condensation_all.{u}
  obtain ⟨d, h⟩ := hL V X δ hδ w.1 (wit_sub1 w L)
  have kX := kap_in hδ κδ H w
  obtain ⟨κ', ek⟩ : ∃ κ' : Ordinal.{u}, mos X κ.toZFSet = κ'.toZFSet := ⟨_, (Stg.mos_ord X (ZFSet.isOrdinal_toZFSet κ)).toZFSet_rank_eq.symm⟩
  have κκ : κ' ≤ κ := by
    have := mos_rank X κ.toZFSet
    rwa [ek, Ordinal.rank_toZFSet, Ordinal.rank_toZFSet] at this
  have κd : κ' < d := (ord_mem _ _).mp (ek ▸ (h.lev _).mpr ⟨_, kX, rfl⟩)
  refine ⟨d, κ', h, ek, κκ, κd, normalAt_of ?_ ?_ ?_ ((ord_mem _ _).mpr κd)⟩
  · rintro _ ⟨x, hx, xV, rfl⟩ z hz
    obtain ⟨y, h1, h2, rfl⟩ := mem_mos.mp hz
    rw [← ek]; exact mem_mos.mpr ⟨y, H.sub x xV h1, h2, rfl⟩
  · rintro _ ⟨x, hx, xV, rfl⟩; exact (h.lev _).mpr ⟨x, hx, rfl⟩
  intro x' hx' y' hy'
  obtain ⟨x, hx, rfl⟩ := (h.lev _).mp hx'
  obtain ⟨y, hy, rfl⟩ := (h.lev _).mp hy'
  -- the conditions for sets B ∈ B' in L_δ[V]
  have u2 : Ale.Uf.{u} 5 fun V v => v 0 ∈ v 4 ∧ v 1 ∈ v 4 ∧ v 1 ∈ v 3 ∧ Nrm V (v 2) (v 4) (v 3) := by
    uf
    exact uf_nrm.sub (F := ![fun v => v 2, fun v => v 4, fun v => v 3]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩)
  have u1 : Ale.Uf.{u} 4 fun V v => ∃ B ∈ v 3, v 0 ∈ B ∧ v 1 ∈ B ∧ v 1 ∈ v 3 ∧ Nrm V (v 2) B (v 3) := by
    uf
    exact uf_nrm.sub (F := ![fun v => v 2, fun v => v 4, fun v => v 3]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩)
  obtain ⟨φ1, k1⟩ := u1
  obtain ⟨φ2, k2⟩ := u2
  haveI : Fact (Order.IsSuccLimit δ) := ⟨hδ⟩
  obtain ⟨a, ha, xa⟩ := lev_lt hδ (w.1 hx)
  obtain ⟨b, hb, yb⟩ := lev_lt hδ (w.1 hy)
  have hc : max a b < δ := max_lt ha hb
  obtain ⟨b₀, hb₀, N⟩ := nrm_of H κδ hc
  let e := max b₀ (Order.succ (max a b))
  have he : e < δ := max_lt hb₀ (hδ.succ_lt hc)
  have up {z} (hz : z ∈ Lev V (max a b)) : z ∈ bx V e := mem_bx.mpr (lev_mono ((Order.le_succ _).trans (le_max_right _ _)) hz)
  have xx : ∀ i, (![x, y, κ.toZFSet] : Fin 3 → ZFSet.{u}) i ∈ X := Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_two.mpr ⟨hy, kX⟩⟩
  obtain ⟨B', b1, b2⟩ := w.2 3 φ1 ![x, y, κ.toZFSet] xx ⟨bx V e, lev_mono (hδ.succ_lt he).le (bx_mem V e), (k1 V _).mp
    ⟨bx V (max a b), mem_bx.mpr (lev_mono (le_max_right _ _) (bx_mem V _)), mem_bx.mpr (lev_mono (le_max_left _ _) xa), mem_bx.mpr (lev_mono (le_max_right _ _) yb),
      up (lev_mono (le_max_right _ _) yb), N e (le_max_left _ _) he⟩⟩
  obtain ⟨B, c1, c2⟩ := (k1 V _).mpr b2
  have c1 : B ∈ B' := c1
  obtain ⟨B, d1, d2⟩ := w.2 4 φ2 ![x, y, κ.toZFSet, B'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_succ.mpr ⟨hy, Fin.forall_fin_two.mpr ⟨kX, b1⟩⟩⟩)
    ⟨B, lev_transitive δ _ (w.1 b1) _ c1, (k2 V _).mp c2⟩
  have vX : ∀ i, (Fin.snoc ![x, y, κ.toZFSet, B'] B : Fin 5 → ZFSet.{u}) i ∈ X :=
    Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_succ.mpr ⟨hy, Fin.forall_fin_succ.mpr ⟨kX, Fin.forall_fin_two.mpr ⟨b1, d1⟩⟩⟩⟩
  have q := (k2 (imgV V X) _).mpr ((Low.sat_all w (Q := fun S v => φ2.Sat S v) ⟨φ2, fun _ _ => Iff.rfl⟩ _ vX).mpr d2)
  obtain ⟨q1, q2, q3, q4⟩ := q
  refine ⟨mos X B, mos X B', q1, q2, q3, ?_⟩
  rw [← ek]; exact q4

/-- **δ = κ + ω gives d = κ' + ω.** -/
theorem cond_kap_omega (e : δ = κ + ω) {d κ' : Ordinal.{u}} (h : Cnd V X δ d) (ek : mos X κ.toZFSet = κ'.toZFSet) : d = κ' + ω := by
  have kX := kap_in hδ κδ H w
  have κd : κ' < d := (ord_mem _ _).mp (ek ▸ (h.lev _).mpr ⟨_, kX, rfl⟩)
  have st : ∀ n : ℕ, (κ + n).toZFSet ∈ X → mos X (κ + n).toZFSet = (κ' + n).toZFSet := by
    intro n
    induction n with
    | zero => intro _; simpa using ek
    | succ n ih =>
      intro hX
      have es (a : Ordinal.{u}) : a + ((n+1 : ℕ) : Ordinal.{u}) = Order.succ (a + n) := by rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
      rw [es] at hX ⊢
      rw [es]
      have b : Bd.{u+1} 2 fun S x => S.E (x 1) (x 0) ∧ ∀ y, S.E y (x 0) → S.E y (x 1) ∨ y = x 1 := by bdf
      have mm {a z} : z ∈ (Order.succ a : Ordinal.{u}).toZFSet ↔ z ∈ a.toZFSet ∨ z = a.toZFSet := by
        simp only [Ordinal.mem_toZFSet_iff]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact (Order.lt_succ_iff.mp hc).lt_or_eq.imp (fun l => ⟨c, l, rfl⟩) fun e => congrArg _ e
        · rintro (⟨c, hc, rfl⟩ | rfl)
          · exact ⟨c, hc.trans (Order.lt_succ a), rfl⟩
          · exact ⟨a, Order.lt_succ a, rfl⟩
      obtain ⟨y, hy, y1, y2⟩ := w.wit b ![(Order.succ (κ + n)).toZFSet] (fun i => by rw [Subsingleton.elim i 0]; exact hX)
        ⟨(κ + n).toZFSet, lev_transitive δ _ (w.1 hX) _ (mm.mpr (.inr rfl)), mm.mpr (.inr rfl), fun z hz => mm.mp hz⟩
      have y1 : y ∈ (Order.succ (κ + n)).toZFSet := y1
      have y2 : ∀ z, z ∈ (Order.succ (κ + n)).toZFSet → z ∈ y ∨ z = y := y2
      have ey : y = (κ + n).toZFSet := by
        rcases mm.mp y1 with k | k
        · rcases y2 _ (mm.mpr (.inr rfl)) with l | l
          · exact absurd l fun l => ZFSet.mem_asymm k l
          · exact l.symm
        · exact k
      subst ey
      have ih := ih hy
      ext z
      rw [mem_mos, mm, ← ih, mem_mos]
      constructor
      · rintro ⟨c, hc, cX, rfl⟩
        exact (mm.mp hc).imp (fun k => ⟨c, k, cX, rfl⟩) fun k => congrArg _ k
      · rintro (⟨c, hc, cX, rfl⟩ | rfl)
        · exact ⟨c, mm.mpr (.inl hc), cX, rfl⟩
        · exact ⟨_, mm.mpr (.inr rfl), hy, rfl⟩
  refine le_antisymm (le_of_forall_lt fun o ho => ?_) ?_
  · obtain ⟨x, hx, ex⟩ := (h.lev _).mp ((ord_mem (V := imgV V X) d o).mpr ho)
    obtain ⟨a, ha, rfl⟩ := back_ord w hx ex
    rcases lt_or_ge a κ with l | l
    · have : o.toZFSet ∈ κ'.toZFSet := by rw [← ek, ← ex]; exact mem_mos.mpr ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, hx, rfl⟩
      exact (Ordinal.toZFSet_mem_toZFSet_iff.mp this).trans (lt_add_of_pos_right _ omega0_pos)
    · obtain ⟨c, rfl⟩ := exists_add_of_le l
      rw [e] at ha
      obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left κ).mp ha)
      rw [Ordinal.toZFSet_injective (ex.symm.trans (st n hx))]
      exact (add_lt_add_iff_left κ').mpr (natCast_lt_omega0 n)
  · refine le_of_forall_lt fun o ho => ?_
    rcases lt_or_ge o κ' with l | l
    · exact l.trans κd
    · obtain ⟨c, rfl⟩ := exists_add_of_le l
      obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left κ').mp ho)
      clear ho l
      induction n with
      | zero => simpa using κd
      | succ n ih => rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]; exact h.limit.succ_lt ih

/-- **When is it the same measure?** -/
theorem same_iff {d κ' : Ordinal.{u}} (h : Cnd V X δ d) (ek : mos X κ.toZFSet = κ'.toZFSet) :
    ((∀ a < κ, a.toZFSet ∈ X) → κ' = κ ∧ (∀ x ∈ Lev (imgV V X) d, x ∈ imgV V X ↔ x ∈ V) ∧ ∀ a ≤ d, Lev (imgV V X) a = Lev V a) ∧
    (κ' < κ → κ'.toZFSet ∈ imgV V X ∧ κ'.toZFSet ∉ V ∧ κ'.toZFSet ∈ Lev (imgV V X) d ∧ κ'.toZFSet ∈ Lev V d) := by
  have kX := kap_in hδ κδ H w
  refine ⟨fun low => ⟨?_, same_measure h w.1 H.sub low (wit_sub1 w _) kX⟩, fun l => ?_⟩
  · have := fix_low H.sub low kX fun _ h => h
    exact Ordinal.toZFSet_injective (ek.symm.trans this)
  · have κd : κ' < d := (ord_mem _ _).mp (ek ▸ (h.lev _).mpr ⟨_, kX, rfl⟩)
    refine ⟨⟨_, kX, kap_big H hδ.bot_lt, ek⟩, fun hV => ?_, (ord_mem _ _).mpr κd, (ord_mem _ _).mpr κd⟩
    obtain ⟨b, h1, h2⟩ := unbdd hδ κδ H ((ord_mem _ _).mpr (κd.trans_le h.le)) hV l
    exact ZFSet.mem_irrefl _ ((ord_is κ').1 b h1 _ h2)

/-- **Long parts have the same measure**, if κ does not move. -/
theorem same_long (hc : Closed κ) {d : Ordinal.{u}} (n : NormalAt (imgV V X) κ d) (h : Cnd V X δ d) (l : Bnd.plus (imgV V X) κ ≤ d) (l' : Bnd.plus V κ ≤ δ) (a : Ordinal.{u}) :
    Lev (imgV V X) a = Lev V a ∧ ∀ y ∈ Lev (imgV V X) a, y ∈ imgV V X ↔ y ∈ V :=
  (Bnd.same_plus hc n H l l' h.limit.bot_lt hδ.bot_lt).1 a

omit w in
/-- **Parts in which κ moves exist** for each such δ, if κ is not countable. -/
theorem small_part (big : ℵ₀ < κ.card) {P : Set ZFSet.{u}} (hP : P ⊆ Lev V δ) (cP : P.Countable) : ∃ X, P ⊆ X ∧ Sub1 V (Lev V δ) X ∧ ∃ d κ' : Ordinal.{u}, Cnd V X δ d ∧ mos X κ.toZFSet = κ'.toZFSet ∧
    κ' < κ ∧ κ' < d ∧ NormalAt (imgV V X) κ' d ∧ κ'.toZFSet ∈ imgV V X ∧ κ'.toZFSet ∉ V := by
  obtain ⟨X, h1, h2, h3⟩ := exists_hull V (omega0_le_of_isSuccLimit hδ) hP cP
  have w := h3.sub1 (lev_transitive δ)
  obtain ⟨d, κ', c, ek, κκ, κd, n⟩ := condensation_normal hδ κδ H w
  have lt : κ' < κ := by
    refine lt_of_le_of_ne κκ fun e => ?_
    subst e
    -- the elements of κ' are images of elements of X
    have cc : (Iio κ').Countable := by
      have : (mos X '' X).Countable := h2.image _
      refine Countable.mono (s₂ := Ordinal.toZFSet ⁻¹' (mos X '' X)) (fun a ha => ?_) (this.preimage Ordinal.toZFSet_injective)
      have ha' : a.toZFSet ∈ mos X κ'.toZFSet := by rw [ek]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
      obtain ⟨y, -, h, e⟩ := mem_mos.mp ha'
      exact ⟨y, h, e⟩
    have := cc.le_aleph0
    rw [Cardinal.mk_Iio_ordinal] at this
    exact absurd big (not_lt.mpr (Cardinal.lift_le_aleph0.mp this))
  have := (same_iff hδ κδ H w c ek).2 lt
  exact ⟨X, h1, w, d, κ', c, ek, lt, κd, n, this.1, this.2.1⟩
end Normal

end LogicUnity.CrossRepo.MainCoitPart.Lal
