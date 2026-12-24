import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleOmega

/-!
# κ is closed under multiplication

V is normal on κ for the sets and functions in L_δ[V], δ > κ a limit. `kap_mul`: **β·α < κ for α, β < κ.** `kap_closed`: **so κ = ω^(ω^a), a > 0** (`Closed`). δ = κ + ω is enough.

`dg_mem`: for every V the set of the triples (a + ζ, ζ / β, ζ % β), ζ < ρ, is in L_{a+ρ+ω}[V]. For a + ρ = κ ≤ a + β·α the two coordinates are functions κ → κ with values below α and β, so both are constant on a large set. But ζ / β and ζ % β determine ζ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Division as a set -/

/-- (a + ζ, (ζ / β, ζ % β)). -/
noncomputable def dv (a β ζ : Ordinal.{u}) : ZFSet.{u} := ZFSet.pair (a + ζ).toZFSet (ZFSet.pair (ζ / β).toZFSet (ζ % β).toZFSet)
/-- The set of these triples for ζ < ρ. -/
noncomputable def dg (a β ρ : Ordinal.{u}) : ZFSet.{u} := ZFSet.range.{u, u} fun ζ : ρ.ToType => dv a β (typein (α := ρ.ToType) (· < ·) ζ)

theorem mem_dg {a β ρ : Ordinal.{u}} {z : ZFSet.{u}} : z ∈ dg a β ρ ↔ ∃ ζ < ρ, z = dv a β ζ := by
  rw [dg, ZFSet.mem_range]
  constructor
  · rintro ⟨ζ, rfl⟩; exact ⟨_, typein_lt_self ζ, rfl⟩
  · rintro ⟨ζ, h, rfl⟩
    obtain ⟨x, hx⟩ := typein_surj (α := ρ.ToType) (· < ·) (h.trans_eq (type_toType ρ).symm)
    exact ⟨x, by rw [hx]⟩

/-- x + ω ≤ l for x < l, l a limit. -/
theorem add_om {x l : Ordinal.{u}} (h : x < l) (hl : Order.IsSuccLimit l) : x + ω ≤ l := by
  obtain ⟨r, rfl⟩ := exists_add_of_le h.le
  refine (add_le_add_iff_left x).mpr (omega0_le_of_isSuccLimit ((isSuccLimit_add_iff.mp hl).resolve_right fun e => ?_))
  rw [e.1, add_zero] at h; exact lt_irrefl _ h

/-- g is a part of the division, for the ordinals in O. -/
def Dv (a β O g : ZFSet.{u}) : Prop := ∀ p ∈ g, ∃ x ∈ O, ∃ μ ∈ O, ∃ ν ∈ β, p = ZFSet.pair x (ZFSet.pair μ ν) ∧ ¬ x ∈ a ∧
  (∀ x' ∈ x, x' ∈ a ∨ ∃ μ' ∈ O, ∃ ν' ∈ β, ∃ w ∈ g, w = ZFSet.pair x' (ZFSet.pair μ' ν')) ∧
  ∀ μ' ∈ O, ∀ ν' ∈ β, (μ' ∈ μ ∨ μ' = μ ∧ ν' ∈ ν) ↔ ∃ x' ∈ x, ∃ w ∈ g, w = ZFSet.pair x' (ZFSet.pair μ' ν')

theorem uf_dv : Uf.{u} 4 fun _ v => Dv (v 0) (v 1) (v 2) (v 3) := by unfold Dv; uf

theorem dlt {a b c : Ordinal.{u}} (h : b ≠ 0) : a / b < c ↔ a < b * c := (Ordinal.lt_mul_iff_div_lt h).symm

theorem lex_iff {β μ ν ζ : Ordinal.{u}} (hν : ν < β) : (ζ / β < μ ∨ ζ / β = μ ∧ ζ % β < ν) ↔ ζ < β * μ + ν := by
  have b0 : β ≠ 0 := (pos_of_gt hν).ne'
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact ((dlt b0).mp h).trans_le le_self_add
    · conv_lhs => rw [← Ordinal.div_add_mod ζ β]
      rw [h]; exact (add_lt_add_iff_left _).mpr h'
  · intro h
    have h1 : ζ / β ≤ μ := by
      rw [← Order.lt_succ_iff, dlt b0, Ordinal.mul_succ]; exact h.trans ((add_lt_add_iff_left _).mpr hν)
    rcases h1.lt_or_eq with l | e
    · exact .inl l
    · refine .inr ⟨e, ?_⟩
      rw [← Ordinal.div_add_mod ζ β, e] at h; exact (add_lt_add_iff_left _).mp h

theorem dm_eq {β μ ν : Ordinal.{u}} (hν : ν < β) : (β * μ + ν) / β = μ ∧ (β * μ + ν) % β = ν :=
  ⟨by rw [Ordinal.mul_add_div _ (pos_of_gt hν).ne', Ordinal.div_eq_zero_of_lt hν, add_zero], by rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hν]⟩

theorem ozm' {a b : Ordinal.{u}} : a.toZFSet ∈ b.toZFSet ↔ a < b := Ordinal.toZFSet_mem_toZFSet_iff

/-- **Such a g consists of the right triples.** -/
theorem dv_sound {a β l : Ordinal.{u}} {g : ZFSet.{u}} (h : Dv a.toZFSet β.toZFSet l.toZFSet g) : ∀ (ζ μ ν : Ordinal.{u}), ν < β → ZFSet.pair (a + ζ).toZFSet (ZFSet.pair μ.toZFSet ν.toZFSet) ∈ g → β * μ + ν = ζ := by
  intro ζ
  induction ζ using WellFoundedLT.induction with
  | ind ζ ih =>
    intro μ ν hν hp
    obtain ⟨x, -, μ0, hμ, ν0, -, e, -, h1, h2⟩ := h _ hp
    obtain ⟨rfl, e'⟩ := ZFSet.pair_inj.mp e
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp e'
    have μl := ozm'.mp hμ
    refine le_antisymm (le_of_forall_lt fun ζ' hz => ?_) (le_of_forall_lt fun ζ' hz => ?_)
    · have lx := (lex_iff hν).mpr hz
      have b1 : ζ' % β < β := Ordinal.mod_lt _ (pos_of_gt hν).ne'
      obtain ⟨x', hx', _, k, rfl⟩ := (h2 (ζ' / β).toZFSet (ozm'.mpr ((lx.elim (fun q => q.le) fun q => q.1.le).trans_lt μl)) (ζ' % β).toZFSet (ozm'.mpr b1)).mp
        (lx.imp ozm'.mpr fun q => ⟨congrArg _ q.1, ozm'.mpr q.2⟩)
      obtain ⟨x0, -, _, -, _, -, e, na, -, -⟩ := h _ k
      obtain ⟨rfl, -⟩ := ZFSet.pair_inj.mp e
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx'
      obtain ⟨ζ1, rfl⟩ := exists_add_of_le (not_lt.mp fun q => na (ozm'.mpr q))
      have l1 : ζ1 < ζ := (add_lt_add_iff_left a).mp ho
      have := ih ζ1 l1 _ _ b1 k
      rw [Ordinal.div_add_mod] at this
      rw [this]; exact l1
    · have hx' : (a + ζ').toZFSet ∈ (a + ζ).toZFSet := ozm'.mpr ((add_lt_add_iff_left a).mpr hz)
      rcases h1 _ hx' with q | ⟨μ', hμ', ν', hν', _, k, rfl⟩
      · exact absurd (ozm'.mp q) (not_lt.mpr le_self_add)
      · obtain ⟨m, hm, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hμ'
        obtain ⟨n, hn, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hν'
        have e := ih ζ' hz m n hn k
        have := (h2 _ hμ' _ hν').mpr ⟨_, hx', _, k, rfl⟩
        obtain ⟨d1, d2⟩ := dm_eq (μ := m) hn
        rw [e] at d1 d2
        refine (lex_iff hν).mp ?_
        rw [d1, d2]
        exact this.imp ozm'.mp fun q => ⟨Ordinal.toZFSet_injective q.1, ozm'.mp q.2⟩

/-- The parts of the division have this property. -/
theorem dv_dg {a β l ρ : Ordinal.{u}} (b0 : 0 < β) (hl : ∀ ζ < ρ, a + ζ < l) : Dv a.toZFSet β.toZFSet l.toZFSet (dg a β ρ) := by
  have dl (ζ : Ordinal.{u}) : ζ / β ≤ ζ := Ordinal.div_le_of_le_mul (le_mul_right ζ b0)
  have ql {ζ : Ordinal.{u}} (h : ζ < ρ) : ζ / β < l := ((dl ζ).trans le_add_self).trans_lt (hl ζ h)
  have rl (ζ : Ordinal.{u}) : ζ % β < β := Ordinal.mod_lt _ b0.ne'
  intro p hp
  obtain ⟨ζ, hζ, rfl⟩ := mem_dg.mp hp
  refine ⟨_, ozm'.mpr (hl ζ hζ), _, ozm'.mpr (ql hζ), _, ozm'.mpr (rl ζ), rfl, fun q => not_lt.mpr le_self_add (ozm'.mp q), fun x' hx' => ?_, fun μ' hμ' ν' hν' => ?_⟩
  · obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx'
    rcases lt_or_ge o a with q | q
    · exact .inl (ozm'.mpr q)
    · obtain ⟨ζ', rfl⟩ := exists_add_of_le q
      have l1 := ((add_lt_add_iff_left a).mp ho).trans hζ
      exact .inr ⟨_, ozm'.mpr (ql l1), _, ozm'.mpr (rl ζ'), _, mem_dg.mpr ⟨ζ', l1, rfl⟩, rfl⟩
  · obtain ⟨m, hm, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hμ'
    obtain ⟨n, hn, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hν'
    obtain ⟨d1, d2⟩ := dm_eq (μ := m) hn
    have key : (m.toZFSet ∈ (ζ / β).toZFSet ∨ m.toZFSet = (ζ / β).toZFSet ∧ n.toZFSet ∈ (ζ % β).toZFSet) ↔ β * m + n < ζ := by
      have := lex_iff (μ := ζ / β) (ζ := β * m + n) (rl ζ)
      rw [d1, d2, Ordinal.div_add_mod] at this
      rw [← this, ozm', ozm', Ordinal.toZFSet_injective.eq_iff]
    rw [key]
    constructor
    · intro q
      refine ⟨_, ozm'.mpr ((add_lt_add_iff_left a).mpr q), _, mem_dg.mpr ⟨_, q.trans hζ, rfl⟩, ?_⟩
      rw [dv, d1, d2]
    · rintro ⟨x', hx', _, k, rfl⟩
      obtain ⟨ζ', -, e⟩ := mem_dg.mp k
      obtain ⟨rfl, e'⟩ := ZFSet.pair_inj.mp e
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e'
      have e1 := Ordinal.toZFSet_injective e1
      have e2 := Ordinal.toZFSet_injective e2
      have : β * m + n = ζ' := by rw [e1, e2, Ordinal.div_add_mod]
      rw [this]; exact (add_lt_add_iff_left a).mp (ozm'.mp hx')

/-- **Division is in L_{a+ρ+ω}[V]**, for every V. -/
theorem dg_mem (V : Set ZFSet.{u}) {a β : Ordinal.{u}} (b0 : 0 < β) (ba : β ≤ a) (ρ : Ordinal.{u}) : dg a β ρ ∈ Lev V (a + ρ + ω) := by
  have dl (ζ : Ordinal.{u}) : ζ / β ≤ ζ := Ordinal.div_le_of_le_mul (le_mul_right ζ b0)
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    have lim : Order.IsSuccLimit (a + ρ + ω) := isSuccLimit_add _ isSuccLimit_omega0
    haveI : Fact (Order.IsSuccLimit (a + ρ + ω)) := ⟨lim⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit ρ with rfl | ⟨ζ, rfl⟩ | lρ
    · rw [show dg a β 0 = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by obtain ⟨ζ, h, -⟩ := mem_dg.mp hz; exact not_lt_zero h]
      exact (BF.emp (k := 0)).into (v := Fin.elim0) fun i => i.elim0
    · have e : a + Order.succ ζ + ω = a + ζ + ω := by
        rw [Order.succ_eq_add_one, add_assoc, add_assoc, one_add_omega0, add_assoc]
      have h1 : dg a β ζ ∈ Lev V (a + Order.succ ζ + ω) := by rw [e]; exact ih ζ (Order.lt_succ ζ)
      have o {x : Ordinal.{u}} (h : x ≤ a + ζ) : x.toZFSet ∈ Lev V (a + Order.succ ζ + ω) := (ord_mem _ _).mpr (h.trans_lt (by rw [e]; exact lt_add_of_pos_right _ omega0_pos))
      have r1 : ζ % β ≤ a + ζ := (Ordinal.mod_lt _ b0.ne').le.trans (ba.trans le_self_add)
      rw [show dg a β (Order.succ ζ) = dg a β ζ ∪ {dv a β ζ} from ZFSet.ext fun z => by
        rw [ZFSet.mem_union, ZFSet.mem_singleton, mem_dg, mem_dg]
        constructor
        · rintro ⟨ζ', h, rfl⟩
          rcases (Order.lt_succ_iff.mp h).lt_or_eq with l | rfl
          · exact .inl ⟨ζ', l, rfl⟩
          · exact .inr rfl
        · rintro (⟨ζ', h, rfl⟩ | rfl)
          · exact ⟨ζ', h.trans (Order.lt_succ ζ), rfl⟩
          · exact ⟨ζ, Order.lt_succ ζ, rfl⟩]
      exact (BF.uni (k := 0) (.cst h1) (.sing (.pair (.cst (o le_rfl)) (.pair (.cst (o ((dl ζ).trans le_add_self))) (.cst (o r1)))))).into (v := Fin.elim0) fun i => i.elim0
    · -- a limit
      have ll : Order.IsSuccLimit (a + ρ) := isSuccLimit_add _ lρ
      have l1 : a + ρ < a + ρ + ω := lt_add_of_pos_right _ omega0_pos
      have mB : bx V (a + ρ) ∈ Lev V (a + ρ + ω) := lev_mono (lim.succ_lt l1).le (bx_mem V _)
      have o {x : Ordinal.{u}} (h : x ≤ a + ρ) : x.toZFSet ∈ Lev V (a + ρ + ω) := (ord_mem _ _).mpr (h.trans_lt l1)
      let P (z : ZFSet.{u}) : Prop := ∃ g ∈ bx V (a + ρ), Dv a.toZFSet β.toZFSet (a + ρ).toZFSet g ∧ z ∈ g
      have hP : Bq V (a + ρ + ω) 1 fun v => P (v 0) := by
        have : Uf.{u} 5 fun _ v => ∃ g ∈ v 1, Dv (v 2) (v 3) (v 4) g ∧ v 0 ∈ g := by
          uf
          exact uf_dv.sub (F := ![fun v => v 2, fun v => v 3, fun v => v 4, fun v => v 5]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩)
        exact ((this.bq (V := V) (δ := a + ρ + ω)).comp (F := ![fun v => v 0, fun _ => bx V (a + ρ), fun _ => a.toZFSet, fun _ => β.toZFSet, fun _ => (a + ρ).toZFSet]) fun i => by
          fin_cases i
          · exact BF.vr' ⟨0, fun _ => rfl⟩
          · exact BF.cst mB
          · exact BF.cst (o (x := a) le_self_add)
          · exact BF.cst (o (ba.trans le_self_add))
          · exact BF.cst (o le_rfl))
      have := set_mem hP mB
      convert this using 1
      ext z
      rw [ZFSet.mem_sep, mem_dg]
      constructor
      · rintro ⟨ζ, h, rfl⟩
        have hs := lρ.succ_lt h
        have hg : dg a β (Order.succ ζ) ∈ Lev V (a + ρ) := by
          refine lev_mono ?_ (ih _ hs)
          rw [add_assoc]
          refine (add_le_add_iff_left a).mpr ?_
          exact add_om hs lρ
        have mz : dv a β ζ ∈ dg a β (Order.succ ζ) := mem_dg.mpr ⟨ζ, Order.lt_succ ζ, rfl⟩
        exact ⟨mem_bx.mpr (lev_transitive _ _ hg _ mz), _, mem_bx.mpr hg, dv_dg b0 fun ζ' h' => (add_lt_add_iff_left a).mpr (h'.trans hs), mz⟩
      · rintro ⟨-, g, -, hg, hz⟩
        obtain ⟨x, hx, μ, hμ, ν, hν, rfl, na, -, -⟩ := hg z hz
        obtain ⟨o1, h1, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨m, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hμ
        obtain ⟨n, hn, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hν
        obtain ⟨ζ, rfl⟩ := exists_add_of_le (not_lt.mp fun q => na (ozm'.mpr q))
        obtain ⟨d1, d2⟩ := dm_eq (μ := m) hn
        have e := dv_sound hg ζ m n hn hz
        rw [e] at d1 d2
        exact ⟨ζ, (add_lt_add_iff_left a).mp h1, by rw [dv, d1, d2]⟩

/-! ### κ -/

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hL : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
include hL H

/-- **κ is closed under multiplication.** -/
theorem kap_mul {α β : Ordinal.{u}} (hα : α < place c) (hβ : β < place c) : β * α < place c := by
  classical
  haveI : Fact (Order.IsSuccLimit (typeLT A)) := ⟨hL⟩
  rcases eq_or_ne β 0 with rfl | b0
  · rw [zero_mul]; exact hβ
  have b0 := pos_iff_ne_zero.mpr b0
  let a := max α β
  have ha : a < place c := max_lt hα hβ
  obtain ⟨ρ, eρ⟩ := exists_add_of_le ha.le
  refine (not_le.mp fun no => ?_ : β * α < ρ).trans_le (le_add_self.trans_eq eρ.symm)
  have κL := typein_lt_type (α := A) (· < ·) c
  have mR : dg a β ρ ∈ Lev V (typeLT A) := by
    refine lev_mono ?_ (dg_mem V b0 (le_max_right _ _) ρ)
    rw [← eρ]; exact add_om κL hL
  have rl (ζ : Ordinal.{u}) : ζ % β < β := Ordinal.mod_lt _ b0.ne'
  have ql {ζ : Ordinal.{u}} (h : ζ < ρ) : ζ / β < α := (dlt b0.ne').mpr (h.trans_le no)
  have sb (x : Iio c) : place x.1 - a < ρ := by
    rcases lt_or_ge (place x.1) a with l | l
    · rw [Ordinal.sub_eq_zero_iff_le.mpr l.le]
      exact pos_iff_ne_zero.mpr fun e => by rw [e, add_zero] at eρ; exact ha.ne eρ.symm
    · refine (add_lt_add_iff_left a).mp ?_
      rw [Ordinal.add_sub_cancel_of_le l, ← eρ]; exact place_lt.mpr x.2
  have oL {o : Ordinal.{u}} (h : o < place c) : o.toZFSet ∈ Lev V (typeLT A) := (ord_mem _ _).mpr (h.trans κL)
  -- the two coordinates
  choose q hq using fun x : Iio c => below ((ql (sb x)).trans hα)
  choose r hr using fun x : Iio c => below ((rl (place x.1 - a)).trans hβ)
  have inR (x : Iio c) (hx : a ≤ place x.1) (μ ν : ZFSet.{u}) : ZFSet.pair (place x.1).toZFSet (ZFSet.pair μ ν) ∈ dg a β ρ ↔ μ = (place (q x).1).toZFSet ∧ ν = (place (r x).1).toZFSet := by
    rw [mem_dg, hq, hr]
    constructor
    · rintro ⟨ζ, -, e⟩
      obtain ⟨e1, e2⟩ := ZFSet.pair_inj.mp e
      rw [Ordinal.toZFSet_injective e1, Ordinal.add_sub_cancel]
      exact ZFSet.pair_inj.mp e2
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, sb x, by rw [dv, Ordinal.add_sub_cancel_of_le hx]⟩
  have z0 (x : Iio c) (hx : ¬ a ≤ place x.1) : place x.1 - a = 0 := Ordinal.sub_eq_zero_iff_le.mpr (not_le.mp hx).le
  have sub0 {x y : ZFSet.{u}} : (∀ z ∈ y, z ∈ x ∧ ¬ z ∈ x) ↔ y = ∅ := by
    rw [ZFSet.eq_empty]; exact forall_congr' fun z => ⟨fun h k => (h k).2 (h k).1, fun h k => absurd k h⟩
  have kq : KF V fun s : Fin 1 → Iio c => q (s 0) := by
    refine sfun_of hL (k := 1) (F := fun _ s => (place (s 0).1).toZFSet) (fun _ => sfun_co hL 0) (a := place c) κL (fun s => place_lev' _)
      (Q := fun v => (v 0 ∈ a.toZFSet ∧ ∀ z ∈ v 1, z ∈ v 0 ∧ ¬ z ∈ v 0) ∨ (¬ v 0 ∈ a.toZFSet ∧ ∃ ν ∈ β.toZFSet, ZFSet.pair (v 0) (ZFSet.pair (v 1) ν) ∈ dg a β ρ)) ?_ fun s y hy => ?_
    · have ma := oL ha
      have mb := oL hβ
      refine ((bq_mem vb (.cst ma)).and (by bq)).or ((bq_mem vb (.cst ma)).not.and (bq_ex (Q := fun v ν => ZFSet.pair (v 0) (ZFSet.pair (v 1) ν) ∈ dg a β ρ) (.cst mb) (bq_mem (.pair vb (.pair vb vb)) (.cst mR))))
    change ((place (s 0).1).toZFSet ∈ a.toZFSet ∧ (∀ z ∈ y, z ∈ (place (s 0).1).toZFSet ∧ ¬ z ∈ (place (s 0).1).toZFSet)) ∨ (¬ (place (s 0).1).toZFSet ∈ a.toZFSet ∧ ∃ ν ∈ β.toZFSet, ZFSet.pair (place (s 0).1).toZFSet (ZFSet.pair y ν) ∈ dg a β ρ) ↔ y = (place (q (s 0)).1).toZFSet
    rw [sub0, ozm']
    by_cases hx : a ≤ place (s 0).1
    · simp only [not_lt.mpr hx, false_and, not_false_eq_true, true_and, false_or, inR _ hx]
      exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨_, ozm'.mpr (by rw [hr]; exact rl _), h, rfl⟩⟩
    · simp only [not_le.mp hx, true_and, not_true, false_and, or_false]
      rw [hq, z0 _ hx, Ordinal.zero_div, Ordinal.toZFSet_zero]
  have kr : KF V fun s : Fin 1 → Iio c => r (s 0) := by
    refine sfun_of hL (k := 1) (F := fun _ s => (place (s 0).1).toZFSet) (fun _ => sfun_co hL 0) (a := place c) κL (fun s => place_lev' _)
      (Q := fun v => (v 0 ∈ a.toZFSet ∧ ∀ z ∈ v 1, z ∈ v 0 ∧ ¬ z ∈ v 0) ∨ (¬ v 0 ∈ a.toZFSet ∧ ∃ μ ∈ α.toZFSet, ZFSet.pair (v 0) (ZFSet.pair μ (v 1)) ∈ dg a β ρ)) ?_ fun s y hy => ?_
    · have ma := oL ha
      have mb := oL hα
      refine ((bq_mem vb (.cst ma)).and (by bq)).or ((bq_mem vb (.cst ma)).not.and (bq_ex (Q := fun v μ => ZFSet.pair (v 0) (ZFSet.pair μ (v 1)) ∈ dg a β ρ) (.cst mb) (bq_mem (.pair vb (.pair vb vb)) (.cst mR))))
    change ((place (s 0).1).toZFSet ∈ a.toZFSet ∧ (∀ z ∈ y, z ∈ (place (s 0).1).toZFSet ∧ ¬ z ∈ (place (s 0).1).toZFSet)) ∨ (¬ (place (s 0).1).toZFSet ∈ a.toZFSet ∧ ∃ μ ∈ α.toZFSet, ZFSet.pair (place (s 0).1).toZFSet (ZFSet.pair μ y) ∈ dg a β ρ) ↔ y = (place (r (s 0)).1).toZFSet
    rw [sub0, ozm']
    by_cases hx : a ≤ place (s 0).1
    · simp only [not_lt.mpr hx, false_and, not_false_eq_true, true_and, false_or, inR _ hx]
      exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨_, ozm'.mpr (by rw [hq]; exact ql (sb _)), rfl, h⟩⟩
    · simp only [not_le.mp hx, true_and, not_true, false_and, or_false]
      rw [hr, z0 _ hx, Ordinal.zero_mod, Ordinal.toZFSet_zero]
  -- both are constant on a large set
  obtain ⟨w, hw⟩ := below ha
  have big : Ioi w ∈ dfil hL H := tail_dfil hL H w
  have lq (x : Iio c) (hx : w < x) : q x < x := by
    have : a < place x.1 := by rw [← hw]; exact place_lt.mpr hx
    exact Subtype.coe_lt_coe.mp (place_lt.mp (show place (q x).1 < place x.1 from (hq x).trans_lt ((ql (sb x)).trans ((le_max_left _ _).trans_lt this))))
  have lr (x : Iio c) (hx : w < x) : r x < x := by
    have : a < place x.1 := by rw [← hw]; exact place_lt.mpr hx
    exact Subtype.coe_lt_coe.mp (place_lt.mp (show place (r x).1 < place x.1 from (hr x).trans_lt ((rl _).trans ((le_max_right _ _).trans_lt this))))
  obtain ⟨m, hm⟩ := fil_press hL H (f := fun s => q (s 0)) kq (Filter.mem_of_superset big lq)
  obtain ⟨n, hn⟩ := fil_press hL H (f := fun s => r (s 0)) kr (Filter.mem_of_superset big lr)
  have both := Filter.inter_mem hm hn
  obtain ⟨x1, h1, l1⟩ := big_pt hL H both w
  obtain ⟨x2, h2, l2⟩ := big_pt hL H both x1
  have val (x : Iio c) (hx : w < x) (h : q x = m ∧ r x = n) : place x.1 = a + (β * place m.1 + place n.1) := by
    have : a ≤ place x.1 := hw.symm.le.trans (place_lt.mpr (show w.1 < x.1 from hx)).le
    rw [← h.1, ← h.2, hq, hr, Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le this]
  exact l2.ne (Subtype.ext (place_inj ((val x1 l1 h1).trans (val x2 (l1.trans l2) h2).symm)))

/-- **κ is of the form ω^(ω^a), a > 0**, for each limit δ > κ. -/
theorem kap_closed : Closed (place c) := by
  have h1 := omega_lt hL H
  have pm : IsPrincipal (· * ·) (place c) := fun β α hβ hα => kap_mul hL H hα hβ
  rcases isPrincipal_mul_iff_le_two_or_omega0_opow_opow.mp pm with k | ⟨a, k⟩
  · exact absurd (h1.le.trans k) (not_le.mpr (by exact_mod_cast natCast_lt_omega0 2))
  · refine closed_opow.mpr ⟨a, pos_iff_ne_zero.mpr fun e => ?_, k.symm⟩
    subst e
    have k : (ω : Ordinal.{u}) ^ ((ω : Ordinal.{u}) ^ (0 : Ordinal.{u})) = place c := k
    rw [opow_zero, opow_one] at k; exact h1.ne k

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
