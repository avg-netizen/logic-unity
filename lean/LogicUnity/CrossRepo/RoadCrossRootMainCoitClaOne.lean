import LogicUnity.CrossRepo.RoadCrossRootMainCoitClaMul
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlus
import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapLevel

/-!
# κ + ω ≤ κ⁺ of L[V] for each infinite κ

`plus_om`, with no condition on V and none on κ but ω ≤ κ. So a level of length ≥ κ⁺ of L[V] has length ≥ κ + ω, and `kap_closed` applies to it: `closed_plus`.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel Cert Bnd

set_option autoImplicit false

universe u

variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}}

theorem onto_succ (hκ : ω ≤ κ) {e : Ordinal.{u}} (h : OntoV V κ (Bnd.Od e)) : OntoV V κ (Bnd.Od (Order.succ e)) := by
  obtain ⟨E, f, hf, h1, h2⟩ := h
  let b := max E (max κ e) + ω
  have lb : Order.IsSuccLimit b := isSuccLimit_add _ isSuccLimit_omega0
  have lim : Order.IsSuccLimit (b + ω) := isSuccLimit_add _ isSuccLimit_omega0
  haveI : Fact (Order.IsSuccLimit b) := ⟨lb⟩
  haveI : Fact (Order.IsSuccLimit (b + ω)) := ⟨lim⟩
  have l1 : b < b + ω := lt_add_of_pos_right _ omega0_pos
  have l0 : max E (max κ e) < b := lt_add_of_pos_right _ omega0_pos
  have mf : f ∈ Lev V b := lev_mono ((le_max_left _ _).trans l0.le) hf
  have κb : κ < b := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt l0
  have eb : e < b := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt l0
  have o {x : Ordinal.{u}} (h : x < b) : x.toZFSet ∈ Lev V b := (ord_mem _ _).mpr h
  have up {x : ZFSet.{u}} (h : x ∈ Lev V b) : x ∈ Lev V (b + ω) := lev_mono l1.le h
  have mB : bx V b ∈ Lev V (b + ω) := lev_mono (lim.succ_lt l1).le (bx_mem V _)
  have cp {x y : ZFSet.{u}} (hx : x ∈ Lev V b) (hy : y ∈ Lev V b) : ZFSet.pair x y ∈ Lev V b := (BF.pair (k := 0) (.cst hx) (.cst hy)).into (v := Fin.elim0) fun i => i.elim0
  let P (z : ZFSet.{u}) : Prop := z = ZFSet.pair (0 : Ordinal.{u}).toZFSet e.toZFSet ∨ (∃ j ∈ (ω : Ordinal.{u}).toZFSet, ∃ y ∈ bx V b, ZFSet.pair j y ∈ f ∧ z = ZFSet.pair (j ∪ {j}) y) ∨
    ∃ x ∈ κ.toZFSet, ¬ x ∈ (ω : Ordinal.{u}).toZFSet ∧ ∃ y ∈ bx V b, ZFSet.pair x y ∈ f ∧ z = ZFSet.pair x y
  have hP : Bq V (b + ω) 1 fun v => P (v 0) := by
    have m0 := up (o (lb.bot_lt : 0 < b))
    have me := up (o eb)
    have mo := up (o (hκ.trans_lt κb))
    have mκ := up (o κb)
    have mf := up mf
    refine (bq_eq vb (.pair (.cst m0) (.cst me))).or (Bq.or ?_ ?_)
    · exact bq_ex (Q := fun v j => ∃ y ∈ bx V b, ZFSet.pair j y ∈ f ∧ v 0 = ZFSet.pair (j ∪ {j}) y) (.cst mo)
        (bq_ex (Q := fun v y => ZFSet.pair (v 1) y ∈ f ∧ v 0 = ZFSet.pair (v 1 ∪ {v 1}) y) (.cst mB) ((bq_mem (.pair vb vb) (.cst mf)).and (bq_eq vb (.pair (.uni vb (.sing vb)) vb))))
    · exact bq_ex (Q := fun v x => ¬ x ∈ (ω : Ordinal.{u}).toZFSet ∧ ∃ y ∈ bx V b, ZFSet.pair x y ∈ f ∧ v 0 = ZFSet.pair x y) (.cst mκ)
        ((bq_mem vb (.cst mo)).not.and (bq_ex (Q := fun v y => ZFSet.pair (v 1) y ∈ f ∧ v 0 = ZFSet.pair (v 1) y) (.cst mB) ((bq_mem (.pair vb vb) (.cst mf)).and (bq_eq vb (.pair vb vb)))))
  have su (j : Ordinal.{u}) : j.toZFSet ∪ {j.toZFSet} = (Order.succ j).toZFSet := by
    ext z; rw [ZFSet.mem_union, ZFSet.mem_singleton, Ordinal.mem_toZFSet_iff, Ordinal.mem_toZFSet_iff]
    constructor
    · rintro (⟨a, h, rfl⟩ | rfl)
      · exact ⟨a, h.trans (Order.lt_succ j), rfl⟩
      · exact ⟨j, Order.lt_succ j, rfl⟩
    · rintro ⟨a, h, rfl⟩
      exact (Order.lt_succ_iff.mp h).lt_or_eq.imp (fun h => ⟨a, h, rfl⟩) fun h => by rw [h]
  have mz {z : ZFSet.{u}} : z ∈ ZFSet.sep P (bx V b) ↔ z ∈ Lev V b ∧ P z := by rw [ZFSet.mem_sep, mem_bx]
  refine ⟨b + ω, _, set_mem hP mB, fun a y y' h h' => ?_, ?_⟩
  · rcases (mz.mp h).2 with k | ⟨_, k1, _, -, k2, k⟩ | ⟨_, -, k1, _, -, k2, k⟩ <;> rcases (mz.mp h').2 with q | ⟨_, q1, _, -, q2, q⟩ | ⟨_, -, q1, _, -, q2, q⟩ <;>
      obtain ⟨k3, rfl⟩ := ZFSet.pair_inj.mp k <;> obtain ⟨q3, rfl⟩ := ZFSet.pair_inj.mp q
    · rfl
    · obtain ⟨j, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp q1
      rw [k3, su] at q3; exact absurd (Ordinal.toZFSet_injective q3) (Order.bot_lt_succ j).ne
    · exact absurd (by rw [← q3, k3]; exact ozm'.mpr omega0_pos) q1
    · obtain ⟨j, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp k1
      rw [q3, su] at k3; exact absurd (Ordinal.toZFSet_injective k3) (Order.bot_lt_succ j).ne
    · obtain ⟨j, -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp k1
      obtain ⟨j', -, rfl⟩ := Ordinal.mem_toZFSet_iff.mp q1
      rw [k3, su, su] at q3
      obtain rfl := Order.succ_injective (Ordinal.toZFSet_injective q3)
      exact h1 _ _ _ k2 q2
    · obtain ⟨j, hj, rfl⟩ := Ordinal.mem_toZFSet_iff.mp k1
      exact absurd (by rw [← q3, k3, su]; exact ozm'.mpr (isSuccLimit_omega0.succ_lt hj)) q1
    · exact absurd (by rw [← k3, q3]; exact ozm'.mpr omega0_pos) k1
    · obtain ⟨j, hj, rfl⟩ := Ordinal.mem_toZFSet_iff.mp q1
      exact absurd (by rw [← k3, q3, su]; exact ozm'.mpr (isSuccLimit_omega0.succ_lt hj)) k1
    · subst k3; subst q3; exact h1 _ _ _ k2 q2
  · rintro _ ⟨x, hx, rfl⟩
    rcases (Order.lt_succ_iff.mp hx).lt_or_eq with l | rfl
    · obtain ⟨a, ha, k⟩ := h2 _ ⟨x, l, rfl⟩
      have mx := o (l.trans eb)
      rcases lt_or_ge a ω with q | q
      · refine ⟨Order.succ a, (isSuccLimit_omega0.succ_lt q).trans_le hκ, mz.mpr ⟨cp (o (((isSuccLimit_omega0.succ_lt q).trans_le hκ).trans κb)) mx, .inr (.inl ⟨_, ozm'.mpr q, _, mem_bx.mpr mx, k, by rw [su]⟩)⟩⟩
      · exact ⟨a, ha, mz.mpr ⟨cp (o (ha.trans κb)) mx, .inr (.inr ⟨_, ozm'.mpr ha, fun h => not_lt.mpr q (ozm'.mp h), _, mem_bx.mpr mx, k, rfl⟩)⟩⟩
    · exact ⟨0, omega0_pos.trans_le hκ, mz.mpr ⟨cp (o lb.bot_lt) (o eb), .inl rfl⟩⟩

theorem onto_self : OntoV V κ (Bnd.Od κ) := by
  have lim : Order.IsSuccLimit (κ + ω) := isSuccLimit_add _ isSuccLimit_omega0
  haveI : Fact (Order.IsSuccLimit (κ + ω)) := ⟨lim⟩
  have mκ : κ.toZFSet ∈ Lev V (κ + ω) := (ord_mem _ _).mpr (lt_add_of_pos_right _ omega0_pos)
  have m : im (fun x => ZFSet.pair x x) κ.toZFSet ∈ Lev V (κ + ω) := (BF.im (k := 0) (h := fun _ x => ZFSet.pair x x) (.cst mκ) (.pair vb vb)).into (v := Fin.elim0) fun i => i.elim0
  refine ⟨_, _, m, fun a y y' h h' => ?_, ?_⟩
  · obtain ⟨_, -, h⟩ := mem_im.mp h; obtain ⟨_, -, h'⟩ := mem_im.mp h'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h; obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h'; rfl
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, mem_im.mpr ⟨_, ozm'.mpr hx, rfl⟩⟩

/-- **κ + ω ≤ κ⁺ of L[V]**, for each infinite κ. -/
theorem plus_om (hκ : ω ≤ κ) : κ + ω ≤ plus V κ := by
  have key (n : ℕ) : OntoV V κ (Bnd.Od (κ + n)) := by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]; exact onto_self
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]; exact onto_succ hκ ih
  refine le_of_forall_lt fun x hx => ?_
  rcases lt_or_ge x κ with l | l
  · exact l.trans (onto_iff.mp onto_self)
  · obtain ⟨r, rfl⟩ := exists_add_of_le l
    obtain ⟨n, rfl⟩ := lt_omega0.mp ((add_lt_add_iff_left κ).mp hx)
    exact onto_iff.mp (key n)

/-- κ is closed if V is normal on κ up to κ⁺ of L[V], κ infinite. -/
theorem closed_len {δ : Ordinal.{u}} (h : κ + ω ≤ δ) (H : NormalAt V κ δ) : Closed κ := by
  have t : typeLT (κ + ω).ToType = κ + ω := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := (κ + ω).ToType) ((lt_add_of_pos_right κ omega0_pos).trans_eq t.symm)
  have := kap_closed (A := (κ + ω).ToType) (c := c) (V := V) (by rw [t]; exact isSuccLimit_add _ isSuccLimit_omega0) (by rw [hc, t]; exact Stg.NormalAt.anti h H)
  rwa [hc] at this

theorem closed_plus {δ : Ordinal.{u}} (hκ : ω ≤ κ) (h : plus V κ ≤ δ) (H : NormalAt V κ δ) : Closed κ := closed_len ((plus_om hκ).trans h) H

/-- For each limit δ > κ. -/
theorem closed_lim {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (h : κ < δ) (H : NormalAt V κ δ) : Closed κ := closed_len (add_om h hδ) H

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
