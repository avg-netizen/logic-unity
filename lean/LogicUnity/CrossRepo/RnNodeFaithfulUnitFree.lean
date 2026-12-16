import LogicUnity.CrossRepo.RnNodeFaithfulNestBoundary
import LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnRow1Exactness
import LogicUnity.CrossRepo.RnEncoderUnitForest
import R1Calculator

/-!
# Complete rank-faithfulness and exact `κ`-index / `lh₁` calibration of `E'` on all unit-free terms

Continues A-R1134 (`RnNodeFaithfulNestBoundary`, I-1 Component 5 / Front 2) by calibrating
the nested-init node encoder `E'` on **all** nonempty unit-free `UnitForest.U` terms
(`UnitFree x ∧ x ≠ .nil`, covering every rank `0 < U.t x < ε₀`, including non-CNF forests).

## Main results

1. **Exact `lhVal = principalSum` identity below `ε₀` (§1).**
   * `kappaVal_omega_opow`: for every `a : NONote` with `a.val ≠ 0`, `kappaVal rows (ω ^ a.repr) = ω ^ a.repr`.
   * `lhVal_eq_principalSum`: for every `a : NONote`, `lhVal a.repr = (R1Calculator.principalSum a.val).repr`.
   * `lhVal_omega_opow`: for every `0 < β < ε₀`, `lhVal (ω ^ β) = ω ^ β + lhVal β`.
2. **Exact structural isomorphism between `UnitFree` terms and `R1Calculator.OrderedForest.Forest` (§2).**
   * `N_eq_self_of_unitFree`: `N x = x` for every `UnitFree x`.
   * `toForest_size`, `toForest_weight_repr`, `t_lt_eps0_of_unitFree`: `(toForest x).size = size (E' x)`,
     `(toForest x).weight.repr = U.t x < ε₀`, `rel (E' x) 1 i j ↔ forestRel (toForest x) i j`,
     and `rel (E' x) 2 i j ↔ i = j`.
3. **Exact `canonicalValue 2 (E' x)` and `valueIndex` calibration on all nonempty `UnitFree` terms (§3).**
   * Finite rank (`U.t x = (n + 1 : ℕ)`): `canonicalValue 2 (E' x) = n` and `valueIndex (E'Canon x) = n`.
   * Infinite rank (`ω ≤ U.t x < ε₀`): `canonicalValue 2 (E' x) = lhVal (U.t x)`,
     `valueIndex (E'Canon x) = U.t x`, and `E'Canon x = RnEncoderUnitForest.encoder 2 x _`
     (literal equality between constructive `E'` and A-R1053's abstract `encoder` on all
     infinite unit-free terms below `ε₀`).
4. **Global strict rank-faithfulness on `UnitFree⁺` and `FragNExt ∪ UnitFree⁺` (§4).**
   * `faithful_unitFree_le`, `faithful_unitFree`, `faithful_unitFree_eq`.
   * `faithfulNestUnitFree_le`, `faithfulNestUnitFree`, `faithfulNestUnitFree_eq`.
5. **`R1Calculator` decidable corroborations (`by decide`) (§5)** including `ω^(ω^ω + ω)`.
-/

namespace LogicUnity.CrossRepo.RnNodeFaithfulUnitFree

open Ordinal
open OriginalProblems.Patterns
open Proofs.N61
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnEncoderUnitForest
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnKappaRecursion
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnNodeFaithful
open LogicUnity.CrossRepo.RnNodeFaithfulFragment
open LogicUnity.CrossRepo.RnNodeFaithfulB
open LogicUnity.CrossRepo.RnNodeFaithfulBNest
open LogicUnity.CrossRepo.RnNodeFaithfulBNestWQO
open LogicUnity.CrossRepo.RnNodeFaithfulNestBoundary
open LogicUnity.CrossRepo.RnLimitRowCode (leaves leaves_value leaves_noEmptyUnit)
open LogicUnity.CrossRepo.RnLimitIterationSource (repeated first_repeated_value)
open LogicUnity.CrossRepo.RnUnitWrapping (NoEmptyUnit)
open LogicUnity.CrossRepo.RnNodeEncoderFaithfulness (J_one_nat)
open R1Calculator
open R1Calculator.OrderedForest

/-! ### 1. Exact `lhVal = principalSum` and `kappaVal (ω ^ β) = ω ^ β` below `ε₀` -/

private theorem omega_lt_eps0 : (ω : Ordinal.{0}) < ε₀ := by
  have h : (ONote.oadd (ONote.oadd .zero 1 .zero) 1 .zero).repr = ω := by simp [ONote.repr]
  rw [← h]
  exact RnLowChains.note_repr_lt_epsilon _

private theorem note_repr_lt_canonicalAnswer (a : NONote) : a.repr < canonicalAnswer 2 :=
  lt_canonicalAnswer_of_le_eps0 (RnLowChains.note_repr_lt_epsilon a.val).le

private theorem lhVal_mul_nat {α : Ordinal.{0}} (hα : α < ε₀) :
    ∀ n : ℕ, lhVal (α * (n : Ordinal.{0})) = lhVal α * (n : Ordinal.{0})
  | 0 => by simp [lhVal_zero]
  | n + 1 => by
    have hαn : α * (n : Ordinal.{0}) < ε₀ := by
      obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hα
      rw [← ha]
      haveI : ONote.NF a.val := a.property
      have hmul : (a.val * ONote.ofNat n).repr = a.repr * (n : Ordinal.{0}) := by
        change (a.val * ONote.ofNat n).repr = a.val.repr * (n : Ordinal.{0})
        simp [ONote.repr_mul, ONote.repr_ofNat]
      rw [← hmul]
      exact RnLowChains.note_repr_lt_epsilon _
    rw [Nat.cast_succ, mul_add_one, mul_add_one,
      lhVal_add (lt_canonicalAnswer_of_le_eps0 hαn.le) (lt_canonicalAnswer_of_le_eps0 hα.le),
      lhVal_mul_nat hα n]

private theorem principalSum_lt_omega_opow_of_lt {e : ONote} (he_pos : (0 : Ordinal.{0}) < e.repr) :
    ∀ {d : ONote}, ONote.NF d → d.repr < ω ^ e.repr → (principalSum d).repr < ω ^ e.repr
  | .zero, _, _ => by simp [Ordinal.opow_pos]
  | .oadd ed nd bd, hd, hdl => by
    have hed_lt : ed.repr < e.repr := by
      have hle : ω ^ ed.repr ≤ (ONote.oadd ed nd bd).repr := ONote.omega0_le_oadd ed nd bd
      exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).1 (hle.trans_lt hdl)
    have hpow_ed : ω ^ ed.repr < ω ^ e.repr :=
      (Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 hed_lt
    have hps_ed : (principalSum ed).repr < ω ^ e.repr :=
      (principalSum_repr_lt_omega_opow hd.fst).trans hpow_ed
    have hhead : ω ^ ed.repr + (principalSum ed).repr < ω ^ e.repr :=
      Ordinal.isPrincipal_add_omega0_opow _ hpow_ed hps_ed
    have hmul : (ω ^ ed.repr + (principalSum ed).repr) * (nd.val : Ordinal.{0}) < ω ^ e.repr :=
      Ordinal.mul_lt_omega0_opow he_pos hhead (Ordinal.natCast_lt_omega0 _)
    have hbd_lt : bd.repr < ω ^ e.repr :=
      lt_trans (hd.snd'.repr_lt.trans_le (ONote.omega0_le_oadd ed nd bd)) hdl
    rw [principalSum_step_repr nd hd]
    exact Ordinal.isPrincipal_add_omega0_opow _ hmul
      (principalSum_lt_omega_opow_of_lt he_pos hd.snd hbd_lt)

private theorem principalSum_eq_lhVal_aux :
    ∀ α : Ordinal.{0}, α < ε₀ →
      ∀ a : NONote, a.repr = α → lhVal α = (principalSum a.val).repr := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hαlt a ha
    cases hv : a.val with
    | zero =>
      have hα0 : α = 0 := by rw [← ha]; change a.val.repr = 0; rw [hv]; rfl
      subst hα0
      simp [lhVal_zero]
    | oadd e n b =>
      have hnf : ONote.NF (ONote.oadd e n b) := hv ▸ a.property
      have he_nf : ONote.NF e := hnf.fst
      have hb_nf : ONote.NF b := hnf.snd
      have ha_eq : α = ω ^ e.repr * (n.val : Ordinal.{0}) + b.repr := by
        rw [← ha]; change a.val.repr = _; rw [hv]; simp [ONote.repr]
      have hpow_lt_eps : ω ^ e.repr < ε₀ := by
        have h1 : (ONote.oadd e 1 0).repr = ω ^ e.repr := by simp [ONote.repr]
        rw [← h1]
        exact RnLowChains.note_repr_lt_epsilon _
      have hb_lt_eps : b.repr < ε₀ := RnLowChains.note_repr_lt_epsilon b
      -- Step 1: lhVal (ω ^ e.repr) = ω ^ e.repr + (principalSum e).repr
      have hpow_lh : lhVal (ω ^ e.repr) = ω ^ e.repr + (principalSum e).repr := by
        by_cases he0 : e = 0
        · subst he0
          simp [lhVal_one]
        · have he_pos : (0 : Ordinal.{0}) < e.repr := by
            have hne : e.repr ≠ 0 := by
              intro h0
              exact he0 ((@ONote.repr_inj e 0 he_nf ONote.NF.zero).1 (by simpa using h0))
            exact pos_iff_ne_zero.2 hne
          have hlim : Order.IsSuccLimit (ω ^ e.repr) :=
            Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 he_pos.ne'
          have hca : ω ^ e.repr < canonicalAnswer 2 :=
            lt_canonicalAnswer_of_le_eps0 hpow_lt_eps.le
          have hR := RnWilken313.presents_rows
          have hkap : kappaVal RnWilken313.rows (ω ^ e.repr) = ω ^ e.repr := by
            refine le_antisymm ?_ (le_kappaVal hR hca)
            rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hca]
            haveI : Small.{0} (Set.Iio (ω ^ e.repr)) := small_Iio _
            refine ciSup_le' fun ξ => ?_
            have hξ_lt_α : ξ.1 < α := by
              have h1 : ω ^ e.repr ≤ α := by
                rw [ha_eq]
                have hn1 : (1 : Ordinal.{0}) ≤ (n.val : Ordinal.{0}) := by exact_mod_cast n.pos
                have hmul1 : ω ^ e.repr ≤ ω ^ e.repr * (n.val : Ordinal.{0}) := by
                  simpa using mul_le_mul_right hn1 (ω ^ e.repr)
                exact hmul1.trans le_self_add
              exact ξ.2.trans_le h1
            have hξ_lt_eps : ξ.1 < ε₀ := hξ_lt_α.trans hαlt
            obtain ⟨c, hc⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hξ_lt_eps
            rw [ih ξ.1 hξ_lt_α hξ_lt_eps c hc]
            have hc_lt : c.val.repr < ω ^ e.repr := by change c.repr < _; rw [hc]; exact ξ.2
            exact (principalSum_lt_omega_opow_of_lt he_pos c.property hc_lt).le
          have hlh1 : IsLh (RnWilken313.rows 1) (ω ^ e.repr) (lhVal (ω ^ e.repr)) := by
            simpa [hkap] using (kappaVal_spec hR hca).2.1
          let pe : NONote := ⟨ONote.oadd e 1 0, ONote.NF.oadd he_nf 1 ONote.NFBelow.zero⟩
          have hpe_repr : pe.repr = ω ^ e.repr := by
            change (ONote.oadd e 1 0).repr = _; simp [ONote.repr]
          have hlh2 : IsLh (RnWilken313.rows 1) (ω ^ e.repr) (endpointNF pe).repr := by
            simpa [hpe_repr] using pureR2_isLh_note hR pe
          have heq : lhVal (ω ^ e.repr) = (endpointNF pe).repr :=
            le_antisymm (hlh2.2 hlh1.1) (hlh1.2 hlh2.1)
          rw [heq]
          change (endpoint (ONote.oadd e 1 0)).repr = _
          rw [endpoint_principal_repr e he_nf]
          simp [ONote.repr]
      -- Step 2: combine with n and b via lhVal_add and lhVal_mul_nat
      have hb_lt_α : b.repr < α := by
        rw [ha_eq]
        have hlt1 : b.repr < ω ^ e.repr := hnf.snd'.repr_lt
        have hle1 : ω ^ e.repr ≤ ω ^ e.repr * (n.val : Ordinal.{0}) := by
          have hn1 : (1 : Ordinal.{0}) ≤ (n.val : Ordinal.{0}) := by exact_mod_cast n.pos
          simpa using mul_le_mul_right hn1 (ω ^ e.repr)
        exact (hlt1.trans_le hle1).trans_le le_self_add
      have hmul_lt_eps : ω ^ e.repr * (n.val : Ordinal.{0}) < ε₀ := by
        have h1 : (ONote.oadd e n 0).repr = ω ^ e.repr * (n.val : Ordinal.{0}) := by
          simp [ONote.repr]
        rw [← h1]
        exact RnLowChains.note_repr_lt_epsilon _
      rw [ha_eq, lhVal_add (lt_canonicalAnswer_of_le_eps0 hmul_lt_eps.le)
            (lt_canonicalAnswer_of_le_eps0 hb_lt_eps.le),
          lhVal_mul_nat hpow_lt_eps n.val, hpow_lh,
          ih b.repr hb_lt_α hb_lt_eps ⟨b, hb_nf⟩ rfl]
      exact (principalSum_step_repr n hnf).symm

/-- **Exact `lhVal = principalSum` identity below `ε₀`**: for every normal notation
`a : NONote`, `lh₁(κ_{a.repr}) = (R1Calculator.principalSum a.val).repr`. -/
theorem lhVal_eq_principalSum (a : NONote) :
    lhVal a.repr = (principalSum a.val).repr :=
  principalSum_eq_lhVal_aux a.repr (RnLowChains.note_repr_lt_epsilon a.val) a rfl

/-- For every `β < ε₀`, `lhVal (ω ^ β) = ω ^ β + lhVal β`. -/
theorem lhVal_omega_opow {β : Ordinal.{0}} (hβ : β < ε₀) :
    lhVal (ω ^ β) = ω ^ β + lhVal β := by
  obtain ⟨e, he⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ
  subst he
  let pe : NONote := ⟨ONote.oadd e.val 1 0, ONote.NF.oadd e.property 1 ONote.NFBelow.zero⟩
  have hpe_repr : pe.repr = ω ^ e.repr := by
    change (ONote.oadd e.val 1 0).repr = e.val.repr |> fun _ => _
    change (ONote.oadd e.val 1 0).repr = ω ^ e.val.repr
    simp [ONote.repr]
  have h1 := lhVal_eq_principalSum pe
  rw [hpe_repr] at h1
  rw [h1, lhVal_eq_principalSum e]
  change (principalSum (ONote.oadd e.val 1 0)).repr = ω ^ e.val.repr + (principalSum e.val).repr
  rw [principalSum_step_repr 1 pe.property]
  simp

/-- For every `α < ε₀`, `lhVal α < ε₀`. -/
theorem lhVal_lt_eps0 {α : Ordinal.{0}} (hα : α < ε₀) : lhVal α < ε₀ := by
  obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hα
  rw [← ha, lhVal_eq_principalSum a]
  exact RnLowChains.note_repr_lt_epsilon _

/-- For every `0 < β < ε₀`, `kappaVal rows (ω ^ β) = ω ^ β` in every pure-`R₂` presentation. -/
theorem kappaVal_omega_opow {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {β : Ordinal.{0}} (hβpos : 0 < β) (hβ : β < ε₀) :
    kappaVal rows (ω ^ β) = ω ^ β := by
  obtain ⟨e, he⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hβ
  subst he
  have hpow_lt_eps : ω ^ e.repr < ε₀ := by
    have h1 : (ONote.oadd e.val 1 0).repr = ω ^ e.val.repr := by simp [ONote.repr]
    change ω ^ e.val.repr < ε₀
    rw [← h1]
    exact RnLowChains.note_repr_lt_epsilon _
  have hca : ω ^ e.repr < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 hpow_lt_eps.le
  have hlim : Order.IsSuccLimit (ω ^ e.repr) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hβpos.ne'
  refine le_antisymm ?_ (le_kappaVal hR hca)
  rw [← iSup_lhVal_eq_kappaVal_limit hR hlim hca]
  haveI : Small.{0} (Set.Iio (ω ^ e.repr)) := small_Iio _
  refine ciSup_le' fun ξ => ?_
  have hξ_lt_eps : ξ.1 < ε₀ := ξ.2.trans hpow_lt_eps
  obtain ⟨c, hc⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hξ_lt_eps
  rw [← hc, lhVal_eq_principalSum c]
  have hc_lt : c.val.repr < ω ^ e.val.repr := by change c.repr < ω ^ e.repr; rw [hc]; exact ξ.2
  exact (principalSum_lt_omega_opow_of_lt hβpos c.property hc_lt).le

/-! ### 2. `UnitFree` terms and structural isomorphism with `R1Calculator.OrderedForest.Forest` -/

/-- A `UnitForest.U` term containing no `.unit` constructor. -/
def UnitFree : U → Prop
  | .nil => True
  | .child i c => UnitFree i ∧ UnitFree c
  | .unit _ _ => False

theorem epsB_eq_false_of_unitFree : ∀ {x : U}, UnitFree x → epsB x = false
  | .nil, _ => rfl
  | .child .nil c, h => by
    show epsB c = false
    exact epsB_eq_false_of_unitFree h.2
  | .child (.child _ _) _, _ => rfl
  | .child (.unit _ _) _, h => False.elim h.1
  | .unit _ _, h => False.elim h

theorem N_strip_eq_self_of_unitFree : ∀ {x : U}, UnitFree x → N x = x ∧ strip x = x
  | .nil, _ => ⟨rfl, rfl⟩
  | .child .nil c, h => by
    have ⟨_, hsc⟩ := N_strip_eq_self_of_unitFree h.2
    have he := epsB_eq_false_of_unitFree h.2
    refine ⟨?_, ?_⟩
    · show U.child (N .nil) (strip c) = U.child .nil c
      rw [hsc]; rfl
    · show (if epsB c then strip c else U.child .nil (strip c)) = U.child .nil c
      rw [he, hsc]; rfl
  | .child (.child a b) c, h => by
    have ⟨hni, _⟩ := N_strip_eq_self_of_unitFree h.1
    have ⟨_, hsc⟩ := N_strip_eq_self_of_unitFree h.2
    refine ⟨?_, ?_⟩
    · show U.child (N (.child a b)) (strip c) = U.child (.child a b) c
      rw [hni, hsc]
    · show U.child (N (.child a b)) (strip c) = U.child (.child a b) c
      rw [hni, hsc]
  | .child (.unit _ _) _, h => False.elim h.1
  | .unit _ _, h => False.elim h

theorem N_eq_self_of_unitFree {x : U} (hx : UnitFree x) : N x = x :=
  (N_strip_eq_self_of_unitFree hx).1

theorem noEmptyUnit_of_unitFree : ∀ {x : U}, UnitFree x → NoEmptyUnit x
  | .nil, _ => trivial
  | .child _ _, h => ⟨noEmptyUnit_of_unitFree h.1, noEmptyUnit_of_unitFree h.2⟩
  | .unit _ _, h => False.elim h

theorem initFree_of_unitFree : ∀ {x : U}, UnitFree x → InitFree x
  | .nil, _ => trivial
  | .child _ _, h => ⟨initFree_of_unitFree h.1, initFree_of_unitFree h.2⟩
  | .unit _ _, h => False.elim h

theorem tg'_eq_zero_of_unitFree : ∀ {x : U}, UnitFree x → ∀ i, tg' (lay' x) i = 0
  | .nil, _, _ => rfl
  | .child a b, h, i => by
    simp only [lay']
    by_cases hi : i < (lay' a).length
    · rw [tg'_append_left hi]
      exact tg'_eq_zero_of_unitFree h.1 i
    · rw [tg'_append_right (Nat.le_of_not_lt hi)]
      cases hj : i - (lay' a).length with
      | zero => rfl
      | succ k => exact tg'_eq_zero_of_unitFree h.2 k
  | .unit _ _, h, _ => False.elim h

/-- Concatenation of `R1Calculator.OrderedForest.Forest` values (left-to-right). -/
def forestAppend : Forest → Forest → Forest
  | .nil, G => G
  | .cons c r, G => .cons c (forestAppend r G)

theorem forestAppend_size : ∀ F G : Forest, (forestAppend F G).size = F.size + G.size
  | .nil, G => by simp [forestAppend]
  | .cons c r, G => by
    simp only [forestAppend, Forest.size, forestAppend_size r G]
    omega

theorem forestAppend_weight_repr : ∀ F G : Forest,
    (forestAppend F G).weight.repr = F.weight.repr + G.weight.repr
  | .nil, G => by simp [forestAppend]
  | .cons c r, G => by
    simp only [forestAppend, Forest.weight_cons_repr, forestAppend_weight_repr r G, add_assoc]

/-- Convert a `UnitFree` term in `UnitForest.U` to `R1Calculator.OrderedForest.Forest`,
preserving preorder size, row-1 structure, and ordinal weight. -/
def toForest : U → Forest
  | .nil => .nil
  | .child i c => forestAppend (toForest i) (.cons (toForest c) .nil)
  | .unit _ _ => .nil

theorem toForest_size : ∀ {x : U}, UnitFree x → (toForest x).size = (lay' x).length
  | .nil, _ => rfl
  | .child i c, h => by
    simp only [toForest, lay', forestAppend_size, Forest.size, List.length_append, List.length_cons]
    rw [toForest_size h.1, toForest_size h.2]
  | .unit _ _, h => False.elim h

theorem toForest_weight_repr : ∀ {x : U}, UnitFree x → (toForest x).weight.repr = U.t x
  | .nil, _ => by simp [toForest, U.t]
  | .child i c, h => by
    simp only [toForest, U.t, forestAppend_weight_repr, Forest.weight_cons_repr,
      Forest.weight_nil, ONote.repr_zero, add_zero]
    rw [toForest_weight_repr h.1, toForest_weight_repr h.2]
  | .unit _ _, h => False.elim h

theorem toForest_size_pos {x : U} (hx : UnitFree x) (hne : x ≠ .nil) : 0 < (toForest x).size := by
  cases x with
  | nil => exact (hne rfl).elim
  | child i c =>
    simp only [toForest, forestAppend_size, Forest.size]
    omega
  | unit _ _ => exact False.elim hx

/-- Every `UnitFree` term has rank strictly below `ε₀`. -/
theorem t_lt_eps0_of_unitFree {x : U} (hx : UnitFree x) : U.t x < ε₀ := by
  rw [← toForest_weight_repr hx]
  exact RnLowChains.note_repr_lt_epsilon (toForest x).weight

/-- The row-1 (ancestor/self) preorder relation on an `R1Calculator.OrderedForest.Forest`. -/
def forestRel : (F : Forest) → Fin F.size → Fin F.size → Prop
  | .nil, i, _ => Fin.elim0 i
  | .cons c r, i, j =>
      i.val = j.val ∨
      (i.val = 0 ∧ j.val ≤ c.size) ∨
      (∃ ic jc : Fin c.size, i.val = ic.val + 1 ∧ j.val = jc.val + 1 ∧ forestRel c ic jc) ∨
      (∃ ir jr : Fin r.size,
        i.val = c.size + 1 + ir.val ∧ j.val = c.size + 1 + jr.val ∧ forestRel r ir jr)

theorem forestRel_refl : ∀ (F : Forest) (i : Fin F.size), forestRel F i i
  | .nil, i => Fin.elim0 i
  | .cons _ _, _ => Or.inl rfl

theorem forestRel_le : ∀ (F : Forest) (i j : Fin F.size), forestRel F i j → i.val ≤ j.val
  | .nil, i, _, _ => Fin.elim0 i
  | .cons c r, i, j, h => by
    rcases h with heq | ⟨hi0, _⟩ | ⟨ic, jc, hi, hj, hcr⟩ | ⟨ir, jr, hi, hj, hrr⟩
    · omega
    · omega
    · have := forestRel_le c ic jc hcr; omega
    · have := forestRel_le r ir jr hrr; omega

theorem forestRel_append (F G : Forest) (i j : Fin (forestAppend F G).size) :
    forestRel (forestAppend F G) i j ↔
      (∃ iF jF : Fin F.size, i.val = iF.val ∧ j.val = jF.val ∧ forestRel F iF jF) ∨
      (∃ iG jG : Fin G.size, i.val = F.size + iG.val ∧ j.val = F.size + jG.val ∧ forestRel G iG jG) := by
  induction F with
  | nil =>
    simp only [forestAppend, Forest.size, Nat.zero_add]
    constructor
    · intro h; right; exact ⟨i, j, rfl, rfl, h⟩
    · rintro (⟨iF, _, _, _, _⟩ | ⟨iG, jG, hi, hj, hG⟩)
      · exact Fin.elim0 iF
      · have hi' : i = iG := Fin.ext hi
        have hj' : j = jG := Fin.ext hj
        rwa [hi', hj']
  | cons c r _ ihr =>
    have hsz := forestAppend_size r G
    constructor
    · intro h
      rcases h with heq | ⟨hi0, hle⟩ | ⟨ic, jc, hi, hj, hcr⟩ | ⟨ir, jr, hi, hj, hrr⟩
      · by_cases hiF : i.val < (Forest.cons c r).size
        · left
          refine ⟨⟨i.val, hiF⟩, ⟨j.val, by omega⟩, rfl, rfl, Or.inl heq⟩
        · right
          have hi2 : i.val < c.size + (forestAppend r G).size + 1 := i.2
          have hgi : i.val - (Forest.cons c r).size < G.size := by simp only [Forest.size] at hiF ⊢; omega
          have hgj : j.val - (Forest.cons c r).size < G.size := by omega
          refine ⟨⟨i.val - (Forest.cons c r).size, hgi⟩,
            ⟨j.val - (Forest.cons c r).size, hgj⟩,
            by dsimp; simp only [Forest.size] at hiF ⊢; omega,
            by dsimp; simp only [Forest.size] at hiF ⊢; omega, ?_⟩
          have heq' : (⟨i.val - (Forest.cons c r).size, hgi⟩ : Fin G.size) =
              ⟨j.val - (Forest.cons c r).size, hgj⟩ := Fin.ext (by dsimp; omega)
          rw [← heq']; exact forestRel_refl G _
      · left
        have hjF : j.val < (Forest.cons c r).size := by simp only [Forest.size]; omega
        have hiF : i.val < (Forest.cons c r).size := by simp only [Forest.size]; omega
        refine ⟨⟨i.val, hiF⟩, ⟨j.val, hjF⟩, rfl, rfl, Or.inr (Or.inl ⟨hi0, hle⟩)⟩
      · left
        have hiF : i.val < (Forest.cons c r).size := by simp only [Forest.size]; have := ic.2; omega
        have hjF : j.val < (Forest.cons c r).size := by simp only [Forest.size]; have := jc.2; omega
        refine ⟨⟨i.val, hiF⟩, ⟨j.val, hjF⟩, rfl, rfl,
          Or.inr (Or.inr (Or.inl ⟨ic, jc, hi, hj, hcr⟩))⟩
      · rcases (ihr ir jr).1 hrr with ⟨ir', jr', hir, hjr, hrel⟩ | ⟨iG, jG, hiG, hjG, hrel⟩
        · left
          have hiF : i.val < (Forest.cons c r).size := by simp only [Forest.size]; have := ir'.2; omega
          have hjF : j.val < (Forest.cons c r).size := by simp only [Forest.size]; have := jr'.2; omega
          refine ⟨⟨i.val, hiF⟩, ⟨j.val, hjF⟩, rfl, rfl,
            Or.inr (Or.inr (Or.inr ⟨ir', jr', by dsimp; omega, by dsimp; omega, hrel⟩))⟩
        · right
          refine ⟨iG, jG, ?_, ?_, hrel⟩ <;> (simp only [Forest.size]; omega)
    · rintro (⟨iF, jF, hi, hj, hF⟩ | ⟨iG, jG, hi, hj, hG⟩)
      · rcases hF with heq | ⟨hi0, hle⟩ | ⟨ic, jc, hic, hjc, hcr⟩ | ⟨ir, jr, hir, hjr, hrr⟩
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨ic, jc, by omega, by omega, hcr⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨⟨ir.val, by have := ir.2; omega⟩,
            ⟨jr.val, by have := jr.2; omega⟩, by dsimp; omega, by dsimp; omega,
            (ihr _ _).2 (Or.inl ⟨ir, jr, rfl, rfl, hrr⟩)⟩))
      · simp only [Forest.size] at hi hj
        refine Or.inr (Or.inr (Or.inr ⟨⟨r.size + iG.val, by have := iG.2; omega⟩,
          ⟨r.size + jG.val, by have := jG.2; omega⟩, by dsimp; omega, by dsimp; omega,
          (ihr _ _).2 (Or.inr ⟨iG, jG, rfl, rfl, hG⟩)⟩))

theorem R1'_iff_forestRel : ∀ {x : U}, UnitFree x → ∀ (i j : Fin (toForest x).size),
    R1' (lay' x) i.val j.val ↔ forestRel (toForest x) i j
  | .nil, _, i, _ => Fin.elim0 i
  | .child a b, h, i, j => by
    have hwf := lay'_wf a
    have hsa := toForest_size h.1
    have hsb := toForest_size h.2
    simp only [toForest] at i j ⊢
    rw [forestRel_append]
    have hsz := forestAppend_size (toForest a) (.cons (toForest b) .nil)
    constructor
    · intro hr
      unfold R1' at hr
      simp only [lay'] at hr
      by_cases hi : i.val < (lay' a).length
      · rw [sp'_append_left hi] at hr
        have hbd := hwf.bound i.val hi
        have hj : j.val < (lay' a).length := by omega
        left
        refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, rfl, rfl, ?_⟩
        exact (R1'_iff_forestRel h.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).1 ⟨hr.1, hr.2⟩
      · have hige : (lay' a).length ≤ i.val := Nat.le_of_not_lt hi
        rw [sp'_append_right hige] at hr
        have hjge : (lay' a).length ≤ j.val := by omega
        right
        have hgi : i.val - (lay' a).length < (Forest.cons (toForest b) .nil).size := by
          have := i.2; simp only [Forest.size] at hsz ⊢; omega
        have hgj : j.val - (lay' a).length < (Forest.cons (toForest b) .nil).size := by
          have := j.2; simp only [Forest.size] at hsz ⊢; omega
        refine ⟨⟨i.val - (lay' a).length, hgi⟩, ⟨j.val - (lay' a).length, hgj⟩,
          by dsimp; omega, by dsimp; omega, ?_⟩
        by_cases hk0 : i.val - (lay' a).length = 0
        · rw [hk0, sp'_cons_zero] at hr
          exact Or.inr (Or.inl ⟨hk0, by dsimp; omega⟩)
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          rw [hk, sp'_cons_succ] at hr
          have hjpos : 0 < j.val - (lay' a).length := by omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val - (lay' a).length ≠ 0)
          have hklt : k < (toForest b).size := by simp only [Forest.size] at hgi; omega
          have hmlt : m < (toForest b).size := by simp only [Forest.size] at hgj; omega
          refine Or.inr (Or.inr (Or.inl ⟨⟨k, hklt⟩, ⟨m, hmlt⟩, by dsimp; omega, by dsimp; omega, ?_⟩))
          exact (R1'_iff_forestRel h.2 ⟨k, hklt⟩ ⟨m, hmlt⟩).1 ⟨by dsimp; omega, by dsimp; omega⟩
    · rintro (⟨iF, jF, hi, hj, hF⟩ | ⟨iG, jG, hi, hj, hG⟩)
      · have h1 := (R1'_iff_forestRel h.1 iF jF).2 hF
        unfold R1' at h1 ⊢
        simp only [lay']
        rw [sp'_append_left (by omega : i.val < (lay' a).length), hi]
        omega
      · unfold R1'
        simp only [lay']
        rw [sp'_append_right (by omega : (lay' a).length ≤ i.val)]
        have hsub : i.val - (lay' a).length = iG.val := by omega
        rw [hsub]
        rcases hG with heq | ⟨hi0, hle⟩ | ⟨ic, jc, hic, hjc, hcr⟩ | ⟨ir, _, _, _, _⟩
        · omega
        · rw [hi0, sp'_cons_zero]; omega
        · rw [hic, sp'_cons_succ]
          have h1 := (R1'_iff_forestRel h.2 ic jc).2 hcr
          unfold R1' at h1
          omega
        · exact Fin.elim0 ir
  | .unit _ _, h, _, _ => False.elim h

theorem E'_size_eq_toForest_size {x : U} (hx : UnitFree x) :
    size (E' x) = (toForest x).size := by
  rw [E', N_eq_self_of_unitFree hx, layCode'_size, toForest_size hx]

theorem E'_rel1_iff_forestRel {x : U} (hx : UnitFree x)
    (i j : Fin (toForest x).size) :
    rel (E' x) 1 i.val j.val ↔ forestRel (toForest x) i j := by
  have hi : i.val < (lay' (N x)).length := by
    rw [N_eq_self_of_unitFree hx, ← toForest_size hx]; exact i.2
  have hj : j.val < (lay' (N x)).length := by
    rw [N_eq_self_of_unitFree hx, ← toForest_size hx]; exact j.2
  rw [E', layCode'_one hi hj, N_eq_self_of_unitFree hx]
  exact R1'_iff_forestRel hx i j

theorem E'_rel2_iff_eq {x : U} (hx : UnitFree x) {i j : ℕ}
    (hi : i < size (E' x)) (hj : j < size (E' x)) :
    rel (E' x) 2 i j ↔ i = j := by
  have hlen : (lay' (N x)).length = size (E' x) := by rw [E', layCode'_size]
  rw [E', layCode'_two (hlen.symm ▸ hi) (hlen.symm ▸ hj), N_eq_self_of_unitFree hx]
  unfold R2'
  rw [tg'_eq_zero_of_unitFree hx i]
  simp

/-- Equivalence between `Forest.Realizes` and exact `forestRel` preservation for `ArithmeticR1`. -/
theorem realizes_of_iff : ∀ (F : Forest) (f : Fin F.size → Ordinal.{0}),
    StrictMono f → (∀ i, PureR1.ArithmeticR1 (f i) (f i)) →
    (∀ i j, forestRel F i j ↔ PureR1.ArithmeticR1 (f i) (f j)) →
    Forest.Realizes F f
  | .nil, _, _, _, _ => trivial
  | .cons c r, f, hmono, hdiag, hrel => by
    let z0 : Fin (Forest.cons c r).size := ⟨0, by simp [Forest.size]⟩
    let fc : Fin c.size → Ordinal.{0} := fun i => f (Fin.castAdd r.size i).succ
    let fr : Fin r.size → Ordinal.{0} := fun i => f (Fin.natAdd c.size i).succ
    refine ⟨hdiag z0, ?_, ?_, ?_, ?_, ?_⟩
    · apply realizes_of_iff c fc
      · intro a b hab; exact hmono (by show a.val + 1 < b.val + 1; exact Nat.add_lt_add_right hab 1)
      · intro i; exact hdiag _
      · intro i j
        rw [← hrel (Fin.castAdd r.size i).succ (Fin.castAdd r.size j).succ]
        simp only [forestRel, Fin.val_succ, Fin.val_castAdd]
        constructor
        · intro h; exact Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, h⟩))
        · rintro (heq | ⟨h0, _⟩ | ⟨ic, jc, hic, hjc, hcr⟩ | ⟨ir, _, hir, _, _⟩)
          · have : i = j := Fin.ext (by omega); rw [this]; exact forestRel_refl c j
          · omega
          · have hi : i = ic := Fin.ext (by omega)
            have hj : j = jc := Fin.ext (by omega)
            rwa [hi, hj]
          · have := i.2; omega
    · apply realizes_of_iff r fr
      · intro a b hab
        exact hmono (by show c.size + a.val + 1 < c.size + b.val + 1; omega)
      · intro i; exact hdiag _
      · intro i j
        rw [← hrel (Fin.natAdd c.size i).succ (Fin.natAdd c.size j).succ]
        simp only [forestRel, Fin.val_succ, Fin.val_natAdd]
        constructor
        · intro h; exact Or.inr (Or.inr (Or.inr ⟨i, j, by omega, by omega, h⟩))
        · rintro (heq | ⟨h0, _⟩ | ⟨ic, _, hic, _, _⟩ | ⟨ir, jr, hir, hjr, hrr⟩)
          · have : i = j := Fin.ext (by omega); rw [this]; exact forestRel_refl r j
          · omega
          · have := ic.2; omega
          · have hi : i = ir := Fin.ext (by omega)
            have hj : j = jr := Fin.ext (by omega)
            rwa [hi, hj]
    · intro i
      refine ⟨hmono (by show 0 < i.val + 1; omega), ?_⟩
      exact (hrel z0 (Fin.castAdd r.size i).succ).1 (Or.inr (Or.inl ⟨rfl, by simp [Fin.val_succ]⟩))
    · intro j
      refine ⟨hmono (by show 0 < c.size + j.val + 1; omega), ?_⟩
      intro har
      have h := (hrel z0 (Fin.natAdd c.size j).succ).2 har
      simp only [forestRel, Fin.val_succ, Fin.val_natAdd, z0] at h
      rcases h with h | ⟨_, h⟩ | ⟨_, _, h, _, _⟩ | ⟨_, _, h, _, _⟩ <;> omega
    · intro i j
      refine ⟨hmono (by show i.val + 1 < c.size + j.val + 1; have := i.2; omega), ?_⟩
      intro har
      have h := (hrel (Fin.castAdd r.size i).succ (Fin.natAdd c.size j).succ).2 har
      simp only [forestRel, Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd] at h
      rcases h with h | ⟨h, _⟩ | ⟨_, jc, _, hjc, _⟩ | ⟨ir, _, hir, _, _⟩
      · have := i.2; omega
      · omega
      · have := jc.2; omega
      · have := i.2; omega

theorem rel_of_realizes : ∀ (F : Forest) (f : Fin F.size → Ordinal.{0}),
    Forest.Realizes F f → ∀ i j : Fin F.size, forestRel F i j → PureR1.ArithmeticR1 (f i) (f j)
  | .nil, _, _, i, _, _ => Fin.elim0 i
  | .cons c r, f, hf, i, j, hij => by
    let z0 : Fin (Forest.cons c r).size := ⟨0, by simp [Forest.size]⟩
    rcases hf with ⟨hself, hc, hr, hrootc, hrootr, _⟩
    rcases hij with heq | ⟨hi0, hle⟩ | ⟨ic, jc, hic, hjc, hcr⟩ | ⟨ir, jr, hir, hjr, hrr⟩
    · have hij' : i = j := Fin.ext heq
      subst hij'
      by_cases hi0 : i.val = 0
      · have : i = z0 := Fin.ext hi0; rw [this]; exact hself
      · by_cases hic : i.val ≤ c.size
        · let k : Fin c.size := ⟨i.val - 1, by omega⟩
          have hik : i = (Fin.castAdd r.size k).succ := Fin.ext (by simp [k]; omega)
          rw [hik]; exact rel_of_realizes c _ hc k k (forestRel_refl c k)
        · let k : Fin r.size := ⟨i.val - (c.size + 1), by have := i.2; simp only [Forest.size] at this; omega⟩
          have hik : i = (Fin.natAdd c.size k).succ := Fin.ext (by simp [k]; omega)
          rw [hik]; exact rel_of_realizes r _ hr k k (forestRel_refl r k)
    · have hi : i = z0 := Fin.ext hi0
      rw [hi]
      by_cases hj0 : j.val = 0
      · have hj : j = z0 := Fin.ext hj0; rw [hj]; exact hself
      · let k : Fin c.size := ⟨j.val - 1, by omega⟩
        have hjk : j = (Fin.castAdd r.size k).succ := Fin.ext (by simp [k]; omega)
        rw [hjk]; exact (hrootc k).2
    · have hi : i = (Fin.castAdd r.size ic).succ := Fin.ext (by simp; omega)
      have hj : j = (Fin.castAdd r.size jc).succ := Fin.ext (by simp; omega)
      rw [hi, hj]; exact rel_of_realizes c _ hc ic jc hcr
    · have hi : i = (Fin.natAdd c.size ir).succ := Fin.ext (by simp; omega)
      have hj : j = (Fin.natAdd c.size jr).succ := Fin.ext (by simp; omega)
      rw [hi, hj]; exact rel_of_realizes r _ hr ir jr hrr

/-! ### 3. Exact `canonicalValue 2 (E' x)` and `valueIndex` on all nonempty `UnitFree` terms -/

/-- Agreement between `RnWilken313.rows 1` and `R1Calculator.PureR1.ArithmeticR1` below `ε₀`. -/
private theorem rows1_iff_arithmeticR1_of_lt_eps0 {x y : Ordinal.{0}} (hy : y < ε₀) :
    RnWilken313.rows 1 x y ↔ PureR1.ArithmeticR1 x y := by
  have hyP : y ≤ RnSerialCalibration.P := hy.le.trans RnIndexCalibration.eps_lt_P.le
  have h1 := RnSerialCalibration.agree_P (a := x) (b := y) RnWilken313.presents_rows hyP
  obtain ⟨b, hb⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hy
  have hlt : y < (PureR1.successorNote b).repr := by
    rw [PureR1.successorNote_repr, hb]; exact lt_add_of_pos_right _ zero_lt_one
  exact h1.trans (PureR1.arithmeticR1_iff_R1_below (PureR1.successorNote b) x y hlt).symm

/-- Every `UnitFree` term with rank `< ω` has `lay' x` consisting purely of `(0, 0)` leaves
and `U.t x = (size (E' x) : Ordinal.{0})`. -/
private theorem unitFree_finite_structure :
    ∀ {x : U}, UnitFree x → U.t x < ω →
      (∀ i, sp' (lay' x) i = 0) ∧ U.t x = ((lay' x).length : Ordinal.{0})
  | .nil, _, _ => ⟨fun _ => rfl, by simp [U.t, lay']⟩
  | .child i c, h, hlt => by
    have ht : U.t (.child i c) = U.t i + ω ^ U.t c := rfl
    have hc0 : U.t c = 0 := by
      by_contra hne
      have hpos : (0 : Ordinal.{0}) < U.t c := pos_iff_ne_zero.2 hne
      have h1 : (1 : Ordinal.{0}) ≤ U.t c := Order.one_le_iff_pos.2 hpos
      have hω : ω ≤ ω ^ U.t c := by
        simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right omega0_pos h1
      have hge : ω ≤ U.t (.child i c) := hω.trans le_add_self
      exact hlt.not_ge hge
    have hcnil : c = .nil := by
      cases c with
      | nil => rfl
      | child a b =>
        exfalso
        have hpos : (0 : Ordinal.{0}) < U.t (.child a b) :=
          (Ordinal.opow_pos (U.t b) omega0_pos).trans_le le_add_self
        exact hpos.ne' hc0
      | unit _ _ => exact False.elim h.2
    subst hcnil
    have hi_lt : U.t i < ω := lt_of_le_of_lt le_self_add hlt
    obtain ⟨hspi, hti⟩ := unitFree_finite_structure h.1 hi_lt
    refine ⟨fun k => ?_, ?_⟩
    · simp only [lay', List.length_nil]
      by_cases hk : k < (lay' i).length
      · rw [sp'_append_left hk]; exact hspi k
      · rw [sp'_append_right (Nat.le_of_not_lt hk)]
        cases k - (lay' i).length <;> rfl
    · simp only [U.t, Ordinal.opow_zero, lay', List.length_append, List.length_cons,
        List.length_nil, hti, Nat.cast_add, Nat.cast_one, zero_add]

/-- **Finite-rank calibration**: if `x` is a nonempty `UnitFree` term with `U.t x = (n + 1 : ℕ)`,
then `canonicalValue 2 (E' x) = n`. -/
theorem E'_value_of_unitFree_finite {x : U} (hx : UnitFree x) {n : ℕ}
    (ht : U.t x = ((n + 1 : ℕ) : Ordinal.{0})) :
    canonicalValue 2 (E' x) = (n : Ordinal.{0}) := by
  have hne : x ≠ .nil := by
    rintro rfl
    simp [U.t] at ht
    exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero n) ht.symm
  have hlt : U.t x < ω := ht ▸ Ordinal.natCast_lt_omega0 (n + 1)
  obtain ⟨hsp, hlen⟩ := unitFree_finite_structure hx hlt
  have hsz_ord : ((lay' x).length : Ordinal.{0}) = ((n + 1 : ℕ) : Ordinal.{0}) := hlen.symm.trans ht
  have hsz_nat : (lay' x).length = n + 1 := Nat.cast_injective hsz_ord
  have hsz : size (E' x) = n + 1 := by
    rw [E', N_eq_self_of_unitFree hx, layCode'_size, hsz_nat]
  have hR := RnWilken313.presents_rows
  have hpat : pattern 2 (E' x) := E'_pattern hne
  apply le_antisymm
  · let g : Fin (size (E' x)) → Ordinal.{0} := fun i => (i.val : Ordinal.{0})
    have hcov : covers RnWilken313.rows 2 (E' x) g := by
      refine ⟨fun a b hab => Nat.cast_lt.2 hab, ?_⟩
      intro r hr i j hrel
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
        exact (hR.1 _ _).2 (Nat.cast_le.2 hle)
      · have hlenE : (lay' (N x)).length = size (E' x) := by rw [E', layCode'_size]
        have hi : i.val < (lay' (N x)).length := hlenE.symm ▸ i.2
        have hj : j.val < (lay' (N x)).length := hlenE.symm ▸ j.2
        change rel (layCode' (lay' (N x))) 1 i.val j.val at hrel
        rw [layCode'_one hi hj, N_eq_self_of_unitFree hx] at hrel
        unfold R1' at hrel
        rw [hsp i.val] at hrel
        have heq : i = j := Fin.ext (by omega)
        rw [heq]
        exact (laws hR).refl _
      · rw [E'_rel2_iff_eq hx i.2 j.2] at hrel
        rw [Fin.ext hrel]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
    have hgreat : IsGreatest (Set.range g) (n : Ordinal.{0}) := by
      refine ⟨⟨⟨n, by omega⟩, rfl⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : i.val ≤ n := by have := i.2; omega
      exact Nat.cast_le.2 hi
    exact (valueIs_canonical hR hpat).2 ⟨g, hcov, hgreat⟩
  · obtain ⟨f, hcov, hgreat⟩ := (valueIs_canonical hR hpat).1
    have hmono : ∀ k (hk : k < size (E' x)), (k : Ordinal.{0}) ≤ f ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact bot_le
      | succ k ih =>
        intro hk
        have hlt' : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hcov.1 (by show k < k + 1; omega)
        rw [Nat.cast_succ, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt ((ih (by omega)).trans_lt hlt')
    exact (hmono n (by omega)).trans (hgreat.2 ⟨⟨n, by omega⟩, rfl⟩)

/-- **Upper bound on all nonempty `UnitFree` terms** via `R1Calculator.OrderedForest.Forest.greedy_realizes`. -/
theorem E'_value_le_lhVal_of_unitFree {x : U} (hx : UnitFree x) (hne : x ≠ .nil) :
    canonicalValue 2 (E' x) ≤ lhVal (U.t x) := by
  have hR := RnWilken313.presents_rows
  have hpat : pattern 2 (E' x) := E'_pattern hne
  let F := toForest x
  have hsz : size (E' x) = F.size := E'_size_eq_toForest_size hx
  have hpos : 0 < F.size := toForest_size_pos hx hne
  let g : Fin (size (E' x)) → Ordinal.{0} :=
    fun i => (F.label 0 (Fin.cast hsz i)).repr
  have hreal : Forest.Realizes F (fun i => (F.label 0 i).repr) :=
    Forest.greedy_realizes F ONote.NF.zero
  have hg_mono : StrictMono g := fun a b hab =>
    Forest.greedy_strictMono F ONote.NF.zero (show Fin.cast hsz a < Fin.cast hsz b from hab)
  have hfin_lt_eps : (principalSum F.weight).repr < ε₀ :=
    RnLowChains.note_repr_lt_epsilon (principalSum F.weight)
  have hg_le : ∀ i, g i ≤ (principalSum F.weight).repr := by
    intro i
    simpa [Forest.finish_repr_eq F ONote.NF.zero] using
      (Forest.label_bounds F ONote.NF.zero (Fin.cast hsz i)).2
  have hcov : covers RnWilken313.rows 2 (E' x) g := by
    refine ⟨hg_mono, ?_⟩
    intro r hr i j hrel
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
      exact (hR.1 _ _).2 (hg_mono.monotone hle)
    · have hfr : forestRel F (Fin.cast hsz i) (Fin.cast hsz j) :=
        (E'_rel1_iff_forestRel hx (Fin.cast hsz i) (Fin.cast hsz j)).1 hrel
      have har : PureR1.ArithmeticR1 (g i) (g j) :=
        rel_of_realizes F _ hreal (Fin.cast hsz i) (Fin.cast hsz j) hfr
      exact (rows1_iff_arithmeticR1_of_lt_eps0 ((hg_le j).trans_lt hfin_lt_eps)).2 har
    · rw [E'_rel2_iff_eq hx i.2 j.2] at hrel
      rw [Fin.ext hrel]
      exact RnExtentGap.second_refl_of_presents hR (by decide) _
  -- Maximum of g equals (principalSum F.weight).repr = lhVal (U.t x)
  let lastIdx : Fin (size (E' x)) := ⟨size (E' x) - 1, by omega⟩
  have hmax : Finset.univ.sup (fun i : Fin F.size => (F.label 0 i).repr) =
      (principalSum F.weight).repr := by
    simpa using Forest.greedy_maximum_eq F ONote.NF.zero hpos
  have hsup_eq_last : g lastIdx = (principalSum F.weight).repr := by
    refine le_antisymm (hg_le lastIdx) ?_
    rw [← hmax]
    refine Finset.sup_le fun i _ => ?_
    have hle : i ≤ Fin.cast hsz lastIdx := by
      show i.val ≤ size (E' x) - 1; have := i.2; omega
    exact (Forest.greedy_strictMono F ONote.NF.zero).monotone hle
  have hgreat : IsGreatest (Set.range g) (principalSum F.weight).repr := by
    refine ⟨⟨lastIdx, hsup_eq_last⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hg_le i
  have hle := (valueIs_canonical hR hpat).2 ⟨g, hcov, hgreat⟩
  have hlh : (principalSum F.weight).repr = lhVal (U.t x) := by
    rw [← toForest_weight_repr hx]
    exact (lhVal_eq_principalSum ⟨F.weight, Forest.weight_nf F⟩).symm
  rwa [hlh] at hle

/-- Every nonempty `UnitFree` term has `canonicalValue 2 (E' x) < ε₀`. -/
theorem E'_value_lt_eps0_of_unitFree {x : U} (hx : UnitFree x) (hne : x ≠ .nil) :
    canonicalValue 2 (E' x) < ε₀ :=
  (E'_value_le_lhVal_of_unitFree hx hne).trans_lt (lhVal_lt_eps0 (t_lt_eps0_of_unitFree hx))

/-- **Exact infinite-rank calibration**: for every `UnitFree` term `x` with `ω ≤ U.t x`,
`canonicalValue 2 (E' x) = lhVal (U.t x)`. -/
theorem E'_value_of_unitFree_infinite {x : U} (hx : UnitFree x) (hinf : ω ≤ U.t x) :
    canonicalValue 2 (E' x) = lhVal (U.t x) := by
  have hne : x ≠ .nil := by
    rintro rfl
    exact (Ordinal.omega0_pos.trans_le hinf).ne' (by simp [U.t])
  refine le_antisymm (E'_value_le_lhVal_of_unitFree hx hne) ?_
  have hR := RnWilken313.presents_rows
  have hpat : pattern 2 (E' x) := E'_pattern hne
  let F := toForest x
  have hsz : size (E' x) = F.size := E'_size_eq_toForest_size hx
  have hpos : 0 < F.size := toForest_size_pos hx hne
  -- Step 1: construct the pointwise least positive cover μ of E' x
  obtain ⟨f0, hf0_cov, hf0_great⟩ := (valueIs_canonical hR hpat).1
  let μ : Fin (size (E' x)) → Ordinal.{0} :=
    fun i => sInf {y : Ordinal.{0} | ∃ f, covers RnWilken313.rows 2 (E' x) f ∧ f i = y}
  have hμ_att : ∀ i, ∃ f, covers RnWilken313.rows 2 (E' x) f ∧ f i = μ i := fun i =>
    csInf_mem (s := {y : Ordinal.{0} | ∃ f, covers RnWilken313.rows 2 (E' x) f ∧ f i = y})
      ⟨f0 i, f0, hf0_cov, rfl⟩
  have hμ_le : ∀ {f}, covers RnWilken313.rows 2 (E' x) f → ∀ i, μ i ≤ f i := fun {f} hf i =>
    csInf_le' ⟨f, hf, rfl⟩
  have hμ_mono : StrictMono μ := by
    intro i j hij
    obtain ⟨f, hf, hfj⟩ := hμ_att j
    exact (hμ_le hf i).trans_lt ((hf.1 hij).trans_eq hfj)
  have hμ_cov : covers RnWilken313.rows 2 (E' x) μ := by
    refine ⟨hμ_mono, ?_⟩
    intro r hr i j hrel
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
      exact (hR.1 _ _).2 (hμ_mono.monotone hle)
    · obtain ⟨f, hf, hfi⟩ := hμ_att i
      have hij : i ≤ j := by
        have hfr := (E'_rel1_iff_forestRel hx (Fin.cast hsz i) (Fin.cast hsz j)).1 hrel
        exact forestRel_le F _ _ hfr
      have hreach : RnWilken313.rows 1 (μ i) (f j) := by
        rw [← hfi]; exact hf.2 1 (by decide) i j hrel
      exact Proofs.N61.rowOne_between hR (by decide) (hμ_mono.monotone hij) (hμ_le hf j) hreach
    · rw [E'_rel2_iff_eq hx i.2 j.2] at hrel
      rw [Fin.ext hrel]
      exact RnExtentGap.second_refl_of_presents hR (by decide) _
  have hμ_least : IsLeast {f | covers RnWilken313.rows 2 (E' x) f} μ :=
    ⟨hμ_cov, fun _ hf => hμ_le hf⟩
  -- Step 2: μ lies strictly below ε₀ and is row-1 exact, hence realizes F in ArithmeticR1
  have hμ_le_val : ∀ i, μ i ≤ canonicalValue 2 (E' x) := fun i =>
    (hμ_le hf0_cov i).trans (hf0_great.2 ⟨i, rfl⟩)
  have hval_lt_eps : canonicalValue 2 (E' x) < ε₀ := E'_value_lt_eps0_of_unitFree hx hne
  have hμ_lt_eps : ∀ i, μ i < ε₀ := fun i => (hμ_le_val i).trans_lt hval_lt_eps
  have hrow1_exact := RnRow1Exactness.row1_exact_of_isLeast hR (by decide : 1 ≤ 2)
    (fun k _ hk2 => hk2) hpat hμ_least
  let μF : Fin F.size → Ordinal.{0} := fun i => μ (Fin.cast hsz.symm i)
  have hμF_mono : StrictMono μF := fun a b hab =>
    hμ_mono (show Fin.cast hsz.symm a < Fin.cast hsz.symm b from hab)
  have hμF_le_val : ∀ i, μF i ≤ canonicalValue 2 (E' x) := fun i => hμ_le_val _
  have hμF_diag : ∀ i, PureR1.ArithmeticR1 (μF i) (μF i) := by
    intro i
    obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon (hμ_lt_eps (Fin.cast hsz.symm i))
    change PureR1.ArithmeticR1 (μ (Fin.cast hsz.symm i)) (μ (Fin.cast hsz.symm i))
    rw [← ha]
    exact PureR1.arithmeticR1_note_refl a
  have hμF_real : Forest.Realizes F μF := by
    apply realizes_of_iff F μF hμF_mono hμF_diag
    intro i j
    have h1 := E'_rel1_iff_forestRel hx i j
    have h2 := hrow1_exact (Fin.cast hsz.symm i) (Fin.cast hsz.symm j)
    have h3 := rows1_iff_arithmeticR1_of_lt_eps0 (x := μF i) (hμ_lt_eps (Fin.cast hsz.symm j))
    exact h1.symm.trans (h2.trans h3)
  -- Step 3: apply Forest.minimum_bound (splitting off a single leading leaf if μF 0 = 0)
  have hbound : (principalSum F.weight).repr ≤ canonicalValue 2 (E' x) := by
    by_cases h0 : (0 : Ordinal.{0}) < μF ⟨0, hpos⟩
    · have hcut : ∀ i, (0 : Ordinal.{0}) < μF i := fun i =>
        h0.trans_le (hμF_mono.monotone (Nat.zero_le i.val))
      simpa using Forest.minimum_bound F μF 0 (canonicalValue 2 (E' x))
        hμF_real (bot_le) hcut hμF_le_val
    · have hμ0 : μF ⟨0, hpos⟩ = 0 := le_antisymm (not_lt.1 h0) bot_le
      cases hF : F with
      | nil => rw [hF] at hpos; simp at hpos
      | cons c r =>
        have hFsz : (Forest.cons c r).size = F.size := congrArg Forest.size hF.symm
        have hreal' : Forest.Realizes (.cons c r) (fun i => μF (Fin.cast hFsz i)) := by
          have hcast : ∀ {A B : Forest} (h : A = B) {f : Fin A.size → Ordinal.{0}},
              Forest.Realizes A f →
              Forest.Realizes B (fun i => f (Fin.cast (congrArg Forest.size h.symm) i)) := by
            intro A B h f hf; subst h; exact hf
          exact hcast hF hμF_real
        rcases hreal' with ⟨_, _, hr_real, hrootc, _, _⟩
        -- c must be .nil, otherwise μF 0 has a strict row-1 child, forcing ω ≤ μF 0 = 0
        have hc_nil : c = .nil := by
          cases c with
          | nil => rfl
          | cons c1 c2 =>
            exfalso
            have h0c := hrootc ⟨0, by simp [Forest.size]⟩
            have hμ0' : μF (Fin.cast hFsz (0 : Fin ((c1.cons c2).size + r.size + 1))) = 0 := by
              convert hμ0 using 2
              ext; rfl
            have hlt0 : (0 : Ordinal.{0}) < μF (Fin.cast hFsz (Fin.castAdd r.size ⟨0, by simp⟩).succ) :=
              hμ0' ▸ h0c.1
            have har0 : PureR1.ArithmeticR1 0 (μF (Fin.cast hFsz (Fin.castAdd r.size ⟨0, by simp⟩).succ)) :=
              hμ0' ▸ h0c.2
            have hr0 : RnWilken313.rows 1 0 (μF (Fin.cast hFsz (Fin.castAdd r.size ⟨0, by simp⟩).succ)) :=
              (rows1_iff_arithmeticR1_of_lt_eps0 (hμ_lt_eps _)).2 har0
            have hω0 := omega_le_of_strict_rowOne hR hlt0 hr0
            exact Ordinal.omega0_pos.not_ge hω0
        subst hc_nil
        -- Every point of r lies strictly above μF 0 = 0!
        let fr : Fin r.size → Ordinal.{0} :=
          fun j => μF (Fin.cast hFsz (Fin.natAdd Forest.nil.size j).succ)
        have hcut_r : ∀ j, (0 : Ordinal.{0}) < fr j := by
          intro j
          have hlt := hμF_mono (show (⟨0, hpos⟩ : Fin F.size) <
            Fin.cast hFsz (Fin.natAdd Forest.nil.size j).succ by
              show 0 < Forest.nil.size + j.val + 1; omega)
          rwa [hμ0] at hlt
        have hbound_r : (principalSum r.weight).repr ≤ canonicalValue 2 (E' x) := by
          simpa using Forest.minimum_bound r fr 0 (canonicalValue 2 (E' x))
            hr_real bot_le hcut_r (fun j => hμF_le_val _)
        -- F.weight.repr = 1 + r.weight.repr = r.weight.repr since ω ≤ U.t x = F.weight.repr
        have hF_wt : F.weight.repr = 1 + r.weight.repr := by
          rw [hF, Forest.weight_cons_repr]
          simp [Forest.weight_nil]
        have hr_inf : ω ≤ r.weight.repr := by
          by_contra hlt_r
          push Not at hlt_r
          obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hlt_r
          have hlt_F : F.weight.repr < ω := by
            rw [hF_wt, hk]
            calc (1 : Ordinal.{0}) + (k : Ordinal.{0})
                = ((1 + k : ℕ) : Ordinal.{0}) := by simp
              _ < ω := Ordinal.natCast_lt_omega0 _
          exact hlt_F.not_ge (toForest_weight_repr hx ▸ hinf)
        have hwt_eq : F.weight.repr = r.weight.repr := by
          rw [hF_wt]
          calc (1 : Ordinal.{0}) + r.weight.repr
              = 1 + (ω + (r.weight.repr - ω)) := by rw [Ordinal.add_sub_cancel_of_le hr_inf]
            _ = (1 + ω) + (r.weight.repr - ω) := (add_assoc _ _ _).symm
            _ = ω + (r.weight.repr - ω) := by rw [Ordinal.one_add_omega0]
            _ = r.weight.repr := Ordinal.add_sub_cancel_of_le hr_inf
        haveI : ONote.NF F.weight := Forest.weight_nf F
        haveI : ONote.NF r.weight := Forest.weight_nf r
        have hnote_eq : F.weight = r.weight := ONote.repr_inj.1 hwt_eq
        rw [← hF, hnote_eq]
        exact hbound_r
  have hlh : (principalSum F.weight).repr = lhVal (U.t x) := by
    rw [← toForest_weight_repr hx]
    exact (lhVal_eq_principalSum ⟨F.weight, Forest.weight_nf F⟩).symm
  rwa [hlh] at hbound

/-- The canonical-range element `⟨canonicalValue 2 (E' x), _⟩` for any nonempty `UnitFree` term. -/
noncomputable def E'Canon {x : U} (hne : x ≠ .nil) : canonicalRange 2 :=
  ⟨canonicalValue 2 (E' x), ⟨E' x, E'_pattern hne, rfl⟩⟩

/-- **Exact `valueIndex` on finite `UnitFree` terms**: if `U.t x = (n + 1 : ℕ)`, then
`valueIndex (E'Canon hne) = n`. -/
theorem E'_valueIndex_of_unitFree_finite {x : U} (hx : UnitFree x) (hne : x ≠ .nil) {n : ℕ}
    (ht : U.t x = ((n + 1 : ℕ) : Ordinal.{0})) :
    valueIndex (E'Canon hne) = (n : Ordinal.{0}) := by
  have hval : (E'Canon hne).1 = lhVal (n : Ordinal.{0}) := by
    change canonicalValue 2 (E' x) = lhVal (n : Ordinal.{0})
    rw [E'_value_of_unitFree_finite hx ht, lhVal_nat n]
  have hlt : (n : Ordinal.{0}) < canonicalAnswer 2 :=
    lt_canonicalAnswer_of_le_eps0 ((Ordinal.natCast_lt_omega0 n).trans omega_lt_eps0).le
  have hsub : E'Canon hne = ⟨lhVal (n : Ordinal.{0}), lhVal_mem hlt⟩ := Subtype.ext hval
  rw [hsub, valueIndex_lhVal hlt]

/-- **Exact `valueIndex` on infinite `UnitFree` terms**: for every `UnitFree` term `x`
with `ω ≤ U.t x`, `valueIndex (E'Canon hne) = U.t x`. -/
theorem E'_valueIndex_of_unitFree_infinite {x : U} (hx : UnitFree x) (hne : x ≠ .nil)
    (hinf : ω ≤ U.t x) :
    valueIndex (E'Canon hne) = U.t x := by
  have hlt : U.t x < canonicalAnswer 2 :=
    lt_canonicalAnswer_of_le_eps0 (t_lt_eps0_of_unitFree hx).le
  have hval : (E'Canon hne).1 = lhVal (U.t x) := E'_value_of_unitFree_infinite hx hinf
  have hsub : E'Canon hne = ⟨lhVal (U.t x), lhVal_mem hlt⟩ := Subtype.ext hval
  rw [hsub, valueIndex_lhVal hlt]

/-- **Literal equality with A-R1053's abstract `encoder`**: on every infinite `UnitFree` term
(`ω ≤ U.t x < ε₀`), the constructive nested-init encoder `E'` produces the exact same
canonical value as `RnEncoderUnitForest.encoder 2 x`. -/
theorem E'Canon_eq_encoder_of_unitFree_infinite {x : U} (hx : UnitFree x) (hne : x ≠ .nil)
    (hinf : ω ≤ U.t x) :
    E'Canon hne =
      RnEncoderUnitForest.encoder 2 x (lt_canonicalAnswer_of_le_eps0 (t_lt_eps0_of_unitFree hx).le) := by
  rw [eq_iff_valueIndex_eq, E'_valueIndex_of_unitFree_infinite hx hne hinf, valueIndex_encoder]

/-! ### 4. Complete rank-faithfulness on `UnitFree⁺` and `FragNExt ∪ UnitFree⁺` -/

private theorem E'_value_lt_omega_of_unitFree_finite {x : U} (hx : UnitFree x) (hne : x ≠ .nil)
    (hlt : U.t x < ω) : canonicalValue 2 (E' x) < ω := by
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hlt
  cases k with
  | zero =>
    exfalso
    cases x with
    | nil => exact hne rfl
    | child i c =>
      have hpos : (0 : Ordinal.{0}) < U.t (.child i c) :=
        (Ordinal.opow_pos (U.t c) omega0_pos).trans_le le_add_self
      rw [hk, Nat.cast_zero] at hpos
      exact lt_irrefl _ hpos
    | unit _ _ => exact False.elim hx
  | succ n =>
    rw [E'_value_of_unitFree_finite hx hk]
    exact Ordinal.natCast_lt_omega0 n

private theorem omega_le_E'_value_of_unitFree_infinite {x : U} (hx : UnitFree x)
    (hinf : ω ≤ U.t x) : ω ≤ canonicalValue 2 (E' x) := by
  rw [E'_value_of_unitFree_infinite hx hinf]
  have hlt : U.t x < canonicalAnswer 2 :=
    lt_canonicalAnswer_of_le_eps0 (t_lt_eps0_of_unitFree hx).le
  calc ω ≤ ω + 1 := le_self_add
    _ = lhVal ω := lhVal_omega.symm
    _ ≤ lhVal (U.t x) := by
      rcases hinf.eq_or_lt with heq | hlt'
      · rw [heq]
      · exact (lhVal_strictMono hlt' hlt).le

/-- **Complete rank-faithfulness of `E'` on all nonempty `UnitFree` terms (`≤`)**. -/
theorem faithful_unitFree_le {x y : U} (hx : UnitFree x) (hxne : x ≠ .nil)
    (hy : UnitFree y) (hyne : y ≠ .nil) :
    U.t x ≤ U.t y ↔ canonicalValue 2 (E' x) ≤ canonicalValue 2 (E' y) := by
  rcases lt_or_ge (U.t x) ω with hxf | hxi <;> rcases lt_or_ge (U.t y) ω with hyf | hyi
  · obtain ⟨kx, hkx⟩ := Ordinal.lt_omega0.1 hxf
    obtain ⟨ky, hky⟩ := Ordinal.lt_omega0.1 hyf
    have hkx_ne : kx ≠ 0 := by
      rintro rfl
      cases x with
      | nil => exact hxne rfl
      | child i c =>
        have hpos : (0 : Ordinal.{0}) < U.t (.child i c) :=
          (Ordinal.opow_pos (U.t c) omega0_pos).trans_le le_add_self
        rw [hkx, Nat.cast_zero] at hpos; exact lt_irrefl _ hpos
      | unit _ _ => exact False.elim hx
    have hky_ne : ky ≠ 0 := by
      rintro rfl
      cases y with
      | nil => exact hyne rfl
      | child i c =>
        have hpos : (0 : Ordinal.{0}) < U.t (.child i c) :=
          (Ordinal.opow_pos (U.t c) omega0_pos).trans_le le_add_self
        rw [hky, Nat.cast_zero] at hpos; exact lt_irrefl _ hpos
      | unit _ _ => exact False.elim hy
    obtain ⟨nx, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkx_ne
    obtain ⟨ny, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hky_ne
    rw [hkx, hky, E'_value_of_unitFree_finite hx hkx, E'_value_of_unitFree_finite hy hky]
    simp only [Nat.cast_le]
    omega
  · have hvx := E'_value_lt_omega_of_unitFree_finite hx hxne hxf
    have hvy := omega_le_E'_value_of_unitFree_infinite hy hyi
    exact ⟨fun _ => (hvx.trans_le hvy).le, fun _ => (hxf.trans_le hyi).le⟩
  · have hvx := omega_le_E'_value_of_unitFree_infinite hx hxi
    have hvy := E'_value_lt_omega_of_unitFree_finite hy hyne hyf
    exact ⟨fun h => absurd (hxi.trans h) hyf.not_ge,
      fun h => absurd (hvx.trans h) hvy.not_ge⟩
  · rw [E'_value_of_unitFree_infinite hx hxi, E'_value_of_unitFree_infinite hy hyi]
    have hxl : U.t x < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 (t_lt_eps0_of_unitFree hx).le
    have hyl : U.t y < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 (t_lt_eps0_of_unitFree hy).le
    constructor
    · intro hle
      rcases hle.eq_or_lt with heq | hlt
      · rw [heq]
      · exact (lhVal_strictMono hlt hyl).le
    · intro hle
      by_contra hgt
      exact (lhVal_strictMono (not_le.1 hgt) hxl).not_ge hle

/-- **Complete rank-faithfulness of `E'` on all nonempty `UnitFree` terms (`<`)**. -/
theorem faithful_unitFree {x y : U} (hx : UnitFree x) (hxne : x ≠ .nil)
    (hy : UnitFree y) (hyne : y ≠ .nil) :
    U.t x < U.t y ↔ canonicalValue 2 (E' x) < canonicalValue 2 (E' y) := by
  rw [← not_le, ← not_le, faithful_unitFree_le hy hyne hx hxne]

/-- **Complete rank-faithfulness of `E'` on all nonempty `UnitFree` terms (`=`)**. -/
theorem faithful_unitFree_eq {x y : U} (hx : UnitFree x) (hxne : x ≠ .nil)
    (hy : UnitFree y) (hyne : y ≠ .nil) :
    U.t x = U.t y ↔ canonicalValue 2 (E' x) = canonicalValue 2 (E' y) := by
  rw [le_antisymm_iff, le_antisymm_iff, faithful_unitFree_le hx hxne hy hyne,
    faithful_unitFree_le hy hyne hx hxne]

/-- The combined fragment `FragNExt ∪ {x | UnitFree x ∧ x ≠ .nil}`. -/
def FragNUnitFree (x : U) : Prop :=
  FragNExt x ∨ (UnitFree x ∧ x ≠ .nil)

private theorem unitFree_leaves : ∀ n : ℕ, UnitFree (leaves n)
  | 0 => trivial
  | n + 1 => ⟨unitFree_leaves n, trivial⟩

private theorem belowEpsFan_unitFree {x : U} (hx : BelowEpsFan x) : UnitFree x ∧ x ≠ .nil := by
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨trivial, unitFree_leaves 1⟩, by simp [fan]⟩
  · exact ⟨⟨trivial, unitFree_leaves 2⟩, by simp [fan]⟩
  · exact ⟨⟨⟨trivial, unitFree_leaves 2⟩, trivial⟩, by simp [fanSucc]⟩
  · exact ⟨⟨⟨trivial, unitFree_leaves 2⟩, unitFree_leaves 1⟩, by simp [fanTwo]⟩
  · exact ⟨⟨trivial, unitFree_leaves 3⟩, by simp [fan]⟩

private theorem J_mono_level {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : Ordinal.{0}) :
    J (k₁ : Ordinal.{0}) x ≤ J (k₂ : Ordinal.{0}) x := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (J_le_succ _ x)

private theorem omega0_opow_J_succ (k : ℕ) :
    (ω : Ordinal.{0}) ^ (J ((k + 1 : ℕ) : Ordinal.{0}) 0) = J ((k + 1 : ℕ) : Ordinal.{0}) 0 := by
  have h_le : J ((k + 1 : ℕ) : Ordinal.{0}) 0 ≤ (ω : Ordinal.{0}) ^ (J ((k + 1 : ℕ) : Ordinal.{0}) 0) :=
    Ordinal.right_le_opow _ one_lt_omega0
  apply le_antisymm _ h_le
  rw [Nat.cast_succ, J_add_one]
  have hstep : ∀ y : Ordinal.{0}, (ω : Ordinal.{0}) ^ y ≤ J (k : Ordinal.{0}) y := fun y =>
    (by rw [J_zero]; exact le_add_self :
      (ω : Ordinal.{0}) ^ y ≤ J (0 : Ordinal.{0}) y).trans (J_mono_level (Nat.zero_le k) y)
  have hlim : Order.IsSuccLimit (⨆ n : ℕ, (J (k : Ordinal.{0}))^[n] 0) := by
    refine ⟨?_, ?_⟩
    · intro hmin
      have hpos : (0 : Ordinal.{0}) < (J (k : Ordinal.{0}))^[1] 0 :=
        (Ordinal.opow_pos (0 : Ordinal.{0}) omega0_pos).trans_le (hstep 0)
      exact (hpos.trans_le (Ordinal.le_iSup (fun n => (J (k : Ordinal.{0}))^[n] 0) 1)).not_ge
        (hmin bot_le)
    · intro x hcov
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hcov.lt
      have hsucc : Order.succ x ≤ (J (k : Ordinal.{0}))^[n] 0 := Order.succ_le_of_lt hn
      have hlt_next : (J (k : Ordinal.{0}))^[n] 0 < (J (k : Ordinal.{0}))^[n + 1] 0 := by
        rw [Function.iterate_succ_apply']
        have hy : (J (k : Ordinal.{0}))^[n] 0 < J (0 : Ordinal.{0}) ((J (k : Ordinal.{0}))^[n] 0) := by
          rw [J_zero]
          exact lt_add_of_pos_right _ (Ordinal.opow_pos _ omega0_pos)
        exact hy.trans_le (J_mono_level (Nat.zero_le k) _)
      have hlt_sup : Order.succ x < ⨆ m : ℕ, (J (k : Ordinal.{0}))^[m] 0 :=
        (hsucc.trans_lt hlt_next).trans_le (Ordinal.le_iSup (fun m => (J (k : Ordinal.{0}))^[m] 0) (n + 1))
      exact (hcov.succ_eq ▸ hlt_sup).false
  refine (Ordinal.isNormal_opow one_lt_omega0).mem_lowerBounds_upperBounds_of_isSuccLimit hlim ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
  calc (ω : Ordinal.{0}) ^ x
      ≤ (ω : Ordinal.{0}) ^ ((J (k : Ordinal.{0}))^[n] 0) :=
        Ordinal.opow_le_opow_right omega0_pos hn.le
    _ ≤ J (k : Ordinal.{0}) ((J (k : Ordinal.{0}))^[n] 0) := hstep _
    _ = (J (k : Ordinal.{0}))^[n + 1] 0 := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ ⨆ m : ℕ, (J (k : Ordinal.{0}))^[m] 0 := Ordinal.le_iSup (fun m => (J (k : Ordinal.{0}))^[m] 0) (n + 1)

private theorem source_t_eq_J (k : ℕ) :
    U.t (RnLimitRowCode.source k) = J ((k + 1 : ℕ) : Ordinal.{0}) 0 := by
  rw [RnLimitRowCode.source_value k, omega0_opow_J_succ k, omega0_opow_J_succ k]

private theorem fragNExt_dichotomy {x : U} (hx : FragNExt x) :
    (UnitFree x ∧ x ≠ .nil) ∨ (ε₀ ≤ U.t x ∧ ε₀ ≤ canonicalValue 2 (E' x)) := by
  have hpEp : FragNExt pEp := Or.inl (Or.inl (Or.inl ⟨[0], 0, by simp, rfl⟩))
  have ht_pEp : U.t pEp = ε₀ := by
    rw [← RnLimitRowCode.source_zero, source_t_eq_J 0]
    simpa using J_one_nat 0
  have hv_pEp : ε₀ ≤ canonicalValue 2 (E' pEp) := by
    have hrep0 : repeated 0 0 = pEp := rfl
    have := RnNodeFaithfulBNest.eps_le_E'_repeated 0
    rw [hrep0] at this
    simpa using this
  rcases lt_or_ge (U.t x) ε₀ with hlt | hge
  · left
    rcases hx with hfragN | hfan | ⟨a, k, rfl | rfl⟩ | ⟨j, k, hk, rfl | rfl⟩
    · exfalso
      have hle_pEp : U.t pEp ≤ U.t x := by
        rw [ht_pEp]
        rcases hfragN with h | ⟨j, _, rfl⟩ | ⟨k, _, rfl⟩
        · obtain ⟨c, hc, hta, _⟩ := RnNodeFaithfulOrder.frag_key h
          rw [hta]
          cases c with
          | ser k n =>
            simp only [RnNodeFaithfulOrder.Key.ok] at hc
            change ε₀ ≤ RnCompositionalSource.keyValue k n
            rw [RnCompositionalSource.keyValue]
            have hk : (1 : Ordinal.{0}) ≤ (k : Ordinal.{0}) := by exact_mod_cast hc
            exact (by simpa using mul_le_mul_right hk ε₀ : ε₀ ≤ ε₀ * (k : Ordinal.{0})).trans le_self_add
          | an n =>
            change ε₀ ≤ ε₀ * (ω : Ordinal.{0}) ^ (n : Ordinal.{0})
            have h1 : (1 : Ordinal.{0}) ≤ (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) :=
              (Ordinal.opow_zero ω).symm.le.trans (Ordinal.opow_le_opow_right omega0_pos bot_le)
            simpa using mul_le_mul_right h1 ε₀
          | sh k n =>
            simp only [RnNodeFaithfulOrder.Key.ok] at hc
            change ε₀ ≤ RnCrossBlockSource.rootedKeyValue k n
            rw [RnCrossBlockSource.rootedKeyValue]
            have hk : (1 : Ordinal.{0}) ≤ (k : Ordinal.{0}) := by exact_mod_cast (show 1 ≤ k by omega)
            have hmul : ε₀ ≤ ε₀ * (k : Ordinal.{0}) := by simpa using mul_le_mul_right hk ε₀
            exact ((omega0_opow_epsilon 0).symm.le.trans
              (Ordinal.opow_le_opow_right omega0_pos hmul)).trans le_self_add
        · rw [first_repeated_value]
          exact eps_mono bot_le
        · rw [source_t_eq_J k]
          have h1 : J ((1 : ℕ) : Ordinal.{0}) 0 = ε₀ := by simpa using J_one_nat 0
          rw [← h1]
          exact J_mono_level (show 1 ≤ k + 1 by omega) 0
      exact hlt.not_ge (ht_pEp ▸ hle_pEp)
    · exact belowEpsFan_unitFree hfan
    · exfalso
      rw [t_leafInitUnit a k, source_t_eq_J k] at hlt
      have h1 : J ((1 : ℕ) : Ordinal.{0}) 0 = ε₀ := by simpa using J_one_nat 0
      exact hlt.not_ge (h1 ▸ J_mono_level (show 1 ≤ k + 1 by omega) 0)
    · exfalso
      rw [t_rootedLeafInitUnit a k, source_t_eq_J k] at hlt
      have h1 : J ((1 : ℕ) : Ordinal.{0}) 0 = ε₀ := by simpa using J_one_nat 0
      exact hlt.not_ge (h1 ▸ J_mono_level (show 1 ≤ k + 1 by omega) 0)
    · exfalso
      rw [t_nestInitUnit j hk, source_t_eq_J k] at hlt
      have h1 : J ((1 : ℕ) : Ordinal.{0}) 0 = ε₀ := by simpa using J_one_nat 0
      exact hlt.not_ge (h1 ▸ J_mono_level (show 1 ≤ k + 1 by omega) 0)
    · exfalso
      rw [t_rootedNestInitUnit j hk, source_t_eq_J k] at hlt
      have h1 : J ((1 : ℕ) : Ordinal.{0}) 0 = ε₀ := by simpa using J_one_nat 0
      exact hlt.not_ge (h1 ▸ J_mono_level (show 1 ≤ k + 1 by omega) 0)
  · right
    refine ⟨hge, hv_pEp.trans ((faithfulNestExt_le hpEp hx).1 (ht_pEp.symm ▸ hge))⟩

/-- **Unified rank-faithfulness of `E'` on `FragNExt ∪ UnitFree⁺` (`≤`)**:
simultaneously covers all nonempty unit-free terms (all ranks `< ε₀`) and the entire
A-R1134 `FragNExt` boundary fragment (`ε₀` through `J(k, 0)` and nested-init families). -/
theorem faithfulNestUnitFree_le {x y : U} (hx : FragNUnitFree x) (hy : FragNUnitFree y) :
    U.t x ≤ U.t y ↔ canonicalValue 2 (E' x) ≤ canonicalValue 2 (E' y) := by
  rcases hx with hxF | ⟨hxU, hxne⟩ <;> rcases hy with hyF | ⟨hyU, hyne⟩
  · exact faithfulNestExt_le hxF hyF
  · rcases fragNExt_dichotomy hxF with ⟨hxU, hxne⟩ | ⟨hxt, hxv⟩
    · exact faithful_unitFree_le hxU hxne hyU hyne
    · have hyt := t_lt_eps0_of_unitFree hyU
      have hyv := E'_value_lt_eps0_of_unitFree hyU hyne
      exact ⟨fun h => absurd (hxt.trans h) hyt.not_ge,
        fun h => absurd (hxv.trans h) hyv.not_ge⟩
  · rcases fragNExt_dichotomy hyF with ⟨hyU, hyne⟩ | ⟨hyt, hyv⟩
    · exact faithful_unitFree_le hxU hxne hyU hyne
    · have hxt := t_lt_eps0_of_unitFree hxU
      have hxv := E'_value_lt_eps0_of_unitFree hxU hxne
      exact ⟨fun _ => (hxv.trans_le hyv).le, fun _ => (hxt.trans_le hyt).le⟩
  · exact faithful_unitFree_le hxU hxne hyU hyne

/-- **Unified rank-faithfulness of `E'` on `FragNExt ∪ UnitFree⁺` (`<`)**. -/
theorem faithfulNestUnitFree {x y : U} (hx : FragNUnitFree x) (hy : FragNUnitFree y) :
    U.t x < U.t y ↔ canonicalValue 2 (E' x) < canonicalValue 2 (E' y) := by
  rw [← not_le, ← not_le, faithfulNestUnitFree_le hy hx]

/-- **Unified rank-faithfulness of `E'` on `FragNExt ∪ UnitFree⁺` (`=`)**. -/
theorem faithfulNestUnitFree_eq {x y : U} (hx : FragNUnitFree x) (hy : FragNUnitFree y) :
    U.t x = U.t y ↔ canonicalValue 2 (E' x) = canonicalValue 2 (E' y) := by
  rw [le_antisymm_iff, le_antisymm_iff, faithfulNestUnitFree_le hx hy, faithfulNestUnitFree_le hy hx]

/-! ### 5. `R1Calculator` decidable corroborations (`by decide`) and concrete `E'` instances -/

section Corroboration

private def cOne : ONote := .oadd .zero 1 .zero
private def cTwo : ONote := .oadd .zero 2 .zero
private def cOmega : ONote := .oadd cOne 1 .zero
private def cOmegaPlus1 : ONote := .oadd cOne 1 cOne
private def cOmega2Plus1 : ONote := .oadd cOne 2 cOne
private def cOmega2Plus2 : ONote := .oadd cOne 2 cTwo
private def cOmegaPowOmega : ONote := .oadd cOmega 1 .zero
private def cOmegaPowOmegaAddOmega : ONote := .oadd cOmega 1 cOmega
private def cOmegaPowOmegaAddOmega2Plus1 : ONote := .oadd cOmega 1 cOmega2Plus1
private def cOmegaPowOmegaAddOmega2Plus2 : ONote := .oadd cOmega 1 cOmega2Plus2
private def cTowerAdd : ONote := .oadd cOmegaPowOmegaAddOmega 1 .zero
private def cTowerAddEnd : ONote := .oadd cOmegaPowOmegaAddOmega 1 cOmegaPowOmegaAddOmega2Plus1
private def cTowerAddEndPlus1 : ONote := .oadd cOmegaPowOmegaAddOmega 1 cOmegaPowOmegaAddOmega2Plus2

private def nTowerAdd : NONote := ⟨cTowerAdd, by decide⟩
private def nTowerAddEnd : NONote := ⟨cTowerAddEnd, by decide⟩
private def nTowerAddEndPlus1 : NONote := ⟨cTowerAddEndPlus1, by decide⟩
private def nExpSum : NONote := ⟨cOmegaPowOmegaAddOmega, by decide⟩
private def nExpSumPS : NONote := ⟨cOmegaPowOmegaAddOmega2Plus1, by decide⟩

/-- `principalSum (ω^ω + ω) = ω^ω + ω·2 + 1`. -/
theorem r1calc_principalSum_omegaPowOmega_add_omega :
    principalSum nExpSum.val = nExpSumPS.val := by decide

/-- `endpoint (ω^(ω^ω + ω)) = ω^(ω^ω + ω) + ω^ω + ω·2 + 1`. -/
theorem r1calc_endpoint_towerAdd :
    endpoint nTowerAdd.val = nTowerAddEnd.val := by decide

/-- Sharp `intervalCheck` corroboration at `ω^(ω^ω + ω)`. -/
theorem r1calc_interval_towerAdd_true :
    intervalCheck nTowerAdd nTowerAddEnd = true := by decide

theorem r1calc_interval_towerAdd_false :
    intervalCheck nTowerAdd nTowerAddEndPlus1 = false := by decide

/-- Concrete non-CNF unit-free term: a leaf followed by `fan 1` (rank `1 + ω = ω`). -/
def leafThenFan1 : U := .child (leaves 1) (leaves 1)

theorem leafThenFan1_unitFree : UnitFree leafThenFan1 :=
  ⟨unitFree_leaves 1, unitFree_leaves 1⟩

theorem t_leafThenFan1 : U.t leafThenFan1 = ω := by
  simp [leafThenFan1, U.t, leaves_value]

/-- Non-CNF ordinal absorption in `E'`: `leafThenFan1` (3 nodes) has exact value `ω + 1`. -/
theorem E'_leafThenFan1_value : canonicalValue 2 (E' leafThenFan1) = ω + 1 := by
  rw [E'_value_of_unitFree_infinite leafThenFan1_unitFree (t_leafThenFan1 ▸ le_rfl),
    t_leafThenFan1, lhVal_omega]

/-- Concrete unit-free term of rank `ω^(ω^ω + ω)`. -/
def towerAddTerm : U :=
  .child .nil (.child (.child .nil (fan 1)) (leaves 1))

theorem towerAddTerm_unitFree : UnitFree towerAddTerm :=
  ⟨trivial, ⟨⟨trivial, ⟨trivial, unitFree_leaves 1⟩⟩, unitFree_leaves 1⟩⟩

theorem t_towerAddTerm :
    U.t towerAddTerm = ω ^ (ω ^ ω + ω) := by
  simp [towerAddTerm, fan, U.t, leaves_value]

/-- Exact value of `E' towerAddTerm` is `ω^(ω^ω + ω) + ω^ω + ω·2 + 1`. -/
theorem E'_towerAddTerm_value :
    canonicalValue 2 (E' towerAddTerm) =
      ω ^ (ω ^ ω + ω) + ω ^ ω + ω * 2 + 1 := by
  have hinf : ω ≤ U.t towerAddTerm := by
    rw [t_towerAddTerm]
    have h1 : (1 : Ordinal.{0}) ≤ ω ^ ω + ω :=
      Ordinal.one_lt_omega0.le.trans le_add_self
    simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right omega0_pos h1
  rw [E'_value_of_unitFree_infinite towerAddTerm_unitFree hinf, t_towerAddTerm]
  have hrepr : nTowerAdd.repr = ω ^ (ω ^ ω + ω) := by
    change cTowerAdd.repr = _
    simp [cTowerAdd, cOmegaPowOmegaAddOmega, cOmega, cOne, ONote.repr]
  have hend_repr : nTowerAddEnd.val.repr = ω ^ (ω ^ ω + ω) + ω ^ ω + ω * 2 + 1 := by
    change cTowerAddEnd.repr = _
    simp [cTowerAddEnd, cOmegaPowOmegaAddOmega, cOmegaPowOmegaAddOmega2Plus1,
      cOmega2Plus1, cOmega, cOne, ONote.repr, add_assoc]
  rw [← hrepr, lhVal_eq_principalSum nTowerAdd]
  have hps : principalSum nTowerAdd.val = nTowerAddEnd.val := by decide
  rw [hps, hrepr]
  exact hend_repr

end Corroboration

end LogicUnity.CrossRepo.RnNodeFaithfulUnitFree

#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.lhVal_eq_principalSum
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.lhVal_omega_opow
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.kappaVal_omega_opow
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.N_eq_self_of_unitFree
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.t_lt_eps0_of_unitFree
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.E'_value_of_unitFree_finite
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.E'_value_of_unitFree_infinite
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.E'_valueIndex_of_unitFree_finite
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.E'_valueIndex_of_unitFree_infinite
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.E'Canon_eq_encoder_of_unitFree_infinite
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.faithful_unitFree_le
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.faithful_unitFree
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.faithful_unitFree_eq
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.faithfulNestUnitFree_le
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.faithfulNestUnitFree
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.faithfulNestUnitFree_eq
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.r1calc_principalSum_omegaPowOmega_add_omega
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.r1calc_endpoint_towerAdd
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.r1calc_interval_towerAdd_true
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.r1calc_interval_towerAdd_false
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.E'_leafThenFan1_value
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulUnitFree.E'_towerAddTerm_value
