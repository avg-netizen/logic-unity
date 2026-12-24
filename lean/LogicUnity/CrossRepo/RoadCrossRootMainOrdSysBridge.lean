import LogicUnity.CrossRepo.RoadCrossRootMainMeasOtName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpProg
import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysDef

/-!
# The bridge: names are ordinals, with their own order, + and ·ω^(ω^j)

Let X be a linear order and φ a strictly increasing map from X to the ordinals. A name over X gets the ordinal `ord φ L`: seed i is ω^(ω^ω·(1+φ i)).
* `cmp_ord`, `nrm_ord`: the comparison and the equality of names are those of the ordinals.
* `ord_append`, `ord_mul`: joining names is the sum of ordinals, and `mulN j` is the product with ω^(ω^j).
* `ord_onto`: if φ maps X onto the ordinals below β, every ordinal below ω^(ω^ω·(1+β)) has a name.
-/

namespace LogicUnity.CrossRepo.OrdSys
open Ordinal Cardinal
open LogicUnity.CrossRepo.MainCoitPart (W)
open LogicUnity.CrossRepo.MainMeasCalc (Nm val val_dl val_norm norm norm_dec ltL_iff nf nlt)
open LogicUnity.CrossRepo.MainMeasSum (Tm sm Right Down ltG_iff sm_lt cmp nrm nrm_gen nrm_idem pw_pos val_append pt pt_eq_iff cmp_iff)
open LogicUnity.CrossRepo.MainMeasOt (Onto place onto_nor Nor trm expo)
open LogicUnity.CrossRepo.MainMeasExp (mulN mj nrm_mulN)

set_option autoImplicit false

universe u v

/-! ### A product with ω^(ω^j) sees only the first term -/

theorem sm_le_mul {A : Type v} {φ : A → Ordinal.{u}} {e : Ordinal.{u}} : ∀ {L : List A}, (∀ a ∈ L, φ a ≤ e) → sm φ L ≤ ω ^ e * L.length
  | [], _ => by simp [sm]
  | a :: L, H => by
    have ih := sm_le_mul (L := L) fun b hb => H b (List.mem_cons_of_mem _ hb)
    have h1 : (ω : Ordinal.{u}) ^ φ a ≤ ω ^ e := opow_le_opow_right omega0_pos (H a List.mem_cons_self)
    rw [sm, List.length_cons, Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add h1 ih

theorem sm_mul {A : Type v} {φ : A → Ordinal.{u}} {a : A} {L : List A} (H : ∀ b ∈ L, φ b ≤ φ a) (j : ℕ) :
    sm φ (a :: L) * ω ^ (ω ^ j : Ordinal.{u}) = ω ^ (φ a + ω ^ j) := by
  have up : sm φ (a :: L) ≤ ω ^ φ a * (a :: L).length := sm_le_mul fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    exacts [le_rfl, H b hb]
  have w1 : (1 : Ordinal.{u}) ≤ ω ^ j := Order.one_le_iff_pos.mpr (pow_pos omega0_pos j)
  have w2 : (ω : Ordinal.{u}) ≤ ω ^ (ω ^ j : Ordinal.{u}) := by
    conv_lhs => rw [← opow_one ω]
    exact opow_le_opow_right omega0_pos w1
  have n : (((a :: L).length : ℕ) : Ordinal.{u}) * ω ^ (ω ^ j : Ordinal.{u}) = ω ^ (ω ^ j : Ordinal.{u}) := by
    rw [← opow_natCast]
    refine mul_omega0_opow_opow (pos_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (List.length_cons ▸ Nat.succ_ne_zero _))) ?_
    rw [opow_natCast]
    exact (natCast_lt_omega0 _).trans_le w2
  rw [opow_add]
  refine le_antisymm ?_ (mul_le_mul_left (le_self_add : ω ^ φ a ≤ _) _)
  calc _ ≤ ω ^ φ a * (a :: L).length * ω ^ (ω ^ j : Ordinal.{u}) := mul_le_mul_left up _
    _ = _ := by rw [mul_assoc, n]

/-! ### The ordinal of a name -/

section
variable {X : Type v} [LinearOrder X] (φ : X → Ordinal.{u})

/-- The exponent of a term. -/
noncomputable def xp (t : Nm X) : Ordinal.{u} := ω ^ (ω : Ordinal.{u}) * place φ t.1 + val t.2

/-- **The ordinal of a name.** -/
noncomputable def ord (L : Tm X) : Ordinal.{u} := sm (xp φ) L

theorem xp_nf (t : Nm X) : xp φ (nf t) = xp φ t := by simp only [xp, nf, val_norm]

variable {φ}

theorem xp_right (hφ : StrictMono φ) : Right (nlt (I := X)) (xp φ) fun _ => True := by
  have key (l l' : List ℕ) : MainMeasCalc.ltL (norm l) (norm l') = true ↔ val.{u} l < val l' := by
    rw [ltL_iff (norm_dec l) (norm_dec l'), val_norm, val_norm]
  have big {a b : Ordinal.{u}} (l : a < b) (c c' : List ℕ) :
      ω ^ (ω : Ordinal.{u}) * a + val c < ω ^ (ω : Ordinal.{u}) * b + val c' := by
    refine lt_of_lt_of_le ((add_lt_add_iff_left _).mpr (val_dl c)) (le_trans ?_ le_self_add)
    rw [← mul_succ]; exact mul_le_mul_right (Order.succ_le_of_lt l) _
  have z (i : X) : (0 : Ordinal.{u}) < 1 + φ i := zero_lt_one.trans_le le_self_add
  rintro ⟨_ | i, l⟩ ⟨_ | j, l'⟩ - -
  · change _ ↔ ω ^ (ω : Ordinal.{u}) * 0 + val l < ω ^ (ω : Ordinal.{u}) * 0 + val l'
    rw [mul_zero, zero_add, zero_add]; exact key l l'
  · exact iff_of_true rfl (big (z j) l l')
  · exact iff_of_false (by simp [nlt]) (big (z i) l' l).not_gt
  · simp only [nlt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, key]
    change _ ↔ ω ^ (ω : Ordinal.{u}) * (1 + φ i) + val l < ω ^ (ω : Ordinal.{u}) * (1 + φ j) + val l'
    rcases lt_trichotomy i j with c | rfl | c
    · exact iff_of_true (.inl c) (big ((add_lt_add_iff_left _).mpr (hφ c)) _ _)
    · simp
    · refine iff_of_false ?_ (big ((add_lt_add_iff_left _).mpr (hφ c)) _ _).not_gt
      rintro (d | d)
      exacts [lt_asymm c d, c.ne' d.1]

theorem ord_nrm (hφ : StrictMono φ) (L : Tm X) : Down nlt (nrm L) ∧ ord φ (nrm L) = ord φ L :=
  (nrm_gen (xp_right hφ) (xp_nf φ) (L := L) fun _ _ => trivial).2

/-- **The comparison of names is the order of the ordinals.** -/
theorem cmp_ord (hφ : StrictMono φ) (L L' : Tm X) : cmp L L' = true ↔ ord φ L < ord φ L' := by
  rw [← (ord_nrm hφ L).2, ← (ord_nrm hφ L').2]
  exact ltG_iff (xp_right hφ) (fun _ _ => trivial) (fun _ _ => trivial) (ord_nrm hφ L).1 (ord_nrm hφ L').1

/-- **Equality of names is equality of the ordinals.** -/
theorem nrm_ord (hφ : StrictMono φ) (L L' : Tm X) : nrm L = nrm L' ↔ ord φ L = ord φ L' := by
  constructor
  · intro e; rw [← (ord_nrm hφ L).2, e, (ord_nrm hφ L').2]
  · intro e
    have r := isRegular_aleph_one.{0}
    have h := aleph0_lt_aleph_one.{0}
    rw [← pt_eq_iff r h]
    refine le_antisymm (not_lt.mp fun c => ?_) (not_lt.mp fun c => ?_)
    · exact ((cmp_ord hφ _ _).mp ((cmp_iff r h _ _).mpr c)).ne' e
    · exact ((cmp_ord hφ _ _).mp ((cmp_iff r h _ _).mpr c)).ne e

/-- **Joining names is the sum.** -/
theorem ord_append (L L' : Tm X) : ord φ (L ++ L') = ord φ L + ord φ L' := MainMeasPat.sm_append _ _ _

theorem ord_one : ord φ [((none, []) : Nm X)] = 1 := by
  change ω ^ (ω ^ (ω : Ordinal.{u}) * 0 + 0) + 0 = 1
  rw [mul_zero, add_zero, add_zero, opow_zero]

/-- **`mulN j` is the product with ω^(ω^j).** -/
theorem ord_mul (hφ : StrictMono φ) (j : ℕ) (L : Tm X) : ord φ (mulN j L) = ord φ L * ω ^ (ω ^ j : Ordinal.{u}) := by
  obtain ⟨d, e⟩ := ord_nrm hφ L
  rw [← e, mulN]
  generalize nrm L = N at d
  match N, d with
  | [], _ => exact (zero_mul _).symm
  | t :: N, d =>
    have H : ∀ b ∈ N, xp φ b ≤ xp φ t := fun b hb => ((xp_right hφ).false trivial trivial).mp ((List.pairwise_cons.mp d).1 b hb)
    refine Eq.trans ?_ (sm_mul H j).symm
    change ω ^ xp φ (nf (t.1, t.2 ++ [j])) + 0 = _
    rw [add_zero, xp_nf, xp, xp, val_append, ← add_assoc]
    change ω ^ (_ + (W j + 0)) = _
    rw [add_zero]; rfl

theorem pw_pos' (a : Ordinal.{u}) : 0 < (ω : Ordinal.{u}) ^ a := opow_pos _ omega0_pos

/-- The ordinals of names lie below ω^(ω^ω·(1+β)). -/
theorem ord_lt {β : Ordinal.{u}} (H : Onto φ β) (L : Tm X) : ord φ L < ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + β)) := by
  refine sm_lt (xp_right H.1) (fun t _ => ?_)
  have b : place φ t.1 < 1 + β := (H.bot.2 _).mpr ⟨t.1, rfl⟩
  refine ((add_lt_add_iff_left _).mpr (val_dl t.2)).trans_le ?_
  rw [← mul_succ]; exact mul_le_mul_right (Order.succ_le_of_lt b) _

theorem val_sm : ∀ l : List ℕ, val.{u} l = sm (fun n : ℕ => (n : Ordinal.{u})) l
  | [] => rfl
  | k :: l => by rw [val, sm, val_sm l, opow_natCast]; rfl

/-- **Every ordinal below ω^(ω^ω·(1+β)) has a name** over an order of type β. -/
theorem ord_onto {β : Ordinal.{u}} (H : Onto φ β) {δ : Ordinal.{u}} (l : δ < ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + β))) : ∃ L : Tm X, ord φ L = δ := by
  obtain ⟨L, e⟩ := ((onto_nor H).2 δ).mp l
  refine ⟨(Nor.iso.symm L).1.map trm, Eq.trans ?_ e⟩
  change _ = sm (expo φ) (Nor.iso.symm L).1
  generalize (Nor.iso.symm L).1 = M
  induction M with
  | nil => rfl
  | cons p M ih =>
    change ω ^ xp φ (trm p) + ord φ (M.map trm) = ω ^ expo φ p + sm (expo φ) M
    rw [ih]
    congr 2
    exact congrArg (_ + ·) (val_sm _)

end

end LogicUnity.CrossRepo.OrdSys
