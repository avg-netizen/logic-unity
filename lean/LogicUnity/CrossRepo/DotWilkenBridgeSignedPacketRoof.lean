import LogicUnity.CrossRepo.DotWilkenBridgePureLimitTail
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCellFold

namespace LogicUnity.CrossRepo.DotWilkenBridgeSignedPacketRoof
open Ordinal OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnCarlsonRecurrence (smallInterval_recurrence)
open RnKappaIndex (laws)
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgePureLimitTail (positive_residual_cannot_leave_cell)
open RnSerialCalibration (rows_le rows2_rows1)

noncomputable section
set_option maxHeartbeats 1600000

/-- Confine a rooted payload to one cell using its own positive row-one
roof, then recover its complete signed order/row diagram by subtraction.
There is no assumption that the entire original profile is one ν-bar. -/
theorem signed_payload_compresses_below_epsilon_base {R : Rows}
    (hR : presents (·≤2) false R) {a x e : O} (aA : a<A) (E : (ω:O)^a=a)
    (X : ¬ kappaVal R a∣x) (H : R 1 x e) :
    ∃ f : O→O,
      (∀ p, x≤p → p≤e → 0<f p ∧ f p<kappaVal R a) ∧
      (∀ p q, x≤p → p≤e → x≤q → q≤e →
        (f p<f q ↔ p<q) ∧ (R 1 (f p) (f q) ↔ R 1 p q) ∧
        (R 2 (f p) (f q) ↔ R 2 p q)) := by
  let k := kappaVal R a
  let j := x/k
  let d := k*j
  let r := x%k
  let f (p : O) := p-d
  have kp := (native_kappa_gt_one hR aA E).pos
  have rp : 0<r := pos_iff_ne_zero.2 (fun eq=>X (Ordinal.dvd_iff_mod_eq_zero.2 eq))
  have rk : r<k := Ordinal.mod_lt _ kp.ne'
  have EQ : d+r=x := Ordinal.div_add_mod x k
  have Roof : e<d+k := positive_residual_cannot_leave_cell hR aA E rp rk (EQ.symm ▸ H)
  have DX : d≤x := EQ ▸ le_self_add
  have FF (p : O) (P : x≤p) : d+f p=p := Ordinal.add_sub_cancel_of_le (DX.trans P)
  have FB (p : O) (P : x≤p) (U : p≤e) : 0<f p ∧ f p<k := by
    have R : r≤f p := (add_le_add_iff_left d).1 (EQ.trans_le (P.trans_eq (FF p P).symm))
    exact ⟨rp.trans_le R,(add_lt_add_iff_left d).1 ((FF p P).trans_lt (U.trans_lt Roof))⟩
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  refine ⟨f,FB,?_⟩
  intro p q P U Q V
  have OP : f p<f q ↔ p<q := by
    constructor
    · intro l; exact (FF p P).symm.trans_lt (((add_lt_add_iff_left d).2 l).trans_eq (FF q Q))
    · intro l; exact (add_lt_add_iff_left d).1 ((FF p P).trans_lt (l.trans_eq (FF q Q).symm))
  refine ⟨OP,?_⟩
  by_cases T : p≤q
  · have T' : f p≤f q := (add_le_add_iff_left d).1 ((FF p P).trans_le (T.trans_eq (FF q Q).symm))
    have L := smallInterval_recurrence hR a1 aA ai j (f p) (f q)
      (FB p P U).1 T' (FB q Q V).2.le
    change (R 1 (d+f p) (d+f q) ↔ _) ∧ (R 2 (d+f p) (d+f q) ↔ _) at L
    rw [FF p P,FF q Q] at L
    exact ⟨L.1.symm,L.2.symm⟩
  · have T' : ¬ f p≤f q := fun h=>T ((FF p P).symm.trans_le
      (((add_le_add_iff_left d).2 h).trans_eq (FF q Q)))
    exact ⟨iff_of_false (fun h=>T' (rows_le hR (by decide) h)) (fun h=>T (rows_le hR (by decide) h)),
      iff_of_false (fun h=>T' (rows_le hR (by decide) h)) (fun h=>T (rows_le hR (by decide) h))⟩

/-- A negative source-to-payload row-two edge enforces the confinement
whenever the outer source is the native ν root and has a later target.
It is not enough to just keep the positive rows of the packet. -/
theorem signed_nu_packet_compresses_below_epsilon_base {R : Rows}
    (hR : presents (·≤2) false R) {a i x e d : O} (aA : a<A) (E : (ω:O)^a=a)
    (I : i≤muVal R a) (P : nuVal R a i≤x) (B : x≤d)
    (V : R 2 (nuVal R a i) d) (N : ¬ R 2 (nuVal R a i) x) (H : R 1 x e) :
    ∃ f : O→O,
      (∀ p, x≤p → p≤e → 0<f p ∧ f p<kappaVal R a) ∧
      (∀ p q, x≤p → p≤e → x≤q → q≤e →
        (f p<f q ↔ p<q) ∧ (R 1 (f p) (f q) ↔ R 1 p q) ∧
        (R 2 (f p) (f q) ↔ R 2 p q)) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have G (p : O) := rowTwo_nuVal_iff_mem_bar_dvd (x:=p) hR a1 aA ai I
  have X : ¬ kappaVal R a∣x := fun g=>N ((G x).2 ⟨bar_bounds ((G d).1 V).1 P B,g⟩)
  exact signed_payload_compresses_below_epsilon_base hR aA E X H

#print axioms signed_payload_compresses_below_epsilon_base
#print axioms signed_nu_packet_compresses_below_epsilon_base
end
end LogicUnity.CrossRepo.DotWilkenBridgeSignedPacketRoof
