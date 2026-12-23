import LogicUnity.CrossRepo.RealizeTapePointwiseDescent
import LogicUnity.CrossRepo.AppMovingObserver
import LogicUnity.CrossRepo.RoadWitnessRigid

namespace LogicUnity.CrossRepo.DotWitnessReverseZeroCompression

open Proofs.III25
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical AppFiniteCriticalAction AppMovingObserver
open RealizeTapePointwise
open RoadWitnessRigid (same_residue)

def shoulder (s d : ℕ) : LTerm := shiftWord (2^s-d-1)

private theorem shoulder_eval {s d k : ℕ} (D : d < 2^s) (L : s ≤ k) :
    evalL k (shoulder s d) = 2^s-d :=
  numeral_at (Nat.sub_pos_of_lt D) ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) L))

private theorem cap_action (H : Leveled) (n i : ℕ) (w : LTerm) :
    actN n w i = min n (action H w i) :=
  sigN_agrees H n _

/-- A finite shoulder's newly added zero can be compressed to the
first height where the fixed lower deficit fits in half a block.
No activation at the isolated terminal zero can be gained simply
by postponing it. -/
theorem shoulder_terminal_transport (H : Leveled) {d s₀ s : ℕ}
    (Room : 2*d < 2^s₀) (L : s₀ < s) :
    ∃ t : LTerm, sig H t = s₀ ∧ action H t s₀ = s ∧
      ∀ i < s₀, actN (s+1) (shoulder s d) i =
        min (s+1) (action H t (action H (shoulder s₀ d) i)) := by
  have D : d < 2^s₀ := by omega
  have Ds : d < 2^s := D.trans_le (Nat.pow_le_pow_right (by decide) L.le)
  let t := pairWord s₀ s
  obtain ⟨T,A⟩ := pair_actions L (Nat.lt_succ_self s)
  change sigN (s+1) t = s₀ at T
  change actN (s+1) t s₀ = s at A
  rw [sigN_agrees H] at T
  rw [cap_action H] at A
  have Ct : sig H t = s₀ := (min_eq_iff.mp T).elim (fun r => by omega) (fun r => r.1)
  have At : action H t s₀ = s := (min_eq_iff.mp A).elim (fun r => by omega) (fun r => r.1)
  let N := action H t (s₀+1)
  have SN : s < N := At.symm ▸ (action_mono H t (Nat.lt_succ_self s₀))
  have Hn : s+1 ≤ N := SN
  let w := shoulder s₀ d
  have E := observe_app H t w (s₀+1)
  have F := observer_finite_shoulder H t (Nat.lt_succ_self s₀) D
    (show 2*d < 2^(sig H t) by simpa only [Ct] using Room) (Ct.symm ▸ Nat.le_succ _)
  change evalL N (.dot t w) = observer H t (s₀+1) (evalL (s₀+1) w) at E
  change 2^N-observer H t (s₀+1) (2^(s₀+1)-(2^s₀+d)) = 2^(action H t s₀)+d at F
  rw [At,pow_succ,Nat.mul_two,show 2^s₀+2^s₀-(2^s₀+d)=2^s₀-d by omega] at F
  rw [shoulder_eval D (Nat.le_succ s₀)] at E
  rw [←E] at F
  have Ex : evalL N (.dot t w) = 2^N-(2^s+d) := by
    have B := (evalL_range N (.dot t w)).2
    omega
  have powB : (2:ℕ)^(s+1) ≤ 2^N := Nat.pow_le_pow_right (by decide) Hn
  have repr : 2^N-(2^s+d) = (2^N-2^(s+1))+(2^s-d) := by
    rw [pow_succ (2:ℕ) s,Nat.mul_two] at powB ⊢
    omega
  have dv : (2:ℕ)^(s+1) ∣ 2^N-2^(s+1) := Nat.dvd_sub (pow_dvd_pow 2 Hn) dvd_rfl
  have p : 0 < (2:ℕ)^s-d := Nat.sub_pos_of_lt Ds
  have res : PositiveResidue (2^(s+1)) (2^N-(2^s+d)) = 2^s-d := by
    rw [repr]
    unfold PositiveResidue
    rw [show 2^N-2^(s+1)+(2^s-d)-1 = (2^N-2^(s+1))+(2^s-d-1) by omega,
      Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (show (2:ℕ)^s-d-1<2^(s+1) by rw [pow_succ,Nat.mul_two]; omega),
      Nat.sub_add_cancel p]
  have Q := evalL_residue Hn (.dot t w)
  rw [Ex,res] at Q
  have Eq : evalL (s+1) (.dot t w) = evalL (s+1) (shoulder s d) :=
    Q.symm.trans (shoulder_eval Ds (Nat.le_succ _)).symm
  refine ⟨t,Ct,At,?_⟩
  intro i I
  have Act := (same_residue Eq).2 i
  have Fixed : action H t i = i := action_fix H t (Ct.symm ▸ I)
  have Inter := action_app H t w i
  rw [Fixed] at Inter
  rw [←Act,cap_action H,Inter]

theorem shoulder_terminal_visibility (H : Leveled) {d s₀ s i : ℕ}
    (Room : 2*d < 2^s₀) (L : s₀ ≤ s) (I : i < s₀) :
    actN (s+1) (shoulder s d) i ≤ s ↔ actN (s₀+1) (shoulder s₀ d) i ≤ s₀ := by
  rcases L.eq_or_lt with rfl|L
  · rfl
  obtain ⟨t,_,At,Q⟩ := shoulder_terminal_transport H Room L
  rw [Q i I,cap_action H,←At]
  have U : ∀ n x, min (n+1) x ≤ n ↔ x ≤ n := by
    intro n x
    rcases le_or_gt (n+1) x with B|B
    · rw [min_eq_left B]
      omega
    · rw [min_eq_right B.le]
  rw [U,U]
  exact (action_mono H t).le_iff_le

/-- Compression decreases all already visible coordinates below the
translator's critical index. An action reaching exactly the old
terminal zero reaches exactly the new terminal zero. -/
theorem shoulder_terminal_shrinks (H : Leveled) {d s₀ s i : ℕ}
    (Room : 2*d < 2^s₀) (L : s₀ < s) (I : i < s₀)
    (A : actN (s+1) (shoulder s d) i ≤ s) :
    actN (s₀+1) (shoulder s₀ d) i ≤ actN (s+1) (shoulder s d) i ∧
    (actN (s+1) (shoulder s d) i = s → actN (s₀+1) (shoulder s₀ d) i = s₀) := by
  obtain ⟨t,_,At,Q⟩ := shoulder_terminal_transport H Room L
  have F := (shoulder_terminal_visibility H Room L.le I).mp A
  rw [cap_action H] at F
  have F' : action H (shoulder s₀ d) i ≤ s₀ := by omega
  have M := (action_mono H t).monotone F'
  rw [At] at M
  have Late := Q i I
  rw [min_eq_right (M.trans (Nat.le_succ _))] at Late
  rw [cap_action H,min_eq_right (F'.trans (Nat.le_succ _))]
  constructor
  · rw [Late]
    exact (action_mono H t).le_apply
  · intro K
    exact (action_mono H t).injective (Late.symm.trans (K.trans At.symm))

#print axioms shoulder_terminal_transport
#print axioms shoulder_terminal_visibility
#print axioms shoulder_terminal_shrinks

end LogicUnity.CrossRepo.DotWitnessReverseZeroCompression
