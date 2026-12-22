import Frontier

/-! Symbolic finite obstruction at positive integer starts. Every inverse
step is enumerated with its slope. Both clocks can vary independently. -/

namespace Row314.Barrier
open Row314 Function

set_option maxRecDepth 80000
set_option maxHeartbeats 150000000

def Safe (x z : ℕ) :=
  ∀ n, X n ≤ 256*x → (z=X n → X n=x) ∧ z≠Y n

def safe (x z : F) : Bool :=
  decide (z.s%59049=0) &&
   ((z.b%19683 != 506) || (z == x) || (decide (z.b > 256*x.b ∧ z.s ≥ 256*x.s))) &&
   ((z.b%59049 != 1516) || decide (z.b>768*x.b ∧ z.s ≥ 768*x.s))

theorem safe_ok {x z : F} (h : safe x z) (t : ℕ) : Safe (x.atN t) (z.atN t) := by
  simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,
    beq_iff_eq] at h
  obtain ⟨⟨m,l⟩,u⟩ := h
  obtain ⟨w,hw⟩ := Nat.dvd_of_mod_eq_zero m
  have hz : z.s*t = 59049*(w*t) := by rw [hw,Nat.mul_assoc]
  intro n bound
  unfold X Y F.atN at *
  constructor
  · rcases l with (off|rfl)|⟨_,hs⟩
    · omega
    · omega
    · have := Nat.mul_le_mul_right t hs
      rw [Nat.mul_assoc] at this
      omega
  · rcases u with off|⟨_,hs⟩
    · omega
    · have := Nat.mul_le_mul_right t hs
      rw [Nat.mul_assoc] at this
      omega

def evenPre (z : F) : F := ⟨2*z.b,2*z.s⟩
def oddPre (z : F) : F := ⟨(2*z.b-1)/3,2*(z.s/3)⟩

def back (x : F) : ℕ → F → Bool
  | 0,z => safe x z
  | j+1,z => safe x z && back x j (evenPre z) &&
    (z.b%3 != 2 || back x j (oddPre z))

theorem back_ok {x z : F} {d : ℕ} (h : back x d z) (t : ℕ) {y j : ℕ}
    (le : j≤d) (meet : T^[j] y=z.atN t) : Safe (x.atN t) y := by
  induction d generalizing z j with
  | zero =>
    obtain rfl : j=0 := by omega
    rw [iterate_zero_apply] at meet
    rw [meet]
    exact safe_ok h t
  | succ d ih =>
    simp only [back,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
    obtain ⟨⟨here,u⟩,v⟩ := h
    cases j with
    | zero =>
      rw [iterate_zero_apply] at meet
      rw [meet]
      exact safe_ok here t
    | succ j =>
      rw [iterate_succ_apply'] at meet
      have div := of_decide_eq_true (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp here).1).1
      have hs : z.s=3*(z.s/3) := by omega
      have ht : z.s*t=3*((z.s/3)*t) := by
        calc z.s*t = (3*(z.s/3))*t := congrArg (· * t) hs
             _ = _ := Nat.mul_assoc _ _ _
      rw [T, F.atN] at meet
      split at meet
      · apply ih u (j:=j) (by omega)
        unfold F.atN evenPre
        dsimp
        rw [Nat.mul_assoc]
        omega
      · have eq : z.b%3=2 := by omega
        apply ih (v.resolve_left (fun ne => ne eq)) (j:=j) (by omega)
        unfold F.atN oddPre
        dsimp
        rw [Nat.mul_assoc]
        omega

def visit (x : F) (d : ℕ) : ℕ → F → Bool
  | 0,z => back x d z
  | i+1,z => back x d z && decide (z.s%2=0) && visit x d i z.tick

theorem visit_ok {x z : F} {d h : ℕ} (cert : visit x d h z) (t : ℕ)
    {i j y : ℕ} (a : i ≤ h) (b : j ≤ d)
    (meet : T^[i] (z.atN t) = T^[j] y) : Safe (x.atN t) y := by
  induction h generalizing z i with
  | zero =>
    obtain rfl : i=0 := by omega
    exact back_ok cert t b meet.symm
  | succ h ih =>
    simp only [visit,Bool.and_eq_true,decide_eq_true_eq] at cert
    obtain ⟨⟨now,ev⟩,next⟩ := cert
    cases i with
    | zero => exact back_ok now t b meet.symm
    | succ i =>
      rw [iterate_succ_apply, ← F.tick_eq _ ev] at meet
      exact ih next (by omega) meet

def line : F := ⟨215892499731339804671,215892499727278669824⟩

theorem valid : visit line 20 20 line := by decide +kernel

theorem address (t : ℕ) : line.atN t = X (10968475320395255+10968475320188928*t) := by
  unfold line F.atN X
  dsimp
  omega

theorem no_contact (t n i j : ℕ) (u : i≤20) (v : j≤20)
    (price : X n ≤ 256 * line.atN t) :
    (T^[i] (line.atN t) = T^[j] (X n) → X n=line.atN t) ∧
    T^[i] (line.atN t) ≠ T^[j] (Y n) :=
  ⟨fun eq => (visit_ok valid t u v eq n price).1 rfl,
   fun eq => (visit_ok valid t u v eq n price).2 rfl⟩

#print axioms address
#print axioms valid
#print axioms no_contact
end Row314.Barrier
