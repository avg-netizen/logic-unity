import Tables
import Depth

/-! Simultaneous application to the universal normalized comparison and
a separate consequence for an externally supplied minimal rank. -/
namespace Row314

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

def clean (r : Link) : Bool :=
  decide (r.hi.s % 32768 = 0 ∧ r.hi.b % 32768 ≠ 32766 ∧
    r.hi.b % 32768 ≠ 32767 ∧ r.hi.b % 32768 ≠ 5054)

theorem all_clean : book.all clean := by decide +kernel

theorem missed (n : ℕ) (h : Covered n) :
    n%32768 ≠ 32766 ∧ n%32768 ≠ 32767 ∧ n%32768 ≠ 5054 := by
  obtain ⟨r,hr,t,rfl⟩ := h
  have k := List.all_eq_true.mp all_clean r hr
  unfold clean at k
  obtain ⟨m,z⟩ := of_decide_eq_true k
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero m
  unfold F.atN
  rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  exact z

theorem clear (t : ℕ) :
    ¬Covered (first68.atN t) ∧ ¬Covered (mid68.atN t) ∧ ¬Covered (last68.atN t) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩ <;> have z := missed _ h <;>
    simp only [first68,mid68,last68,F.atN] at z <;> omega

def Quick (n : ℕ) := T^[24] (X n) = T^[24] (Y n)
def Required (n : ℕ) := Outside68 n ∧ ¬ Covered n ∧ ¬ Quick n

theorem combined {P : ℕ → Prop} (inv : Inv P) :
    (∀ n, Test P n) ↔ ∀ n, Required n → Test P n := by
  refine ⟨fun all n _ => all n, fun rest n => ?_⟩
  have need (k : ℕ) (a : Outside68 k) (b : ¬Covered k) : Test P k := by
    by_cases h : Quick k
    · exact equal inv ⟨24,24,h⟩
    exact rest k ⟨a,b,h⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hit : Covered n
    · obtain ⟨j,lt,e⟩ := smaller inv hit
      exact e.mpr (ih j lt)
    by_cases late : 2^68 ∣ X n+1
    · obtain ⟨t,rfl⟩ := (hard68 n).mp late
      obtain ⟨p,q,r⟩ := escape68 t
      obtain ⟨a,b,c⟩ := clear t
      rw [signed68 inv]
      simp [need _ p a,need _ q b,need _ r c]
    exact need n late hit

/-- Application to any statement already reduced to the normalized tests. -/
theorem transfer {goal : Prop} {P : ℕ → Prop} (inv : Inv P)
    (reduction : goal ↔ ∀ n, Test P n) : goal ↔ ∀ n, Required n → Test P n :=
  reduction.trans (combined inv)

/-- Application of the 352 exclusions to a rank with the stated minimality. -/
theorem at_rank {W : ℕ → ℕ} (minimal : Minimal (Active W)) {n : ℕ} (hit : Covered n)
    {P : ℕ → Prop} (inv : Inv P) (below : Below W P (B n)) : Q P (B n) := by
  by_contra bad
  exact excluded minimal hit ⟨valid _,P,inv,below,bad⟩

#print axioms all_clean
#print axioms combined
#print axioms transfer
#print axioms at_rank
end Row314
