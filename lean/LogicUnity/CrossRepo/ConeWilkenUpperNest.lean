import LogicUnity.CrossRepo.Wilken2021Segment

/-!
# Nested Wilken collapses over a finite ladder

Use N+1 levels. The highest operator gives Ω_N at argument zero.
The next N operators read the arguments built from Ω_N and lower
terms. At every step we maintain actual term membership and check
the domain bound for the original hull operation.
-/

namespace LogicUnity.CrossRepo.ConeWilkenUpper
open Ordinal Wilken2021
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {Ω : ℕ → O} {N m k j i : ℕ} {a b u v x y : O}
variable (L : Ladder Ω)
include L

def Good (Ω : ℕ → O) (N : ℕ) (x : O) : Prop :=
  T Ω (N+1) 0 x ∧ x < Ω (N+1)

theorem zero_good (N : ℕ) : Good Ω N 0 := ⟨Hull.zero_mem L,L.pos _⟩

theorem add_good (p : Good Ω N x) (q : Good Ω N y) : Good Ω N (x+y) :=
  ⟨Hull.add p.1 q.1,L.principal _ p.2 q.2⟩

theorem top_hull (hm : m < N) (a b : O) : C Ω (N+1) m a b (Ω N) := by
  rw [←theta_zero (Nat.lt_succ_self N) L]
  exact Hull.high hm (Nat.lt_succ_self N) (L.pos _) (Hull.zero_mem L)

theorem top_good (h : 0 < N) : Good Ω N (Ω N) := ⟨top_hull L h _ _,L.lt_succ _⟩

theorem mul_hull (hm : m < N) (a b : O) (i : ℕ) :
    C Ω (N+1) m a b (Ω N * (i : O)) := by
  induction i with
  | zero => simpa using (show C Ω (N+1) m a b 0 from Hull.zero_mem L)
  | succ i ih =>
    rw [Nat.cast_succ,mul_add_one]
    exact Hull.add ih (top_hull L hm a b)

theorem mul_good (h : 0 < N) (i : ℕ) : Good Ω N (Ω N * (i : O)) := by
  induction i with
  | zero => simpa using zero_good L N
  | succ i ih =>
    rw [Nat.cast_succ,mul_add_one]
    exact add_good L ih (top_good L h)

noncomputable def nest (Ω : ℕ → O) (N k : ℕ) (x : O) : O :=
  if h : k < N then theta Ω (N+1) k (nest Ω N (k+1) x) else x
termination_by N-k

omit L in
theorem nest_step (hk : k < N) (x : O) :
    nest Ω N k x = theta Ω (N+1) k (nest Ω N (k+1) x) := by
  rw [nest,dif_pos hk]

omit L in
theorem nest_end (hk : N ≤ k) (x : O) : nest Ω N k x = x := by
  rw [nest,dif_neg (not_lt.mpr hk)]

theorem nest_spec (hk : k ≤ N) (p : Good Ω N x) :
    T Ω (N+1) 0 (nest Ω N k x) ∧ nest Ω N k x < Ω (k+1) := by
  induction h : N-k using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases hk.lt_or_eq with w|rfl
    · obtain ⟨t,b⟩ := ih (N-(k+1)) (by omega) (k:=k+1) w rfl
      rw [nest_step w]
      have q : k < N+1 := by omega
      refine ⟨?_,theta_lt_of_Tp L q (Wilken2021.lift L (Nat.zero_le k) q zero_le t)⟩
      rcases Nat.eq_zero_or_pos k with rfl|a
      · exact Hull.self b t
      exact Hull.high a q b t
    · rw [nest_end le_rfl]
      exact p

theorem nest_base (hk : k < N) (x : O) : Ω k ≤ nest Ω N k x := by
  rw [nest_step hk]
  exact Omega_le_theta (by omega) L

theorem nest_principal (hk : k < N) (x : O) :
    IsPrincipal (· + ·) (nest Ω N k x) := by
  rw [nest_step hk]
  exact theta_principal (by omega) L

theorem nest_hull (p : Good Ω N x) (h : C Ω (N+1) m a b x)
    (e : m < j) : C Ω (N+1) m a b (nest Ω N j x) := by
  induction l : N-j using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases r : j < N
    · rw [nest_step r]
      exact Hull.high e (by omega) (nest_spec L r p).2
        (ih (N-(j+1)) (by omega) (j:=j+1) (by omega) rfl)
    rw [nest_end (not_lt.mp r)]
    exact h

def Seen (Ω : ℕ → O) (N k : ℕ) (y x : O) :=
  ∀ m, k ≤ m → m < N →
    C Ω (N+1) m (nest Ω N (m+1) y) (nest Ω N m y) x

theorem nest_lt (p : Good Ω N x) (q : Good Ω N y) (e : x < y)
    (h : Seen Ω N k y x) : nest Ω N k x < nest Ω N k y := by
  induction l : N-k using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases r : k < N
    · have b := (nest_spec L r.le p).2
      have d := (nest_spec L r.le q).2
      have u := nest_hull L p (h k le_rfl r) (Nat.lt_succ_self k)
      rw [nest_step r] at b d u
      rw [nest_step r,nest_step r]
      exact theta_lt_theta (by omega) (ih (N-(k+1)) (by omega) (k:=k+1)
        (fun m l => h m (by omega)) rfl) d u b
    rw [nest_end (not_lt.mp r),nest_end (not_lt.mp r)]
    exact e


end LogicUnity.CrossRepo.ConeWilkenUpper

#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.top_hull
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.mul_good
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.nest_spec
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.nest_hull
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.nest_lt

