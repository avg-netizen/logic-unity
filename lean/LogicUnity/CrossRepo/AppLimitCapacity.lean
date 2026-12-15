import LogicUnity.CrossRepo.RawTransientClosure

/-! A single parent cap is not enough to witness the whole E family
on a natural-number carrier, even if witnesses can be reselected for
each child. The obstruction is the literal exponential row count. -/
namespace LogicUnity.CrossRepo.AppLimitCapacity

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder RawTransientClosure
open Ordinal Order
open scoped Ordinal

theorem exact_limit_child_size {P : Pat} (v : Valid P) (lim : Raw.case P=.limit) :
    ∃ a b : ℕ, 3≤a ∧ 0<b ∧ a+b=P.length ∧
      ∀ j, ∃ Q, rawStep P j=some Q ∧ Q.length+1=a+b*2^(j+1) := by
  obtain ⟨Y,a,rfl,a3,aY⟩ := limit_node v lim
  let b := Y.length-(a-1)
  refine ⟨a,b,a3,by dsimp [b];omega,by simp [b];omega,?_⟩
  intro j
  refine ⟨_,node_step v a3 aY j,?_⟩
  simp only [List.length_append,List.length_take,copies_len,List.length_drop,←show b=Y.length-(a-1) from rfl]
  omega

/-- The failure is independent of which row words or pin chart are
chosen for the child, and does not invoke the fuel proof. -/
theorem no_finite_cap_uniform_limit {P : Pat} (v : Valid P) (lim : Raw.case P=.limit)
    (N : ℕ) :
    ∃ j Q, rawStep P j=some Q ∧
      ∀ (θ : ℕ → ℕ), StrictMono θ → N < θ (Q.length+1) := by
  obtain ⟨a,b,_,bp,_,each⟩ := exact_limit_child_size v lim
  obtain ⟨Q,call,len⟩ := each N
  have big : N<2^(N+1) := (Nat.lt_two_pow_self (n:=N+1)).trans_le' (Nat.le_succ _)
  have le : 2^(N+1)≤Q.length+1 := by
    rw [len]
    exact (Nat.le_mul_of_pos_left _ bp).trans (Nat.le_add_left ..)
  refine ⟨N,Q,call,fun θ inc => (big.trans_le le).trans_le ?_⟩
  have part (n : ℕ) : n≤θ n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (inc (Nat.lt_succ_self n)))
  exact part _

private theorem ordinal_spacing (θ : ℕ → Ordinal.{0}) (inc : StrictMono θ) (i : ℕ)
    (d : ℕ) : θ i + (d : Ordinal) ≤ θ (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,←add_assoc]
    exact (add_le_add_left ih 1).trans (add_one_le_iff.mpr
      (inc (Nat.add_lt_add_left (Nat.lt_succ_self d) i)))

/-- With a common pin at position i, a cap for all raw E children
must leave an entire omega interval beyond that pin. -/
theorem uniform_ordinal_cap_gap {P : Pat} (v : Valid P) (lim : Raw.case P=.limit)
    (i : ℕ) (γ cap : Ordinal.{0})
    (fit : ∀ j, ∃ (Q : Pat) (θ : ℕ → Ordinal.{0}), rawStep P j=some Q ∧
      StrictMono θ ∧ θ i=γ ∧ θ (Q.length+1)≤cap) :
    γ+ω≤cap := by
  obtain ⟨a,b,_,bp,_,each⟩ := exact_limit_child_size v lim
  have all (d : ℕ) : γ+(d : Ordinal)≤cap := by
    obtain ⟨Q,call,len⟩ := each (i+d)
    obtain ⟨R,θ,run,inc,anchor,top⟩ := fit (i+d)
    have eq := Option.some.inj (run.symm.trans call)
    subst R
    have width : i+d≤Q.length+1 := by
      have big : i+d<2^(i+d+1) :=
        (Nat.lt_two_pow_self (n:=i+d+1)).trans_le' (Nat.le_succ _)
      rw [len]
      exact big.le.trans ((Nat.le_mul_of_pos_left _ bp).trans (Nat.le_add_left ..))
    rw [←anchor]
    exact (ordinal_spacing θ inc i d).trans ((inc.monotone width).trans top)
  by_contra! h
  have eq := Ordinal.add_sub_cancel_of_le (show γ≤cap by simpa using all 0)
  have hsub : cap-γ<ω := (add_lt_add_iff_left γ).mp (eq.symm ▸ h)
  obtain ⟨d,ed⟩ := Ordinal.lt_omega0.mp hsub
  have h' := all (d+1)
  rw [Nat.cast_succ,←ed,←add_assoc,eq] at h'
  exact (lt_add_one cap).not_ge h'

#print axioms exact_limit_child_size
#print axioms no_finite_cap_uniform_limit
#print axioms uniform_ordinal_cap_gap
end LogicUnity.CrossRepo.AppLimitCapacity
