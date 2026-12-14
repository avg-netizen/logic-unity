import LogicUnity.CrossRepo.DepthOmega

/-!
The ordinal value of the foreign Items atom and of its contextual finite
depths. These are semantic theorems about the existing ordinal operators;
literal rank theorems must separately supply the contextual compiler.
-/
namespace LogicUnity.CrossRepo.ForeignItemValue

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo DepthHierarchy
open scoped Ordinal

/-- The supremum over all finite operator depths, at a fixed input. -/
noncomputable def supB (g : Op) (s : O) : O := ⨆ d : ℕ, B d g s

theorem B_lt_supB {g : Op} (hg : Exp g) (s : O) (d : ℕ) :
    B d g s < supB g s :=
  (strict_B hg s (Nat.lt_succ_self d)).trans_le
    (Ordinal.le_iSup (fun n : ℕ => B n g s) (d+1))

theorem supB_dyadic {g : Op} (hg : Exp g) (s : O) :
    (⨆ m : ℕ, B (2^(m+1)) g s) = supB g s := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n : ℕ => B n g s) _
  · apply Ordinal.iSup_le
    intro n
    have le : n ≤ 2^(n+1) := by have h := Nat.lt_two_pow_self (n:=n+1); omega
    exact ((strict_B hg s).monotone le).trans
      (Ordinal.le_iSup (fun m : ℕ => B (2^(m+1)) g s) n)

theorem dyadic_approaches {g : Op} (hg : Exp g) (s : O) :
    Approaches (fun m : ℕ => B (2^m) g s) (supB g s) :=
  ⟨fun m => B_lt_supB hg s (2^m),supB_dyadic hg s⟩

/-- Strip the two outer exponentials from the original root-level
calibration. The item value itself is already the small Veblen ordinal. -/
theorem supB_zero : supB (action 0) 0 = smallVeblenOrdinal := by
  have nf := (isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)
  apply nf.strictMono.injective
  change (ω:O)^((ω:O)^(supB (action 0) 0)) = ω^ω^smallVeblenOrdinal
  rw [supB,(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
    (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
  change candidate = ω^ω^smallVeblenOrdinal
  rw [←candidate_eq_smallVeblenOrdinal,candidate_epsilon,candidate_epsilon]

/-- The literal foreign atom has these item children after its four
transient calls and a positive dyadic expansion. -/
theorem atom_approaches :
    Approaches (fun m : ℕ => B (2^m) (action 0) 0) smallVeblenOrdinal := by
  rw [←supB_zero]
  exact dyadic_approaches (calibrates 0).expansive 0

/-- A fixed point of a later finite depth is fixed by every earlier one. -/
theorem finite_fixed_down {f g : Op} (c : Calibrates f g) {a b : ℕ}
    (h : a ≤ b) {z : O} (fixed : Sd b f z = z) : Sd a f z = z := by
  induction b generalizing a with
  | zero =>
    have e : a=0 := by omega
    subst a
    exact fixed
  | succ b ih =>
    rcases h.lt_or_eq with lt | rfl
    · change Sx (Sd b) f z = z at fixed
      have joint := (Sx_fixed_iff (good_all b) c z).mp fixed
      have base : f z=z := by simpa only [Lv_zero] using joint.2 0 joint.1
      have eps := c.epsilon z base
      have one : (1:O)<z :=
        (one_lt_opow.mpr ⟨one_lt_omega0,joint.1.ne'⟩).trans_eq eps
      have down := joint.2 1 one
      rw [show (1:O)=0+1 from (zero_add 1).symm,Lv_succ,Lv_zero] at down
      exact ih (by omega) down
    · exact fixed

/-- Two further action depths already produce a fixed point of this
finite depth, at every input and over every calibrated base. -/
theorem B_two_fixed {f g : Op} (c : Calibrates f g) (d : ℕ) (s : O) :
    Sd d f (B (d+2) g s) = B (d+2) g s := by
  have one : (1:O)<ω^ω^s :=
    one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos s omega0_pos).ne'⟩
  have h := (B_next d c s).1.2 1 one
  rwa [show (1:O)=0+1 from (zero_add 1).symm,Lv_succ,Lv_zero] at h

theorem supB_expansive {g : Op} (hg : Exp g) : Exp (supB g) := by
  intro s
  exact (hg s).trans ((raises_B 0 g hg s).trans_le
    (Ordinal.le_iSup (fun d : ℕ => B d g s) 0))

theorem supB_fixed {f g : Op} (c : Calibrates f g) (s : O) (d : ℕ) :
    Sd d f (supB g s) = supB g s := by
  have nf := ((good_all d).cal c).normal
  apply le_antisymm _ nf.strictMono.le_apply
  rw [supB,nf.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  let k := max n d
  have bound : B n g s ≤ B (k+2) g s :=
    (strict_B c.expansive s).monotone (by dsimp [k]; omega)
  have fixed : Sd d f (B (k+2) g s) = B (k+2) g s :=
    finite_fixed_down c (le_max_right n d) (B_two_fixed c k s)
  exact (nf.monotone bound).trans
    (fixed.le.trans (Ordinal.le_iSup (fun j : ℕ => B j g s) (k+2)))

/-- The action supremum is the next common fixed point of all finite
depths. It is a next-range operation, not a normal enumerating function. -/
theorem supB_least_common {f g : Op} (c : Calibrates f g) (s : O) :
    IsLeast {z : O | s < z ∧ ∀ d : ℕ, Sd d f z = z} (supB g s) := by
  refine ⟨⟨supB_expansive c.expansive s,supB_fixed c s⟩,?_⟩
  rintro z ⟨above,fixed⟩
  apply Ordinal.iSup_le
  intro n
  have cn := (good_all n).cal c
  have step : B (n+1) g s ≤ Hier (B (n+1) g) 1 s := by
    have h := Hier_idx_mono cn.expansive s (zero_le : (0:O)≤1)
    rwa [Hier_zero] at h
  exact ((strict_B c.expansive s).monotone (Nat.le_succ n)).trans
    (step.trans ((cn.nextFixed s).2 ⟨above,fixed n⟩))

theorem range_omega_iff {f g : Op} (c : Calibrates f g) (z : O) :
    z ∈ Set.range (D ω f) ↔ ∀ d : ℕ, Sd d f z = z := by
  rw [range_limit isSuccLimit_omega0 c]
  constructor
  · intro h d
    simpa only [D_nat] using h d (natCast_lt_omega0 d)
  · intro h a ha
    obtain ⟨d,rfl⟩ := lt_omega0.mp ha
    simpa only [D_nat] using h d

theorem supB_nextRange {f g : Op} (c : Calibrates f g) :
    NextRange (D ω f) (supB g) := by
  intro s
  have h := supB_least_common c s
  refine ⟨⟨h.1.1,(range_omega_iff c _).mpr h.1.2⟩,?_⟩
  rintro z ⟨above,range⟩
  exact h.2 ⟨above,(range_omega_iff c z).mp range⟩

theorem supB_mono {f g : Op} (c : Calibrates f g) : Monotone (supB g) := by
  intro a b ab
  have h := (supB_nextRange c) b
  exact ((supB_nextRange c) a).2 ⟨ab.trans_lt h.1.1,h.1.2⟩

theorem supB_epsilon {f g : Op} (c : Calibrates f g) (s : O) :
    ω^(supB g s) = supB g s :=
  ((good_all 0).cal c).epsilon _ (supB_fixed c s 0)

/-- The two surrounding ordinary nodes disappear at the supremum,
because the resulting value is an epsilon number. -/
theorem wrapped_dyadic_approaches {f g : Op} (c : Calibrates f g) (s : O) :
    Approaches (fun m : ℕ => ω^ω^(B (2^m) g s)) (supB g s) := by
  have nf := (isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)
  have h := (dyadic_approaches c.expansive s).map nf
  simpa only [Function.comp_apply,supB_epsilon c s] using h

theorem supB_below_first {f g : Op} (c : Calibrates f g) {s : O}
    (h : s < D ω f 0) : supB g s = D ω f 0 := by
  have next := (supB_nextRange c) s
  apply le_antisymm (next.2 ⟨h,⟨0,rfl⟩⟩)
  obtain ⟨b,hb⟩ := next.1.2
  exact (((good_depth ω).cal c).normal.monotone zero_le).trans_eq hb

theorem supB_at_range {f g : Op} (c : Calibrates f g) (a : O) :
    supB g (D ω f a) = D ω f (a+1) :=
  range_step ((good_depth ω).cal c).normal (supB_nextRange c) a

/-- The first contextual nonlinear target has precisely the next
depth-omega range value, if the literal compiler supplies the B-family. -/
theorem supB_svo :
    supB (action 0) smallVeblenOrdinal = D ω (scale 0) 1 := by
  rw [←depth_omega_zero]
  simpa only [zero_add] using supB_at_range (calibrates 0) 0

theorem supB_iterate_range {f g : Op} (c : Calibrates f g) (a : O) (n : ℕ) :
    ((supB g)^[n]) (D ω f a) = D ω f (a+(n:O)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,supB_at_range c,Nat.cast_succ,add_assoc]

/-- Countably many next-range steps reach the range at a+omega.
They do not by themselves implement the derivative of that range. -/
theorem supB_iterate_limit {f g : Op} (c : Calibrates f g) (a : O) :
    (⨆ n : ℕ, ((supB g)^[n]) (D ω f a)) = D ω f (a+ω) := by
  calc
    (⨆ n : ℕ, ((supB g)^[n]) (D ω f a)) =
        ⨆ n : ℕ, D ω f (a+(n:O)) := by simp only [supB_iterate_range c]
    _ = D ω f (⨆ n : ℕ, a+(n:O)) :=
      (((good_depth ω).cal c).normal.map_iSup Ordinal.bddAbove_of_small).symm
    _ = D ω f (a+ω) := by rw [←Ordinal.add_iSup,Ordinal.iSup_natCast]

theorem supB_not_normal : ¬IsNormal (supB (action 0)) := by
  have pos : 0 < smallVeblenOrdinal := by
    rw [←depth_omega_zero]
    exact ((good_depth ω).cal (calibrates 0)).positive
  have eps : ω^smallVeblenOrdinal=smallVeblenOrdinal := by
    rw [←candidate_eq_smallVeblenOrdinal]
    exact candidate_epsilon
  have one : (1:O)<smallVeblenOrdinal :=
    (one_lt_opow.mpr ⟨one_lt_omega0,pos.ne'⟩).trans_eq eps
  have same : supB (action 0) 1=smallVeblenOrdinal := by
    rw [←depth_omega_zero] at one ⊢
    exact supB_below_first (calibrates 0) one
  intro nf
  have lt := nf.strictMono (zero_lt_one : (0:O)<1)
  rw [supB_zero,same] at lt
  exact (lt_irrefl _ lt)

#print axioms atom_approaches
#print axioms supB_least_common
#print axioms supB_svo
#print axioms supB_iterate_limit
#print axioms supB_not_normal
end LogicUnity.CrossRepo.ForeignItemValue
