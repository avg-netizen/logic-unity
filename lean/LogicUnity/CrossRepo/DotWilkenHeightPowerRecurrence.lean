import LogicUnity.CrossRepo.DotWilkenHeightTerminalRank

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_le admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnKappaIndex (IsLh Min1)

theorem powerRoot_succ {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (h : (ω:O)^(η+1)<muVal rows α) :
    powerRootRank rows α (η+1)=powerRootRank rows α η+Ordinal.lift.{1} α := by
  have ⟨a1,ai⟩ := admissible_epsilon ep
  have a0 := zero_lt_one.trans a1
  have nt := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one η)).trans h
  let b := powerCap rows α η
  obtain ⟨M,E⟩ := nonterminal_relative_component_exact hR aa ep nt
    (powerCap_pos hR aa ep nt) (powerCap_image hR aa ep nt)
  obtain ⟨Je,Jm⟩ := relativeIndex_after_wall ai M E (powerCap_closed hR aa ep nt) a0 le_rfl
  have root : relRoot α (b+α)=b+α := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun lt=>Jm _ lt (relRoot_reaches _ _))
  unfold powerRootRank
  rw [powerCap_succ hR aa ep h]
  change relativeIndex α (relRoot α (b+α))=_
  rw [root,Je]

theorem powerRoot_finite_tail {rows : Rows} (hR : presents (·≤2) false rows)
    {α η : O} (aa : α<A) (ep : (ω:O)^α=α) (n : ℕ)
    (h : (ω:O)^(η+(n:O))<muVal rows α) :
    powerRootRank rows α (η+(n:O))=powerRootRank rows α η+Ordinal.lift.{1} (α*(n:O)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have nn : η+((n+1:ℕ):O)=(η+(n:O))+1 := by rw [Nat.cast_succ,add_assoc]
    rw [nn] at h ⊢
    have hn := ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (lt_add_one (η+(n:O)))).trans h
    rw [powerRoot_succ hR aa ep h,ih hn,add_assoc,←Ordinal.lift_add,←mul_add_one,Nat.cast_succ]

/-- Both alternatives in Carlson II, Theorem 4.4(1), for a nonzero
limit part. The Boolean distinction depends on the last point of an
actual relative row-one component at that limit part. -/
theorem powerRoot_limit_finite_tail {rows : Rows} (hR : presents (·≤2) false rows)
    {α ζ : O} (aa : α<A) (ep : (ω:O)^α=α) (lim : Order.IsSuccLimit ζ)
    (n : ℕ) (h : (ω:O)^(ζ+(n:O))<muVal rows α) :
    let c := limitPowerCut rows α ζ
    ∃ e, IsLh (rel1 α) c e ∧
      ((∃ j, e=α*(j+1)) → powerRootRank rows α (ζ+(n:O))=Ordinal.lift.{1} (α*(ζ+(n:O)))) ∧
      ((¬∃ j, e=α*(j+1)) → powerRootRank rows α (ζ+(n:O))=Ordinal.lift.{1} (α*(ζ+(n:O)+1))) := by
  let c := limitPowerCut rows α ζ
  have hl : (ω:O)^ζ<muVal rows α :=
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
      (show ζ≤ζ+(n:O) from le_self_add)).trans_lt h
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  have ⟨_,_,C⟩ := limitPowerCut_roots_cofinal hR aa ep lim hl.le
  have root : relRoot α c=c := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun lt=>C _ lt (relRoot_reaches _ _))
  have I := limitPowerCut_index hR aa ep lim hl.le fun γ g =>
    native_power_root_sandwich hR aa ep
      (((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 g).trans hl)
  obtain ⟨e,ce,R,W,inGrid,outGrid⟩ := native_power_limit_cap hR aa ep lim hl
  change IsLh (rel1 α) (relRoot α c) e at R
  rw [root] at R
  refine ⟨e,R,?_,?_⟩
  · intro grid
    rw [powerRoot_finite_tail hR aa ep n h]
    have r : powerRootRank rows α ζ=Ordinal.lift.{1} (α*ζ) := by
      unfold powerRootRank
      rw [inGrid grid,←relRoot_eq_of_first a0 R.1,root,I]
    rw [r,←Ordinal.lift_add,←mul_add]
  · intro grid
    rw [powerRoot_finite_tail hR aa ep n h]
    obtain ⟨Je,Jm⟩ := relativeIndex_after_wall (admissible_epsilon ep).2 C R W a0 le_rfl
    have rootE : relRoot α (e+α)=e+α := by
      apply le_antisymm (rel1_le (relRoot_reaches _ _))
      exact not_lt.mp (fun lt=>Jm _ lt (relRoot_reaches _ _))
    have r : powerRootRank rows α ζ=Ordinal.lift.{1} (α*ζ)+Ordinal.lift.{1} α := by
      unfold powerRootRank
      rw [outGrid grid,rootE,Je,I]
    have fin : 1+(n:O)=(n:O)+1 := by
      rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_add,Nat.add_comm 1 n]
    rw [r,add_assoc,←Ordinal.lift_add,
      show α+α*(n:O)=α*(1+(n:O)) by rw [mul_add,mul_one],
      fin,←Ordinal.lift_add,←mul_add,←add_assoc]

#print axioms powerRoot_limit_finite_tail
end LogicUnity.CrossRepo.DotWilkenHeight
