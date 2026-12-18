import LogicUnity.CrossRepo.DotConeCompactRankPrefix
import LogicUnity.CrossRepo.O9Gain2Exact

namespace LogicUnity.CrossRepo.DotConeCompactRank
open Ordinal Order
open DotConeForest (Term Items Roots Top)
open DotConeOwnerComposition (Tree Config Ready Value OfForm)
private abbrev O := Ordinal.{0}
noncomputable abbrev mass := O9Gain2.mass

theorem mass_normal : IsNormal (mass : O→O) :=
  (isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)

theorem mass_pos (x : O) : 0 < mass x := opow_pos _ omega0_pos

theorem mass_zero : mass (0 : O) = ω := by simp [O9Gain2.mass]

theorem mass_succ (x : O) : mass (x+1) = (mass x)^ω := by
  simp only [O9Gain2.mass,opow_add_one,opow_mul]

theorem omega_pos_nat : (⨆ n : ℕ, ((n+1 : ℕ):O)) = ω := by
  apply le_antisymm (Ordinal.iSup_le fun n=>(natCast_lt_omega0 (n+1)).le)
  rw [←Ordinal.iSup_natCast]
  exact Ordinal.iSup_le fun n=>(by
    have e : (n:O) ≤ ((n+1:ℕ):O) := by exact_mod_cast (Nat.le_succ n)
    exact e.trans (Ordinal.le_iSup (fun n : ℕ=>((n+1:ℕ):O)) n))

theorem omega_dyadic : (⨆ n : ℕ, ((2^(n+1):ℕ):O)) = ω := by
  apply le_antisymm (Ordinal.iSup_le fun n=>(natCast_lt_omega0 (2^(n+1))).le)
  rw [←Ordinal.iSup_natCast]
  apply Ordinal.iSup_le
  intro n
  have h : n≤2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1); omega
  have e : (n:O) ≤ ((2^(n+1):ℕ):O) := by exact_mod_cast h
  exact e.trans (Ordinal.le_iSup (fun n : ℕ=>((2^(n+1):ℕ):O)) n)

theorem sup_mul (β : O) (f : ℕ→O) :
    (⨆ n, β*f n) = β*(⨆ n,f n) := by
  by_cases h : β=0
  · subst β
    simp
  · exact (normal_iSup _ (isNormal_mul_right (zero_lt_iff.mpr h)) f).symm

theorem sup_copies (β : O) :
    (⨆ n : ℕ, β*((2^(n+1):ℕ):O)) = β*mass 0 := by
  rw [sup_mul,omega_dyadic,mass_zero]

theorem sup_stacks (β x : O) :
    (⨆ n : ℕ, β*(mass x)^(2^(n+1):ℕ)) = β*mass (x+1) := by
  simp_rw [←opow_natCast]
  rw [sup_mul,mass_succ,←normal_iSup _ (isNormal_opow (by
    have h := mass_normal.monotone (show 0≤x by exact zero_le)
    rw [mass_zero] at h
    exact one_lt_omega0.trans_le h)),omega_dyadic]

noncomputable def height : Tree [] → O
  | .z => 0
  | .s t => height t+1
  | .lim t => ⨆ n, height (t (n+1))
  | .ask i _ => Fin.elim0 i

theorem copies_ok {k : Kids} (K : k.Ok Top 0) (n : ℕ) :
    (Term.rep (fun x : Roots=>.node x k) n .nil).Ok Top 0 := by
  induction n with
  | zero => trivial
  | succ n ih => rw [Term.rep_succ]; exact ⟨ih,K⟩

theorem copies_rank {k : Kids} {β : O} (K : k.Ok Top 0) (H : RankAppend (box k) β)
    (n : ℕ) : RankAppend (Term.rep (fun x : Roots=>.node x k) n .nil) (β*(n:O)) := by
  induction n with
  | zero => simpa [Term.rep_zero] using RankAppend.nil
  | succ n ih =>
    rw [Term.rep_succ,Nat.cast_succ,mul_add_one]
    exact RankAppend.node (copies_ok K n) ih H

theorem stack_ok {i : Items} {k : Kids} (I : i.Ok Top 0) (K : k.Ok Top 0) (n : ℕ) :
    (Term.rep (fun x : Kids=>.node x i) n k).Ok Top 0 := by
  induction n with
  | zero => exact K
  | succ n ih => rw [Term.rep_succ]; exact ⟨ih,I⟩

theorem stack_rank {i : Items} {x : O}
    (A : ∀ (k : Kids) (β : O), k.Ok Top 0 → RankAppend (box k) β →
      RankAppend (box (.node k i)) (β*mass x))
    {k : Kids} {β : O} (I : i.Ok Top 0) (K : k.Ok Top 0)
    (H : RankAppend (box k) β) (n : ℕ) :
    RankAppend (box (Term.rep (fun y : Kids=>.node y i) n k)) (β*(mass x)^n) := by
  induction n with
  | zero => simpa [Term.rep_zero] using H
  | succ n ih => rw [Term.rep_succ,pow_succ,←mul_assoc]; exact A _ _ (stack_ok I K n) ih

theorem value_mass {G : Config []} {q t} (P : Value G (OfForm none) q t) :
    q.Ok Top 0 → ∀ (k : Kids) (β : O), k.Ok Top 0 → RankAppend (box k) β →
      RankAppend (box (.node k q)) (β*mass (height t)) := by
  induction P with
  | nil =>
    intro _ k β K B
    rw [height,←sup_copies]
    exact RankAppend.lim (.nodeLeaf (.nil : Roots) k) fun n=>copies_rank K B (2^(n+1))
  | @leaf i t _ ih =>
    intro I k β K B
    rw [height,←sup_stacks]
    exact RankAppend.lim (.node (.nodeLeaf k i)) fun n=>stack_rank (ih I.1) I.1 K B (2^(n+1))
  | lim L _ ih =>
    intro Q k β K B
    rw [height,normal_iSup _ mass_normal,←sup_mul]
    exact RankAppend.lim (.node (.node L)) fun n=> ih (n+1) (L.ok Q (n+1)) k β K B
  | @mv q a t M _ ih =>
    intro Q k β K B
    let s : DotConeOwnerComposition.Stack G := ⟨[],rfl,fun i=>Fin.elim0 i⟩
    have m := M s none rfl
    have m' : Term.Move [] none q a := m
    exact RankAppend.move (.node (.node m')) ⟨trivial,K,Q⟩
      (ih (m'.ok ((DotConeForest.Ctx.root.node).node) Q) k β K B)
  | @ask q i a f _ _ _ =>
    exact Fin.elim0 i

#print axioms value_mass
end LogicUnity.CrossRepo.DotConeCompactRank
