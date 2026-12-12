import LogicUnity.CrossRepo.ZetaBand

/-! Isolated fixed points of the epsilon enumeration have exact triple caps. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

def IsolatedZeta (a : O) : Prop := ∃ b : O, nextZeta b=a

theorem IsolatedZeta.exact {a : O} {R : Rows} (iso : IsolatedZeta a)
    (hR : presents (· ≤ 1) true R) : RowOneExactCap R a (a+a+a) := by
  obtain ⟨b,rfl⟩ := iso
  have Z := nextZeta_least b
  have hit := epsilon_fixed_index_reaches_triple hR Z.1.2
  have le : nextZeta b ≤ nextZeta b + nextZeta b + nextZeta b := le_self_add.trans le_self_add
  refine ⟨le,fun y hy => ⟨fun reach => ?_,fun ub => rowOne_between hR le_rfl hy ub hit⟩⟩
  by_contra! lt
  have step := rowOne_between hR le_rfl (le.trans (Order.le_succ _)) (succ_le_of_lt lt) reach
  obtain ⟨d,da,bd,pos,hd⟩ := rowOne_scale_shortening hR le_rfl (.sum (.sum .base .base) .base)
    (l:=0) (zero_le.trans_lt Z.1.1) (by simpa only [AddScale.value,add_zero] using step) b Z.1.1
  exact da.not_ge (Z.2 ⟨bd,epsilon_triple_necessary hR le_rfl pos
    (by simpa only [AddScale.value,add_zero] using hd)⟩)

noncomputable def zetaLimit (x : O) := ⨆ n : ℕ, nextZeta^[n] x

theorem nextZeta_lt_zetaLimit (x : O) : nextZeta x < zetaLimit x :=
  (nextZeta_least (nextZeta x)).1.1.trans_le (Ordinal.le_iSup (fun n : ℕ => nextZeta^[n] x) 2)

/-- The first nonisolated fixed point is reached after ω strict steps. -/
theorem zetaLimit_least (x : O) :
    IsLeast {a : O | x<a ∧ ε_ a=a ∧ ¬IsolatedZeta a} (zetaLimit x) := by
  have step (n : ℕ) : nextZeta (nextZeta^[n] x) < zetaLimit x := by
    refine (nextZeta_least (nextZeta (nextZeta^[n] x))).1.1.trans_le ?_
    rw [← Function.iterate_succ_apply' nextZeta n x,← Function.iterate_succ_apply' nextZeta n.succ x]
    exact Ordinal.le_iSup (fun m : ℕ => nextZeta^[m] x) _
  refine ⟨⟨(nextZeta_least x).1.1.trans (nextZeta_lt_zetaLimit x),?_,?_⟩,?_⟩
  · refine le_antisymm ?_ (right_le_veblen 1 _)
    change veblen 1 (⨆ n : ℕ, nextZeta^[n] x) ≤ zetaLimit x
    rw [(isNormal_veblen 1).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have h := (nextZeta_least (nextZeta^[n] x)).1
    exact (((isNormal_veblen 1).strictMono h.1).trans_eq h.2).le.trans (step n).le
  · rintro ⟨b,eq⟩
    have lt := (nextZeta_least b).1.1.trans_eq eq
    obtain ⟨n,bn⟩ := Ordinal.lt_iSup_iff.mp lt
    have h := (nextZeta_least (nextZeta^[n] x)).1
    exact (step n).not_ge (eq.symm.trans_le ((nextZeta_least b).2 ⟨bn.trans h.1,h.2⟩))
  rintro a ⟨xa,ae,ha⟩
  apply Ordinal.iSup_le
  intro n
  suffices nextZeta^[n] x < a from this.le
  induction n with
  | zero => exact xa
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact lt_of_le_of_ne ((nextZeta_least _).2 ⟨ih,ae⟩) (fun eq => ha ⟨_,eq⟩)

theorem zetaLimit_lt_of_levels {R : Rows} (hR : presents (· ≤ 1) true R) {x y : O}
    (Y : y ∈ allEpsLevels R) (xy : x<y) : zetaLimit x < y := by
  obtain ⟨d,dy,xd,D⟩ := level_succ_cofinal hR (Y 3) x xy
  refine ((zetaLimit_least x).2 ⟨xd,level_one_fixed_index hR
    (level_antitone R (by decide : 1 ≤ 2) D),?_⟩).trans_lt dy
  rintro ⟨b,eq⟩
  obtain ⟨c,cd,bc,C⟩ := level_succ_cofinal hR D b ((nextZeta_least b).1.1.trans_eq eq)
  exact cd.not_ge (eq.symm.trans_le ((nextZeta_least b).2 ⟨bc,level_one_fixed_index hR C⟩))

end LogicUnity.CrossRepo
