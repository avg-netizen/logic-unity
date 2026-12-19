import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHull
import LogicUnity.CrossRepo.DotWilkenBridgeRelativeWallAdd

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCoverage
open Ordinal Order
open scoped Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open DotWilkenBridgeEpsilonHull hiding O
noncomputable section
set_option maxHeartbeats 850000

/-- A fitting expression lies in the genuine interval ending at the
first epsilon strictly above the named base. -/
theorem below_next {a k : O} (K : k≤a) {x : Code} (X : Fits a k x) :
    atBase a x < nextEps a := by
  induction X with
  | low M => exact (M.trans_le K).trans (lt_nextEps a)
  | mark => exact lt_nextEps a
  | cons L R _ _ IL IR =>
    exact (Wilken2021.principal_of_eps (nextEps_isEps a))
      ((isNormal_opow one_lt_omega0).strictMono IL |>.trans_eq (nextEps_isEps a)) IR

theorem fits_weaken {a k j : O} (h : k≤j) {t : Code} (T : Fits a k t) : Fits a j t := by
  induction T with
  | low T => exact .low (T.trans_le h)
  | mark => exact .mark
  | cons L R H N IL IR => exact .cons IL IR H N

theorem strip_leading_lt {x : O} (X : 0<x) :
    x-(ω:O)^log ω x<x := by
  let p : O := (ω:O)^log ω x
  have S : p+(x-p)=x := Ordinal.add_sub_cancel_of_le (opow_log_le_self _ X.ne')
  by_contra! h
  have l : p+x≤x := ((add_le_add_iff_left p).2 h).trans_eq S
  have n : ∀ n : Nat, p*(n:O)≤x := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      rw [Nat.cast_succ,show (n:O)+1=1+n by exact_mod_cast Nat.add_comm n 1,mul_add,mul_one]
      exact ((add_le_add_iff_left p).2 IH).trans l
  have w : p*ω≤x := by rw [←iSup_mul_natCast]; exact Ordinal.iSup_le n
  have lt := lt_opow_succ_log_self one_lt_omega0 x
  change x < (ω:O)^(log ω x+1) at lt
  rw [opow_add_one] at lt
  exact lt.not_ge w

theorem code_for_every_point {a : O} (A : (ω:O)^a=a) {x : O} (X : x<nextEps a) :
    ∃ k : O, 0<k ∧ k<a ∧ ∃ t : Code, Fits a k t ∧ atBase a t=x := by
  induction x using WellFoundedLT.induction with
  | ind x IH =>
    have a1 := (admissible_epsilon A).1
    rcases lt_trichotomy x a with xa | rfl | ax
    · exact ⟨x+1,(lt_add_one x).pos,Wilken2021.principal_of_eps A xa a1,
        .low x,.low (lt_add_one x),rfl⟩
    · exact ⟨1,one_pos,a1,.mark,.mark,rfl⟩
    · let e := log ω x
      let r := x-(ω:O)^e
      have xp := a1.pos.trans ax
      have p : (ω:O)^e≤x := opow_log_le_self _ xp.ne'
      have V : (ω:O)^e+r=x := Ordinal.add_sub_cancel_of_le p
      have ea : a≤e := by
        by_contra! T
        have H := ((isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt T)).trans_eq A
        exact ax.not_ge ((lt_opow_succ_log_self one_lt_omega0 x).trans_le H).le
      have el : e<x := by
        have ex := (Ordinal.right_le_opow e one_lt_omega0).trans p
        refine lt_of_le_of_ne ex ?_
        intro E
        have ee : (ω:O)^x=x := by
          rw [E] at p
          exact p.antisymm (Ordinal.right_le_opow _ one_lt_omega0)
        exact X.not_ge (nextEps_le_of_lt_eps ax ee)
      have rl : r<x := strip_leading_lt xp
      obtain ⟨k,k0,ka,l,L,Le⟩ := IH e el (el.trans X)
      obtain ⟨j,j0,ja,t,T,Tr⟩ := IH r rl (rl.trans X)
      let m := max k j
      have ma : m<a := max_lt ka ja
      have L' := fits_weaken (le_max_left k j) L
      have T' := fits_weaken (le_max_right k j) T
      have H : high l := by
        cases l with
        | low z =>
          cases L with
          | low zK => exact False.elim ((zK.trans ka).not_ge (ea.trans_eq Le.symm))
        | mark | cons => trivial
      refine ⟨m,k0.trans_le (le_max_left _ _),ma,.cons l t,.cons L' T' H ?_,?_⟩
      · intro HT
        rw [Le]
        by_contra! U
        have F : (ω:O)^(e+1)≤atBase a t :=
          ((isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt U)).trans
            (shape_high A ma.le T' HT).1
        exact (lt_opow_succ_log_self one_lt_omega0 x).not_ge ((F.trans_eq Tr).trans rl.le)
      · change (ω:O)^atBase a l+atBase a t=x
        rw [Le,Tr,V]

theorem bounded_support_for_finite_set {a : O} (A : (ω:O)^a=a) (F : Finset O)
    (D : ∀ x∈F,x<nextEps a) :
    ∃ k : O, 0<k ∧ k<a ∧ ∀ x∈F, ∃ t : Code, Fits a k t ∧ atBase a t=x := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,one_pos,(admissible_epsilon A).1,by simp⟩
  | @insert x F _ IH =>
    obtain ⟨j,j0,ja,T⟩ := IH fun y hy => D y (Finset.mem_insert_of_mem hy)
    obtain ⟨k,k0,ka,t,T',V⟩ := code_for_every_point A (D x (Finset.mem_insert_self _ _))
    refine ⟨max j k,j0.trans_le (le_max_left _ _),max_lt ja ka,?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | M
    · exact ⟨t,fits_weaken (le_max_right _ _) T',V⟩
    · obtain ⟨s,S,W⟩ := T y M
      exact ⟨s,fits_weaken (le_max_left _ _) S,W⟩

#print axioms code_for_every_point
#print axioms bounded_support_for_finite_set
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCoverage
