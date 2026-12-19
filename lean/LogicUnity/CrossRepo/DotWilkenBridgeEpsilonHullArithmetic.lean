import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHull

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullArithmetic
open Ordinal Order DotWilkenBridgeEpsilonHull
open scoped Ordinal
noncomputable section
set_option maxHeartbeats 850000

structure Setup (a b k : O) : Prop where
  A : (ω:O)^a=a
  B : (ω:O)^b=b
  K : (ω:O)^k=k
  KA : k≤a
  KB : k≤b

theorem Setup.k0 {a b k : O} (S : Setup a b k) : 0<k := by
  rw [←S.K]; exact opow_pos _ omega0_pos

def Linked (a b k x y : O) : Prop :=
  ∃ t, Fits a k t ∧ atBase a t=x ∧ atBase b t=y

theorem linked_compare {a b k x x' y y' : O} (S : Setup a b k)
    (X : Linked a b k x x') (Y : Linked a b k y y') :
    (x<y ↔ x'<y') := by
  obtain ⟨t,T,rfl,rfl⟩ := X
  obtain ⟨u,U,rfl,rfl⟩ := Y
  exact compare_at_both S.A S.B S.k0 S.KA S.KB T U (moves S.A S.B S.k0 S.KA S.KB T)
    (moves S.A S.B S.k0 S.KA S.KB U)

theorem linked_eq {a b k x x' y y' : O} (S : Setup a b k)
    (X : Linked a b k x x') (Y : Linked a b k y y') :
    (x=y ↔ x'=y') := by
  rw [eq_iff_le_not_lt,eq_iff_le_not_lt,←not_lt,←not_lt,linked_compare S X Y,linked_compare S Y X]

theorem linked_const {a b k x : O} (L : x<k) : Linked a b k x x :=
  ⟨.low x,.low L,rfl,rfl⟩

theorem linked_mark {a b k : O} : Linked a b k a b :=
  ⟨.mark,.mark,rfl,rfl⟩

theorem linked_opow {a b k x x' : O} (S : Setup a b k) (X : Linked a b k x x') :
    Linked a b k ((ω:O)^x) ((ω:O)^x') := by
  obtain ⟨t,T,rfl,rfl⟩ := X
  by_cases H : high t
  · exact ⟨.cons t (.low 0),.cons T (.low S.k0) H (by simp [high]),
      by simp [atBase],by simp [atBase]⟩
  · cases t with
    | low c =>
      cases T with
      | low L =>
        apply linked_const
        exact ((isNormal_opow one_lt_omega0).strictMono L).trans_eq S.K
    | mark | cons => exact False.elim (H trivial)

private def tailWeight : Code → Nat
  | .low _ => 0
  | .mark => 1
  | .cons _ r => tailWeight r + 1

private theorem tailWeight_lt {x : Code} (H : high x) : tailWeight (tail x)<tailWeight x := by
  cases x with
  | low _ => exact False.elim H
  | mark => decide
  | cons l r => exact Nat.lt_succ_self _

private theorem head_high {a k : O} {t : Code} (T : Fits a k t) (H : high t) : high (head t) := by
  cases T with
  | low _ => exact False.elim H
  | mark => trivial
  | cons _ _ HL _ => exact HL

private theorem tail_head_bound {a k : O} {t : Code} (T : Fits a k t) (H : high (tail t)) :
    atBase a (head (tail t))≤atBase a (head t) := by
  cases T with
  | low _ | mark => exact False.elim H
  | cons _ _ _ Q => exact Q H

private theorem absorb_lt_head {a x : O} (E : (ω:O)^a=a) {t : Code} (H : high t)
    (L : x<(ω:O)^atBase a (head t)) : x+atBase a t=atBase a t := by
  rw [high_sum E H,←add_assoc,(isPrincipal_add_omega0_opow _).add_eq_right L]

theorem linked_add {a b k x x' y y' : O} (S : Setup a b k)
    (X : Linked a b k x x') (Y : Linked a b k y y') :
    Linked a b k (x+y) (x'+y') := by
  obtain ⟨t,T,rfl,rfl⟩ := X
  obtain ⟨u,U,rfl,rfl⟩ := Y
  suffices F : ∀ n : Nat, ∀ t u : Code, tailWeight t=n → Fits a k t → Fits a k u →
      ∃ v, Fits a k v ∧ atBase a v=atBase a t+atBase a u ∧
        atBase b v=atBase b t+atBase b u ∧
        (high v → (high t ∧ atBase a (head v)≤atBase a (head t)) ∨
                    (high u ∧ atBase a (head v)≤atBase a (head u))) by
    obtain ⟨v,V,Av,Bv,_⟩ := F _ t u rfl T U
    exact ⟨v,V,Av,Bv⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    intro t u Eq T U
    have Tb := moves S.A S.B S.k0 S.KA S.KB T
    have Ub := moves S.A S.B S.k0 S.KA S.KB U
    by_cases HT : high t
    · by_cases Jump : high u ∧ atBase a (head t)<atBase a (head u)
      · obtain ⟨HU,L⟩ := Jump
        have J := (compare_at_both S.A S.B S.k0 S.KA S.KB
          (head_fits T) (head_fits U) (head_fits Tb) (head_fits Ub)).1 L
        refine ⟨u,U,?_,?_,fun _=>Or.inr ⟨HU,le_rfl⟩⟩
        · exact (absorb_lt_head S.A HU ((shape_high S.A S.KA T HT).2.trans_le
            ((isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt L)))).symm
        · exact (absorb_lt_head S.B HU ((shape_high S.B S.KB Tb HT).2.trans_le
            ((isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt J)))).symm
      · have D : tailWeight (tail t)<n := (tailWeight_lt HT).trans_eq Eq
        obtain ⟨v,V,AV,BV,H⟩ := IH _ D (tail t) u rfl (tail_fits T S.k0) U
        have Hb : high v → atBase a (head v)≤atBase a (head t) := by
          intro hv
          rcases H hv with ⟨P,L⟩|⟨P,L⟩
          · exact L.trans (tail_head_bound T P)
          · exact L.trans (le_of_not_gt (fun q=>Jump ⟨P,q⟩))
        refine ⟨.cons (head t) v,.cons (head_fits T) V (head_high T HT) Hb,?_,?_,
          fun _=>Or.inl ⟨HT,le_rfl⟩⟩
        · change (ω:O)^atBase a (head t)+atBase a v=_
          rw [AV,←add_assoc,←high_sum S.A HT]
        · change (ω:O)^atBase b (head t)+atBase b v=_
          rw [BV,←add_assoc,←high_sum S.B HT]
    · cases t with
      | low c =>
        cases T with
        | low C =>
          by_cases HU : high u
          · refine ⟨u,U,?_,?_,fun _=>Or.inr ⟨HU,le_rfl⟩⟩
            · have J := (isNormal_opow one_lt_omega0).monotone
                (eval_high S.A (head_fits U) (head_high U HU))
              rw [S.A] at J
              exact (absorb_lt_head S.A HU ((C.trans_le S.KA).trans_le J)).symm
            · have J := (isNormal_opow one_lt_omega0).monotone
                (eval_high S.B (head_fits Ub) (head_high Ub HU))
              rw [S.B] at J
              exact (absorb_lt_head S.B HU ((C.trans_le S.KB).trans_le J)).symm
          · cases u with
            | low d =>
              cases U with
              | low D =>
                have L := isPrincipal_add_omega0_opow k
                rw [S.K] at L
                exact ⟨.low (c+d),.low (L C D),rfl,rfl,by simp [high]⟩
            | mark | cons => exact False.elim (HU trivial)
      | mark | cons => exact False.elim (HT trivial)

theorem linked_sub_mark {a b k x y : O} (S : Setup a b k) (X : Linked a b k x y) :
    Linked a b k (x-a) (y-b) := by
  obtain ⟨t,T,rfl,rfl⟩ := X
  cases T with
  | low L =>
    simpa only [atBase,Ordinal.sub_eq_zero_iff_le.2 (L.trans_le S.KA).le,
      Ordinal.sub_eq_zero_iff_le.2 (L.trans_le S.KB).le] using
        (linked_const (a:=a) (b:=b) S.k0)
  | mark => simpa only [atBase,Ordinal.sub_eq_zero_iff_le.2 (le_rfl : a≤a),Ordinal.sub_eq_zero_iff_le.2 (le_rfl : b≤b)] using (linked_const (a:=a) (b:=b) S.k0)
  | @cons l r L R H N =>
    have LB := moves S.A S.B S.k0 S.KA S.KB L
    have ha := eval_high S.A L H
    have hb := eval_high S.B LB H
    let P : Linked a b k (atBase a l) (atBase b l) := ⟨l,L,rfl,rfl⟩
    rcases ha.eq_or_lt with E|E
    · have J := (linked_eq S (linked_mark (a:=a) (b:=b)) P).1 E
      change Linked a b k (((ω:O)^atBase a l+atBase a r)-a) (((ω:O)^atBase b l+atBase b r)-b)
      rw [←E,←J,S.A,S.B,Ordinal.add_sub_cancel,Ordinal.add_sub_cancel]
      exact ⟨r,R,rfl,rfl⟩
    · have J := (linked_compare S (linked_mark (a:=a) (b:=b)) P).1 E
      have aa : a<(ω:O)^atBase a l := by
        simpa only [S.A] using (isNormal_opow one_lt_omega0).strictMono E
      have bb : b<(ω:O)^atBase b l := by
        simpa only [S.B] using (isNormal_opow one_lt_omega0).strictMono J
      have EA : a+atBase a (.cons l r)=atBase a (.cons l r) :=
        absorb_lt_head S.A (t:=.cons l r) trivial aa
      have EB : b+atBase b (.cons l r)=atBase b (.cons l r) :=
        absorb_lt_head S.B (t:=.cons l r) trivial bb
      have DA := congrArg (·-a) EA
      have DB := congrArg (·-b) EB
      rw [Ordinal.add_sub_cancel] at DA DB
      rw [←DA,←DB]
      exact ⟨.cons l r,.cons L R H N,rfl,rfl⟩

#print axioms linked_add
#print axioms linked_opow
#print axioms linked_sub_mark
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullArithmetic
