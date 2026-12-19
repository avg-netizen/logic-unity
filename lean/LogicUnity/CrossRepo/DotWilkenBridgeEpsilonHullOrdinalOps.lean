import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullMarkers

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullOrdinalOps
open Ordinal Order Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullWalls
noncomputable section
set_option maxHeartbeats 1050000

theorem Setup.swap {a b k : O} (S : Setup a b k) : Setup b a k :=
  ⟨S.B,S.A,S.K,S.KB,S.KA⟩

theorem linked_symm {a b k x y : O} (S : Setup a b k) (L : Linked a b k x y) :
    Linked b a k y x := by
  obtain ⟨t,T,X,Y⟩ := L
  exact ⟨t,moves S.A S.B S.k0 S.KA S.KB T,Y,X⟩

theorem linked_log {a b k x y : O} (S : Setup a b k) (L : Linked a b k x y) (X : 0<x) :
    Linked a b k (log ω x) (log ω y) := by
  obtain ⟨t,T,rfl,rfl⟩ := L
  cases T with
  | @low c C =>
    change Linked a b k (log ω c) (log ω c)
    have P : (ω:O)^log ω c≤c := opow_log_le_self _ (show c≠0 from X.ne')
    exact linked_const (((Ordinal.right_le_opow (log ω c) one_lt_omega0).trans P).trans_lt C)
  | mark =>
    change Linked a b k (log ω a) (log ω b)
    have A := (congrArg (log ω) S.A).symm.trans (log_opow one_lt_omega0 a)
    have B := (congrArg (log ω) S.B).symm.trans (log_opow one_lt_omega0 b)
    rw [A,B]
    exact linked_mark
  | @cons l r L R H N =>
    have T : Fits a k (.cons l r) := .cons L R H N
    have B := moves S.A S.B S.k0 S.KA S.KB T
    have Y : 0<atBase b (.cons l r) := (opow_pos (atBase b l) omega0_pos).trans_le le_self_add
    have A' : log ω (atBase a (.cons l r))=atBase a l :=
      (log_eq_iff one_lt_omega0 X.ne' _).2 (shape_high S.A S.KA T trivial)
    have B' : log ω (atBase b (.cons l r))=atBase b l :=
      (log_eq_iff one_lt_omega0 Y.ne' _).2 (shape_high S.B S.KB B trivial)
    rw [A',B']
    exact ⟨l,L,rfl,rfl⟩

theorem linked_tEnd {a b k x y : O} (S : Setup a b k) (L : Linked a b k x y) (X : 0<x) :
    Linked a b k (tEnd x) (tEnd y) := by
  obtain ⟨u,v,p,q,U,P,hp,hq,XP,XQ⟩ := linked_last_principal S L X
  rw [XP,XQ,tEnd_add u hp.2,tEnd_add v hq.2,tEnd_of_principal hp.1 hp.2,tEnd_of_principal hq.1 hq.2]
  exact P

theorem linked_mul_mark {a b k : O} (S : Setup a b k) :
    ∀ {x y : O}, Linked a b k x y → Linked a b k (a*x) (b*y) := by
  suffices H : ∀ x y : O, Linked a b k x y → Linked a b k (a*x) (b*y) by exact fun {_ _} => H _ _
  intro x
  induction x using WellFoundedLT.induction with
  | ind x IH =>
    intro y L
    rcases eq_zero_or_pos x with rfl|X
    · have Y : y=0 := (linked_eq S L (linked_const S.k0)).1 rfl
      rw [Y,mul_zero,mul_zero]
      exact linked_const S.k0
    · obtain ⟨u,v,p,q,U,P,hp,hq,XP,XQ⟩ := linked_last_principal S L X
      have Up : u<x := (lt_add_of_pos_right u (pos_iff_ne_zero.2 hp.2)).trans_eq XP.symm
      have D := IH u Up v U
      have Q := linked_log S P (pos_iff_ne_zero.2 hp.2)
      have Pω {d : O} (D : IsAddPrincipal d) : (ω:O)^log ω d=d := by
        obtain ⟨e,I⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 D.1).resolve_left D.2
        rw [←I,log_opow one_lt_omega0]
      have Pa := Pω hp
      have Pb := Pω hq
      have L := linked_opow S (linked_add S linked_mark Q)
      rw [opow_add,opow_add,S.A,S.B,Pa,Pb] at L
      rw [XP,XQ,mul_add,mul_add]
      exact linked_add S D L

theorem linked_succ {a b k x y : O} (S : Setup a b k) (K1 : 1<k)
    (L : Linked a b k (x+1) y) :
    ∃ z, y=z+1 ∧ Linked a b k x z := by
  obtain ⟨u,v,p,q,U,P,hp,hq,XP,XQ⟩ := linked_last_principal S L (lt_add_one x).pos
  have E : p=1 := by
    have H := congrArg tEnd XP
    rwa [tEnd_add x one_ne_zero,tEnd_one,tEnd_add u hp.2,tEnd_of_principal hp.1 hp.2,eq_comm] at H
  have Q := (linked_eq S P (linked_const K1)).1 E
  rw [E,←Order.succ_eq_add_one,←Order.succ_eq_add_one] at XP
  exact ⟨v,XQ.trans (congrArg (v+·) Q),(Order.succ_injective XP).symm ▸ U⟩

theorem linked_limit {a b k x y : O} (S : Setup a b k) (K1 : 1<k)
    (L : Linked a b k x y) (X : IsSuccLimit x) : IsSuccLimit y := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit y with Z|⟨z,Z⟩|Y
  · exact False.elim (X.bot_lt.ne' ((linked_eq S L (linked_const S.k0)).2 Z))
  · have G : Linked b a k (z+1) x := by
      rw [←Order.succ_eq_add_one,Z]
      exact linked_symm S L
    obtain ⟨v,V,_⟩ := linked_succ (Setup.swap S) K1 G
    exact False.elim ((X.add_one_lt ((lt_add_one v).trans_eq V.symm)).ne V.symm)
  · exact Y

theorem successor_grid_iff_tEnd {a x : O} (A : (ω:O)^a=a) (X : 0<x) :
    (∃ j, x=a*(j+1)) ↔ tEnd x=a := by
  have ap := (admissible_epsilon A).1.pos
  have p : IsAddPrincipal a := ⟨principal_of_eps A,ap.ne'⟩
  constructor
  · rintro ⟨j,rfl⟩
    rw [mul_add_one,tEnd_add _ p.2,tEnd_of_principal p.1 p.2]
  · intro E
    obtain ⟨z,e,P,_⟩ := RnCarlsonRecurrence.exists_add_opow_last _ X
    have h := congrArg tEnd P
    have pe : ((ω:O)^e)≠0 := (opow_pos _ omega0_pos).ne'
    rw [E,tEnd_add _ pe,tEnd_of_principal (isPrincipal_add_omega0_opow _) pe] at h
    rw [←h] at P
    have F := div_add_mod z a
    have R := (principal_of_eps A).add_eq_right (Ordinal.mod_lt z ap.ne')
    refine ⟨z/a,?_⟩
    calc
      x=z+a := P
      _ = (a*(z/a)+z%a)+a := congrArg (·+a) F.symm
      _ = a*(z/a+1) := by rw [add_assoc,R,mul_add_one]

theorem linked_successor_grid {a b k x y : O} (S : Setup a b k)
    (L : Linked a b k x y) (X : 0<x) :
    (∃ j, x=a*(j+1)) ↔ (∃ j, y=b*(j+1)) := by
  have Y : 0<y := (linked_compare S (linked_const S.k0) L).1 X
  rw [successor_grid_iff_tEnd S.A X,successor_grid_iff_tEnd S.B Y]
  exact linked_eq S (linked_tEnd S L X) linked_mark

#print axioms linked_mul_mark
#print axioms linked_tEnd
#print axioms linked_limit
#print axioms linked_successor_grid
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullOrdinalOps
