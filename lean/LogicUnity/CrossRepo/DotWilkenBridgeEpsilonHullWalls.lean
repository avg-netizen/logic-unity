import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullArithmetic
import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullCoverage
import LogicUnity.CrossRepo.DotWilkenBridgeRelativeKappaLast

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullWalls
open Ordinal Order DotWilkenBridgeEpsilonHull DotWilkenBridgeEpsilonHullArithmetic
open DotWilkenBridgeEpsilonHullCoverage RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeRelativeKappaLast
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open RnCarlsonRecurrence (exists_add_opow_last)
open scoped Ordinal
noncomputable section
set_option maxHeartbeats 850000

theorem wall_pow {a e : O} (A : (ω:O)^a=a) (L : a≤e) (B : (ω:O)^e<nextEps a) :
    relativeWallIndex a ((ω:O)^e)=(ω:O)^e+relativeWallIndex a (e-a) := by
  have Q : a*(ω:O)^(e-a)=(ω:O)^e := by
    nth_rw 1 [←A]
    rw [←opow_add,Ordinal.add_sub_cancel_of_le L]
  have F := relativeWall_principal_grid A (Q.trans_lt B)
  rwa [Q] at F

theorem wall_mark {a : O} (A : (ω:O)^a=a) : relativeWallIndex a a=a := by
  have F := wall_pow A le_rfl (A.trans_lt (lt_nextEps a))
  have a0 : 0<a := by rw [←A]; exact opow_pos _ omega0_pos
  rw [A,Ordinal.sub_eq_zero_iff_le.2 le_rfl,relativeWall_lt_base A a0,add_zero] at F
  exact F

theorem wall_preserves_head_interval {a : O} (A : (ω:O)^a=a) :
    ∀ {x : O}, x<nextEps a → relativeWallIndex a x<(ω:O)^(log ω x+1) := by
  suffices P : ∀ x : O, x<nextEps a → relativeWallIndex a x<(ω:O)^(log ω x+1) by
    exact fun {_} => P _
  intro x
  induction x using WellFoundedLT.induction with
  | ind x IH =>
    intro X
    have L : x<(ω:O)^(log ω x+1) := lt_opow_succ_log_self one_lt_omega0 x
    rcases lt_trichotomy x a with xa|rfl|ax
    · rw [relativeWall_lt_base A xa]; exact L
    · rw [wall_mark A]; exact L
    have a0 : 0<a := by rw [←A]; exact opow_pos _ omega0_pos
    let e := log ω x
    let p : O := (ω:O)^e
    let r := x-p
    have xp := a0.trans ax
    have P : p≤x := opow_log_le_self _ xp.ne'
    have D : p+r=x := Ordinal.add_sub_cancel_of_le P
    have rl : r<x := strip_leading_lt xp
    have ae : a≤e := by
      by_contra! T
      have H := ((isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt T)).trans_eq A
      exact ax.not_ge (L.trans_le H).le
    have eo : e-a<p := by
      rcases ae.eq_or_lt with J|J
      · rw [←J,Ordinal.sub_eq_zero_iff_le.2 le_rfl]; exact opow_pos _ omega0_pos
      · apply (Ordinal.sub_le_self _ _).trans_lt
        have ep : e≤p := Ordinal.right_le_opow _ one_lt_omega0
        refine lt_of_le_of_ne ep ?_
        intro G
        have Z : (ω:O)^e=e := G.symm
        exact X.not_ge ((nextEps_le_of_lt_eps J Z).trans (G.trans_le P))
    have B0 : relativeWallIndex a (e-a)<p := by
      have H := IH (e-a) (eo.trans_le P) (eo.trans_le P |>.trans X)
      by_cases N : e-a=0
      · rw [N,relativeWall_lt_base A a0]; exact opow_pos _ omega0_pos
      · have Q : (ω:O)^log ω (e-a)<(ω:O)^e := (opow_log_le_self _ N).trans_lt eo
        exact H.trans_le ((isNormal_opow one_lt_omega0).monotone
          (add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).1 Q)))
    have B1 : relativeWallIndex a r<(ω:O)^(e+1) := by
      by_cases N : r=0
      · rw [N,relativeWall_lt_base A a0]; exact opow_pos _ omega0_pos
      · have H := IH r rl (rl.trans X)
        have Q : (ω:O)^log ω r<(ω:O)^(e+1) := (opow_log_le_self _ N).trans_lt (rl.trans L)
        have Q' : log ω r≤e := by
          apply le_of_not_gt
          intro gt
          exact ((opow_lt_opow_iff_right one_lt_omega0).1 Q).not_ge (add_one_le_of_lt gt)
        exact H.trans_le ((isNormal_opow one_lt_omega0).monotone (add_le_add Q' le_rfl))
    have B2 : p<(ω:O)^(e+1) := (isNormal_opow one_lt_omega0).strictMono (lt_add_one _)
    change relativeWallIndex a x<(ω:O)^(e+1)
    calc
      relativeWallIndex a x = relativeWallIndex a (p+r) := congrArg _ D.symm
      _ = p+relativeWallIndex a (e-a)+relativeWallIndex a r := by
        rw [relativeWall_add A (D.trans_lt X),show p=(ω:O)^e from rfl,wall_pow A ae (P.trans_lt X)]
      _ < _ := isPrincipal_add_omega0_opow _ (isPrincipal_add_omega0_opow _ B2 (B0.trans B2)) B1

theorem linked_wall {a b k : O} (S : Setup a b k) :
    ∀ {x y : O}, Linked a b k x y →
      Linked a b k (relativeWallIndex a x) (relativeWallIndex b y) := by
  suffices F : ∀ x y : O, Linked a b k x y →
      Linked a b k (relativeWallIndex a x) (relativeWallIndex b y) by exact fun {_ _} => F _ _
  intro x
  induction x using WellFoundedLT.induction with
  | ind x IH =>
    intro y W
    obtain ⟨t,T,rfl,rfl⟩ := W
    have Tb := moves S.A S.B S.k0 S.KA S.KB T
    cases T with
    | @low u U =>
      change Linked a b k (relativeWallIndex a u) (relativeWallIndex b u)
      rw [relativeWall_lt_base S.A (U.trans_le S.KA), relativeWall_lt_base S.B (U.trans_le S.KB)]
      exact linked_const U
    | mark =>
      change Linked a b k (relativeWallIndex a a) (relativeWallIndex b b)
      rw [wall_mark S.A,wall_mark S.B]
      exact linked_mark
    | @cons l r L R H N =>
      let x := atBase a (.cons l r)
      let p := (ω:O)^atBase a l
      have T : Fits a k (.cons l r) := .cons L R H N
      have LB := moves S.A S.B S.k0 S.KA S.KB L
      have ha := eval_high S.A L H
      have hb := eval_high S.B LB H
      have X := below_next S.KA T
      have Y := below_next S.KB Tb
      have p0 : 0<p := opow_pos _ omega0_pos
      have px : p≤x := le_self_add
      have rl : atBase a r<x := by
        have sh := shape_high S.A S.KA T trivial
        have LG : log ω x=atBase a l := (log_eq_iff one_lt_omega0 (p0.trans_le px).ne' _).2 sh
        have J := strip_leading_lt (p0.trans_le px)
        rw [LG,show x=p+atBase a r from rfl,Ordinal.add_sub_cancel] at J
        exact J
      have ep : atBase a l-a < x := by
        rcases ha.eq_or_lt with F|F
        · rw [←F,Ordinal.sub_eq_zero_iff_le.2 le_rfl]; exact p0.trans_le px
        · have G : atBase a l < p := by
            refine lt_of_le_of_ne (Ordinal.right_le_opow _ one_lt_omega0) ?_
            intro F'
            exact X.not_ge ((nextEps_le_of_lt_eps F F'.symm).trans (F'.trans_le px))
          exact (Ordinal.sub_le_self _ _).trans_lt (G.trans_le px)
      have PP : Linked a b k p ((ω:O)^atBase b l) := linked_opow S ⟨l,L,rfl,rfl⟩
      have RR : Linked a b k (atBase a r) (atBase b r) := ⟨r,R,rfl,rfl⟩
      have EE : Linked a b k (atBase a l-a) (atBase b l-b) :=
        linked_sub_mark S ⟨l,L,rfl,rfl⟩
      have Wp := linked_add S PP (IH _ ep _ EE)
      have Wr := IH _ rl _ RR
      change Linked a b k (relativeWallIndex a (p+atBase a r))
        (relativeWallIndex b ((ω:O)^atBase b l+atBase b r))
      rw [relativeWall_add S.A X,relativeWall_add S.B Y,wall_pow S.A ha (px.trans_lt X),
        wall_pow S.B hb (le_self_add.trans_lt Y)]
      exact linked_add S Wp Wr

theorem linked_last_principal {a b k x y : O} (S : Setup a b k) (L : Linked a b k x y)
    (X : 0<x) :
    ∃ u v p q, Linked a b k u v ∧ Linked a b k p q ∧
      Wilken2021.IsAddPrincipal p ∧ Wilken2021.IsAddPrincipal q ∧ x=u+p ∧ y=v+q := by
  obtain ⟨t,T,rfl,rfl⟩ := L
  induction T with
  | @low c C =>
    obtain ⟨u,e,E,_⟩ := exists_add_opow_last _ X
    have p : Wilken2021.IsAddPrincipal ((ω:O)^e) := ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
    exact ⟨u,u,_,_,linked_const (le_self_add.trans_lt (E.symm.trans_lt C)),
      linked_const (le_add_self.trans_lt (E.symm.trans_lt C)),p,p,E,E⟩
  | mark =>
    have ap : Wilken2021.IsAddPrincipal a := ⟨Wilken2021.principal_of_eps S.A,
      ((opow_pos a omega0_pos).trans_eq S.A).ne'⟩
    have bp : Wilken2021.IsAddPrincipal b := ⟨Wilken2021.principal_of_eps S.B,
      ((opow_pos b omega0_pos).trans_eq S.B).ne'⟩
    exact ⟨0,0,a,b,linked_const S.k0,linked_mark,ap,bp,(zero_add _).symm,(zero_add _).symm⟩
  | @cons l r A R H N _ IH =>
    have LR : Linked a b k (atBase a r) (atBase b r) := ⟨r,R,rfl,rfl⟩
    have LP := linked_opow S ⟨l,A,rfl,rfl⟩
    rcases eq_zero_or_pos (atBase a r) with Z|Z
    · have V := (linked_eq S LR (linked_const S.k0)).1 Z
      have P (e : O) : Wilken2021.IsAddPrincipal ((ω:O)^e) :=
        ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
      refine ⟨0,0,_,_,linked_const S.k0,LP,P _,P _,?_,?_⟩
      · simp only [atBase,Z,zero_add,add_zero]
      · simp only [atBase,V,zero_add,add_zero]
    · obtain ⟨u,v,p,q,U,P,Pu,Pv,E,F⟩ := IH Z
      refine ⟨(ω:O)^atBase a l+u,(ω:O)^atBase b l+v,p,q,
        linked_add S LP U,P,Pu,Pv,?_,?_⟩
      · change (ω:O)^atBase a l+atBase a r=(ω:O)^atBase a l+u+p
        rw [E,add_assoc]
      · change (ω:O)^atBase b l+atBase b r=(ω:O)^atBase b l+v+q
        rw [F,add_assoc]

theorem linked_kappa {a b k x y : O} (S : Setup a b k) (L : Linked a b k x y) :
    Linked a b k (relKappa a x) (relKappa b y) := by
  rcases eq_zero_or_pos x with rfl|X
  · have Y := (linked_eq S L (linked_const S.k0)).1 rfl
    rw [Y,relKappa_zero,relKappa_zero]
    exact linked_const S.k0
  · have HXHY : x<nextEps a ∧ y<nextEps b := by
      obtain ⟨t,T,rfl,rfl⟩ := L
      exact ⟨below_next S.KA T,below_next S.KB (moves S.A S.B S.k0 S.KA S.KB T)⟩
    obtain ⟨u,v,p,q,U,P,Pa,Pb,E,F⟩ := linked_last_principal S L X
    rw [E,F,relativeKappa_add_principal S.A Pa (E.symm.trans_lt HXHY.1),
      relativeKappa_add_principal S.B Pb (F.symm.trans_lt HXHY.2)]
    exact linked_add S (linked_wall S U) P

#print axioms wall_preserves_head_interval
#print axioms linked_wall
#print axioms linked_kappa
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullWalls
