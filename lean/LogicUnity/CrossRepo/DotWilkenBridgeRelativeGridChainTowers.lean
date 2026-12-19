import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullReach
import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonTowerEnvelope

namespace LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridChainTowers
open Ordinal Order Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O rel1 rel1_le rel1_laws rel1_between proper_rel1_dvd admissible_epsilon)
open RnKappaIndex (IsLh)
open RnCarlsonRecurrence (exists_add_opow_last)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RelativeMinShift
open NativeMuFirstLevel (nextEps_spec)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeRelativeKappaLast
open DotWilkenBridgeEpsilonHullWalls DotWilkenBridgeEpsilonHullReach
open DotWilkenBridgeEpsilonTowerEnvelope (tower tower_below_next)
noncomputable section
set_option maxHeartbeats 1650000

def GridChain (a : O) (l : List O) : Prop :=
  l.Pairwise (fun x y=>x<y ∧ rel1 a x y) ∧ ∀ x∈l,0<x ∧ a∣x

theorem grid_sub {a x u : O} (A : 0<a) (X : a∣x) (U : a∣u) (L : u≤x) : a∣(x-u) := by
  obtain ⟨i,I⟩ := U
  obtain ⟨j,J⟩ := X
  have K : i≤j := (mul_le_mul_iff_right₀ A).1 (I.symm.trans_le (L.trans_eq J))
  refine ⟨j-i,?_⟩
  rw [I,J]
  have E : a*i+a*(j-i)=a*j := by rw [←mul_add,Ordinal.add_sub_cancel_of_le K]
  calc
    a*j-a*i=(a*i+a*(j-i))-a*i := congrArg (·-a*i) E.symm
    _=a*(j-i) := Ordinal.add_sub_cancel _ _

theorem relative_width_below_preceding_tower {a i : O}
    (A : (ω:O)^a=a) (n : Nat) (I : i<nextEps a) (K : relKappa a i<tower a (n+1)) :
    relativeWallIndex a i-relKappa a i<tower a n := by
  have ap := (addIndec_of_eps A).pos
  rcases eq_zero_or_pos i with rfl|ip
  · simp only [relativeWallIndex,relKappa_zero,relLh_zero ap,Ordinal.sub_eq_zero_iff_le.2 le_rfl]
    cases n with
    | zero => exact (lt_add_one a).pos
    | succ n => exact opow_pos _ omega0_pos
  obtain ⟨u,e,E,_⟩ := exists_add_opow_last _ ip
  let p : O := (ω:O)^e
  have P : IsAddPrincipal p := ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩
  have Ic : u+p<nextEps a := E.symm.trans_lt I
  have wc := relativeWall_add A Ic
  have kc := relativeKappa_add_principal A P Ic
  have ke : p≤relKappa a i := E.symm ▸ (le_add_self.trans_eq kc.symm)
  have M : e<tower a n := (opow_lt_opow_iff_right one_lt_omega0).1 (ke.trans_lt K)
  have rootP : 0<tower a n := by
    cases n with
    | zero => exact (lt_add_one a).pos
    | succ n => exact opow_pos _ omega0_pos
  rcases le_or_gt p a with L|L
  · have D : relativeWallIndex a p=p := by
      rcases L.lt_or_eq with J|J
      · exact relativeWall_lt_base A J
      · rw [J,wall_mark A]
    rw [E,wc,kc,D,Ordinal.sub_eq_zero_iff_le.2 le_rfl]
    exact rootP
  · have ea : a<e := (opow_lt_opow_iff_right one_lt_omega0).1 (A.trans_lt L)
    have Pwall : relativeWallIndex a p=p+relativeWallIndex a (e-a) := wall_pow A ea.le (le_add_self.trans_lt Ic)
    have T : relativeWallIndex a (e-a)<tower a n := by
      cases n with
      | zero =>
        exact False.elim (M.not_ge (add_one_le_of_lt ea))
      | succ j =>
        exact wall_below_principal A ((Ordinal.sub_le_self _ _).trans_lt M) (tower_below_next (j+1)).le
    rw [E,wc,kc,Pwall,←add_assoc,Ordinal.add_sub_cancel]
    exact T

theorem grid_chain_length_lt_tower {a : O} (A : (ω:O)^a=a) :
    ∀ (n : Nat) (l : List O), GridChain a l → (∀ x∈l,x<tower a n) → l.length≤n+1 := by
  intro n
  induction n with
  | zero =>
    intro l G H
    have ap := (addIndec_of_eps A).pos
    have P (x : O) (hx : x∈l) : x=a := by
      have ⟨X,D⟩ := G.2 x hx
      obtain ⟨q,Q⟩ := D
      have q0 : 0<q := pos_iff_ne_zero.2 (fun E=>X.ne' (by simp [Q,E]))
      have J : a*q≤a*1 := (Q.symm.trans_le (Order.lt_add_one_iff.1 (H x hx))).trans_eq (mul_one _).symm
      have T := (mul_le_mul_iff_right₀ ap).1 J
      rw [Q,T.antisymm (one_le_iff_pos.2 q0),mul_one]
    cases l with
    | nil => simp
    | cons x l =>
      cases l with
      | nil => simp
      | cons y l =>
        have R := (List.pairwise_cons.1 G.1).1 y (by simp)
        rw [P x (by simp),P y (by simp)] at R
        exact False.elim (R.1.false)
  | succ n IH =>
    intro l G H
    cases l with
    | nil => simp
    | cons x l =>
      cases l with
      | nil => simp
      | cons y rest =>
        let tail : List O := y::rest
        have XX : x<tower a (n+1) := H x (by simp)
        have ap := (addIndec_of_eps A).pos
        obtain ⟨i,I,K,W⟩ := initial_root A (XX.trans (tower_below_next (n+1)))
        let u := relKappa a i
        let w := relativeWallIndex a i
        have X : u≤x := K
        have h := (has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) I)
        have R := relLh_spec ap h.2
        have ux : rel1 a u x := rel1_between X W R.1
        have Tail (z : O) (hz : z∈tail) : x<z ∧ rel1 a x z :=
          (List.pairwise_cons.1 G.1).1 z hz
        have Uy (z : O) (hz : z∈tail) : rel1 a u z := (rel1_laws ap).trans ux (Tail z hz).2
        have uY (z : O) (hz : z∈tail) : u<z := X.trans_lt (Tail z hz).1
        have dv : a∣u := proper_rel1_dvd ap (uY y (by simp [tail])) (Uy y (by simp [tail]))
        have Wide := relative_width_below_preceding_tower A n I (X.trans_lt XX)
        let sub := fun z : O=>z-u
        have D (z : O) (hz : z∈tail) : u+(sub z)=z := Ordinal.add_sub_cancel_of_le (uY z hz).le
        have P (z : O) (hz : z∈tail) : 0<sub z :=
          pos_iff_ne_zero.2 fun N=>(uY z hz).not_ge (Ordinal.sub_eq_zero_iff_le.1 N)
        have L (z : O) (hz : z∈tail) : sub z<tower a n := by
          have C : z≤w := R.2 (Uy z hz)
          have Z : z-u≤w-u := Ordinal.sub_le.2 (C.trans_eq
            (Ordinal.add_sub_cancel_of_le ((uY z hz).le.trans C)).symm)
          exact Z.trans_lt Wide
        have Gt : GridChain a (tail.map sub) := by
          refine ⟨?_,?_⟩
          · apply List.pairwise_map.2
            apply (List.pairwise_cons.1 G.1).2.imp_of_mem
            intro z t hz ht H
            have L : sub z<sub t := (add_lt_add_iff_left _).1 ((D z hz).trans_lt (H.1.trans_eq (D t ht).symm))
            have rr := (min1_shift ap dv (relKappa_min1 h.1) (sub t) (sub z) (P z hz)).1
            rw [D z hz,D t ht] at rr
            exact ⟨L,rr.1 H.2⟩
          · intro z hz
            obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hz
            have F := (G.2 x (List.mem_cons_of_mem _ hx)).2
            exact ⟨P x hx,grid_sub ap F dv (uY x hx).le⟩
        have Ht : ∀ z∈tail.map sub,z<tower a n := by
          intro z hz
          obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hz
          exact L x hx
        have Len := IH (tail.map sub) Gt Ht
        simpa only [List.length_map,tail,List.length_cons] using Nat.succ_le_succ Len

theorem arbitrary_relative_grid_chains {a : O} (A : (ω:O)^a=a) :
    ∀ n : Nat, ∃ l : List O, l.length=n ∧ GridChain a l ∧ ∀ x∈l,x<nextEps a := by
  classical
  have ap := (addIndec_of_eps A).pos
  have cE := nextEps_isEps a
  intro n
  induction n with
  | zero => exact ⟨[],rfl,by simp [GridChain],by simp⟩
  | succ n IH =>
    obtain ⟨l,Len,G,H⟩ := IH
    let t := l.toFinset.sup id
    have tc : t<nextEps a := (Finset.sup_lt_iff (ap.trans (lt_nextEps a))).2
      (fun x hx=>H x (List.mem_toFinset.1 hx))
    let e := t+1
    let p := a*(ω:O)^e
    have ec : e<nextEps a := (principal_of_eps cE) tc (admissible_epsilon cE).1
    have pc : p<nextEps a := (epsMult₁₉ cE).1 (lt_nextEps a)
      (((isNormal_opow one_lt_omega0).strictMono ec).trans_eq cE)
    have pp : 0<p := mul_pos ap (opow_pos _ omega0_pos)
    have D := belowRelEps_of_lt_nextEps ap (nextEps_spec a) pc
    have K := relKappa_mul_opow_eq (addIndec_of_eps A) e D
    have h := has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) pc
    have M := K ▸ relKappa_min1 h.1
    have W := rel_second_recurrence (addIndec_of_eps A) D
    have R := relLh_spec ap h.2
    rw [W,K] at R
    have reach (x) (hx : x∈l) : rel1 a p (p+x) := by
      have B := has_below_nextEps (addIndec_of_eps A) (nextEps_spec a) ec
      have Xe : x≤e := (Finset.le_sup (f:=id) (List.mem_toFinset.2 hx)).trans (lt_add_one _).le
      have xe := (Xe.trans (le_relKappa B.1)).trans (relKappa_le_relLh ap B.2)
      exact rel1_between le_self_add ((add_le_add_iff_left p).2 xe) R.1
    let f := fun z : O=>p+z
    refine ⟨p::l.map f,by simp [Len],⟨?_,?_⟩,?_⟩
    · refine List.pairwise_cons.2 ⟨?_,?_⟩
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hy
        exact ⟨lt_add_of_pos_right _ (G.2 x hx).1,reach x hx⟩
      · apply List.pairwise_map.2
        apply G.1.imp_of_mem
        intro x y hx hy Z
        exact ⟨(add_lt_add_iff_left _).2 Z.1,
          ((min1_shift ap (dvd_mul_right _ _) M y x (G.2 x hx).1).1).2 Z.2⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl|hx
      · exact ⟨pp,dvd_mul_right _ _⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hx
        exact ⟨pp.trans_le le_self_add,dvd_add (dvd_mul_right _ _) (G.2 y hy).2⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl|hx
      · exact pc
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hx
        exact (principal_of_eps cE) pc (H y hy)

#print axioms grid_chain_length_lt_tower
#print axioms arbitrary_relative_grid_chains
end
end LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridChainTowers
