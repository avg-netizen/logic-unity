import LogicUnity.CrossRepo.DotRelativeFirstPairResolved
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion

namespace LogicUnity.CrossRepo.DotRelativeTripleWall
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le_rel1 rel1_laws rel1_spec rel1_refl proper_rel1_dvd)
open RnCarlson2016Part1Sec2
open RnKappaIndex (Min1 IsLh Wall)
open DotWilkenHeight RelativeMinShift
open DotRelativeFirstPairInitial DotRelativeFirstPairSuppliers
open DotRelativeFirstPair DotRelativeFirstPairResolved
open DotRelativeFirstPairBoundary DotRelativeFirstPairKappaInputs
open RelativeBelowEpsilon
open RelativeKappaWallRecurrence

/-- The first proper pair itself is a finite certificate that the
relative row-one component does not reach one step beyond its target. -/
theorem first_relative_component_wall {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d) :
    IsLh (rel1 ρ) d (d*(ω+1)) := by
  obtain ⟨g,pow⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
  have F : FirstEpsOver ρ d := ⟨hρ,⟨g,pow.symm⟩,H.1,H.2.1,
    fun y yd hy=>le_of_not_gt (fun ry=>H.2.2 y ry yd hy)⟩
  have K := fixed_kappa_at_firstEps F
  let S := d*ω
  let T := d*(ω+1)
  have pp := firstPair_nextEps hρ H
  have M : Min1 (rel1 ρ) d := K.2 ▸ relKappa_min1 K.1
  have D := base_div_cut F
  have d0 := hρ.pos.trans H.1
  have short : ShortBefore ρ d := fun y yp yd L=>by
    have c0 := relRoot_pos hρ.pos yp
    obtain ⟨B,_,short⟩ := min1_short_below_nextEps hρ H (relRoot_minimal hρ.pos)
      ((relRoot_le (rel1_refl ρ y)).trans_lt yd)
    rcases short with eq|lt
    · exact (lt_add_of_pos_right _ c0).not_ge ((B.2 L).trans_eq eq)
    · exact lt.not_ge (B.2 L)
  have diagS := no_pair_through_omegaGrid hρ.pos d0 D M short
  have twoS : d+d<S := by
    rw [←Ordinal.mul_two]
    exact ((Ordinal.isNormal_mul_right d0).strictMono.lt_iff_lt).2
      (Ordinal.lt_omega0.2 ⟨2,by simp⟩)
  have two := firstRow_double hρ.pos d0 D M (fun x y xy h r=>diagS x y (h.trans twoS).le ⟨xy,r⟩)
    (long_local_supply_at_firstEps F)
  have rail := firstRow_rail_of_two hρ.pos d0 D
    (fun x y xy h r=>diagS x y h.le ⟨xy,r⟩) two
  have dS' : rel1 ρ d S := by simpa using rail 1 (by decide)
  have reach := relative_first_trans hρ.pos dS' (rel2_le_rel1 pp.1.2)
  have Ds : ρ∣S := (base_div_cut F).trans (dvd_mul_right _ _)
  have Dt : ρ∣T := (base_div_cut F).trans (dvd_mul_right _ _)
  have dS : d≤S := by
    change d≤d*ω
    nth_rw 1 [←mul_one d]
    exact mul_le_mul_right one_lt_omega0.le d
  refine ⟨reach,?_⟩
  intro b R
  by_contra! outside
  let Y : Finset O := {S,T}
  have cl : IsRhoClosed ρ (↑((∅ : Finset O)∪Y):Set O) := by
    refine (lemma_2_2_3_f0 hρ.pos).2 fun x hx=>?_
    simp only [Finset.empty_union,Finset.mem_coe,Y,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with rfl|rfl
    · exact Or.inl ((fOp_zero_eq_self_iff_dvd hρ.pos).2 Ds)
    · exact Or.inr ((fOp_zero_eq_self_iff_dvd hρ.pos).2 Dt)
  have YY : ∀ y∈Y,d≤y ∧ y<b := by
    intro y m
    simp only [Y,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨dS,pp.1.1.trans outside⟩
    · exact ⟨dS.trans pp.1.1.le,outside⟩
  obtain ⟨f,C,_,bd,_⟩ := (rel1_spec.1 R).2 ∅ Y (by simp) YY cl
  have sm : S∈(∅:Finset O)∪Y := by simp [Y]
  have tm : T∈(∅:Finset O)∪Y := by simp [Y]
  have g := (C.1.2.2 S sm T tm).2 pp.1.2
  exact (pp.2 _ _ ⟨C.1.2.1.1 sm tm pp.1.1,g⟩).2.not_gt
    ((bd T (by simp [Y])).trans_le (dS.trans pp.1.1.le))

/-- The exact wall is divisible, so the global restart applies at it. -/
theorem first_relative_wall {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d) :
    ρ∣d*(ω+1) ∧ Wall (rel1 ρ) (d*(ω+1)) := by
  obtain ⟨g,pow⟩ := ((Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).1 hρ.2).resolve_left hρ.ne_zero
  have F : FirstEpsOver ρ d := ⟨hρ,⟨g,pow.symm⟩,H.1,H.2.1,
    fun y yd hy=>le_of_not_gt (fun ry=>H.2.2 y ry yd hy)⟩
  have K := fixed_kappa_at_firstEps F
  have M : Min1 (rel1 ρ) d := K.2 ▸ relKappa_min1 K.1
  exact ⟨(base_div_cut F).trans (dvd_mul_right _ _),
    RnKappaIndex.wall_of_isLh (rel1_laws hρ.pos) M (first_relative_component_wall hρ H)⟩

/-- Unlike an arbitrary row-one maximum, this first exceptional wall
has its own finite witnessed maximum: use the endpoints of the
unconditionally proved first proper pair. -/
theorem first_relative_wall_witnessed {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d) :
    RelWitnessed ρ (d*(ω+1)) := by
  let S := d*ω
  let T := d*(ω+1)
  have pp := firstPair_nextEps hρ H
  have Dt := (first_relative_wall hρ H).1
  have Dd : ρ∣d := proper_rel1_dvd hρ.pos
    ((by nth_rw 1 [←mul_one d]; exact mul_le_mul_right one_lt_omega0.le d : d≤d*ω).trans_lt pp.1.1) (first_relative_component_wall hρ H).1
  have Ds : ρ∣S := Dd.trans (dvd_mul_right _ _)
  let Y : Finset O := {S,T}
  have cl : IsRhoClosed ρ (↑Y:Set O) := by
    refine (lemma_2_2_3_f0 hρ.pos).2 fun x hx=>?_
    simp only [Finset.mem_coe,Y,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with rfl|rfl
    · exact Or.inl ((fOp_zero_eq_self_iff_dvd hρ.pos).2 Ds)
    · exact Or.inr ((fOp_zero_eq_self_iff_dvd hρ.pos).2 Dt)
  refine ⟨Y,cl,by simp [Y,T],?_,?_⟩
  · intro x xm
    simp only [Y,Finset.mem_insert,Finset.mem_singleton] at xm
    rcases xm with rfl|rfl
    · exact pp.1.1.le
    · exact le_rfl
  · intro f G
    have sm : S∈Y := by simp [Y]
    have tm : T∈Y := by simp [Y]
    exact (pp.2 (f S) (f T) ⟨G.2.1.1 sm tm pp.1.1,(G.2.2 _ sm _ tm).2 pp.1.2⟩).2

def Triple (ρ a b c : O) : Prop := a<b ∧ b<c ∧ rel2 ρ a b ∧ rel2 ρ b c

/-- No proper relative 3-chain can start in the component of the
first pair (or earlier). -/
theorem first_wall_lt_triple_source {ρ d a b c : O} (hρ : AddIndec ρ) (H : NextEps ρ d)
    (F : Triple ρ a b c) : d*(ω+1)<a := by
  by_contra! small
  have W := (first_relative_wall hρ H).2
  have cb : c≤d*(ω+1) := by
    by_contra! hi
    exact W a small c hi (relative_first_trans hρ.pos
      (rel2_le_rel1 F.2.2.1) (rel2_le_rel1 F.2.2.2))
  have B := (firstPair_nextEps hρ H).2 _ _ ⟨F.1,F.2.2.1⟩
  exact F.2.1.not_ge (cb.trans B.2)

theorem restart_triple {ρ d a b c : O} (p : 0<ρ) (D : ρ∣d) (W : Wall (rel1 ρ) d)
    (da : d≤a) (F : Triple ρ a b c) : Triple ρ (a-d) (b-d) (c-d) := by
  have A := Ordinal.add_sub_cancel_of_le da
  have B := Ordinal.add_sub_cancel_of_le (da.trans F.1.le)
  have C := Ordinal.add_sub_cancel_of_le (da.trans (F.1.trans F.2.1).le)
  refine ⟨(add_lt_add_iff_left d).1 (by rw [A,B]; exact F.1),
    (add_lt_add_iff_left d).1 (by rw [B,C]; exact F.2.1),?_ ,?_⟩
  · exact (relative_grid_restart p D W _ _).2.1 (by rw [A,B]; exact F.2.2.1)
  · exact (relative_grid_restart p D W _ _).2.1 (by rw [B,C]; exact F.2.2.2)

/-- Iterating the *actual* restart loses no finite triple, so every finite
copy of the first component is excluded. -/
theorem finite_restarts_excluded {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d) :
    ∀ (n : ℕ) a b c, Triple ρ a b c → d*(ω+1)*(n:O)<a ∨ n=0 := by
  let T := d*(ω+1)
  obtain ⟨D,W⟩ := first_relative_wall hρ H
  intro n
  induction n with
  | zero => intro a b c _; exact .inr rfl
  | succ n ih =>
    intro a b c r
    left
    have Ta := first_wall_lt_triple_source hρ H r
    rcases n with _|n
    · simpa using Ta
    · obtain h|abs := ih (a-T) (b-T) (c-T) (restart_triple hρ.pos D W Ta.le r)
      · change T*(Nat.succ (Nat.succ n):O)<a
        have E : T+T*(Nat.succ n:O)=T*(Nat.succ (Nat.succ n):O) := by
          conv_lhs => lhs; rw [←mul_one T]
          rw [←mul_add]
          congr 1
          exact_mod_cast (Nat.one_add (Nat.succ n))
        rw [←E]
        exact ((add_lt_add_iff_left T).2 h).trans_eq (Ordinal.add_sub_cancel_of_le Ta.le)
      · exact (Nat.succ_ne_zero _ abs).elim

/-- A first target of a legal finite chain absorbs its component root.
This formulation covers all chain lengths represented by RelativeChainTop. -/
theorem least_chain_target_absorbs_root {ρ t : O} (p : 0<ρ) {n : ℕ}
    (least : IsLeast {v : O | RelativeChainTop ρ n v} t) :
    relRoot ρ t+t=t := by
  obtain ⟨g,S,E,last⟩ := least.1
  let c := relRoot ρ t
  have M := relRoot_minimal (ρ:=ρ) (b:=t) p
  have lo (i : Fin (n+2)) : c≤g i := relRoot_le (last ▸ rel2_le_rel1 (E _ _ (Fin.le_last i)))
  have first : c<g 0 := by
    refine (lo 0).lt_of_ne ?_
    intro eq
    have edge := E 0 1 (by exact Fin.zero_le _)
    have lt : g 0<g 1 := S (by exact_mod_cast Nat.zero_lt_one)
    exact lt.ne (rel2_eq_of_min1 p (eq ▸ M) edge)
  have ct : c<t := first.trans_le (last ▸ S.monotone (Fin.le_last 0))
  have div := proper_rel1_dvd p ct (relRoot_reaches ρ t)
  have pos (i : Fin (n+2)) : 0<g i-c := (add_lt_add_iff_left c).1 (by
    rw [add_zero,Ordinal.add_sub_cancel_of_le (lo i)]
    exact first.trans_le (S.monotone (Fin.zero_le _)))
  let f (i : Fin (n+2)) := g i-c
  have shift (i : Fin (n+2)) : c+f i=g i := Ordinal.add_sub_cancel_of_le (lo i)
  have F : RelativeChainTop ρ n (t-c) := by
    refine ⟨f,?_,?_,?_⟩
    · intro i j ij
      exact (add_lt_add_iff_left c).1 (by rw [shift,shift]; exact S ij)
    · intro i j ij
      apply (min1_shift p div M (f j) (f i) (pos i)).2.1
      rw [shift,shift]
      exact E i j ij
    · simp [f,last]
  have eq : t-c=t := (Ordinal.sub_le_self _ _).antisymm (least.2 F)
  exact (congrArg (c+·) eq.symm).trans (Ordinal.add_sub_cancel_of_le ct.le)

#print axioms first_relative_wall_witnessed
#print axioms first_relative_component_wall
#print axioms first_wall_lt_triple_source
#print axioms finite_restarts_excluded
#print axioms least_chain_target_absorbs_root
end LogicUnity.CrossRepo.DotRelativeTripleWall
