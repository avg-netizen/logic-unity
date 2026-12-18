import LogicUnity.CrossRepo.DotRelativeSecondEpsilon

namespace LogicUnity.CrossRepo.DotRelativeSecondEpsilonTriple
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le_rel1 rel1_refl admissible_epsilon)
open RnCarlson2016Part1Sec2 (AddIndec)
open RnKappaIndex (Min1 IsLh)
open RnChainVeblenCube
open DotWilkenHeight RelativeMinShift
open RelativeKappaWallRecurrence RelativeBelowEpsilon
open DotRelativeWitnessedRecurrence DotRelativeTripleWall DotRelativeSecondEpsilon

/-- The extra additive factor pays for the one exceptional, long wall.
The bound is uniform through the complete interval below the second ε. -/
theorem bounds_below_secondEps {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) :
    let B := d*(ω+1)+1
    ∀ i<e, relKappa ρ i≤B*(ω:O)^i ∧ relLh ρ (relKappa ρ i)<B*(ω:O)^(i+1) := by
  let B := d*(ω+1)+1
  have B0 : 0<B := zero_le.trans_lt (lt_add_one _)
  have data : ∀ i<e,RecData ρ i := fun i h=>secondEps_data_below hρ H J h
  change ∀ i < e, relKappa ρ i≤B*(ω:O)^i ∧ relLh ρ (relKappa ρ i)<B*(ω:O)^(i+1)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro ie
    have K : relKappa ρ i≤B*(ω:O)^i := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit i with rfl|⟨j,rfl⟩|lim
      · rw [relKappa_zero]; exact zero_le
      · rw [Order.succ_eq_add_one] at ie ⊢
        have ji : j<j+1 := lt_add_one _
        have je := ji.trans ie
        have dj := data j je
        rw [relKappa_succ hρ.pos dj.1 dj.2.1]
        exact Order.add_one_le_of_lt (ih j ji je).2
      · rw [relKappa_limit lim (fun j ji=>(data j (ji.trans ie)).1)]
        apply Ordinal.iSup_le
        intro j
        exact (ih j.val j.2 (j.2.trans ie)).1.trans (mul_le_mul_right
          ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone j.2.le) B)
    refine ⟨K,?_⟩
    have posX := mul_pos B0 (Ordinal.opow_pos i Ordinal.omega0_pos)
    have step : B*(ω:O)^(i+1)=(B*(ω:O)^i)*ω := by
      rw [opow_add_one,mul_assoc]
    by_cases id : i=d
    · subst i
      have dK := (relKappa_nextEps hρ H).2
      have eq := relLh_eq_of_isLh (first_relative_component_wall hρ H)
      rw [dK,eq]
      have le : B≤B*(ω:O)^(d+1) := by
        conv_lhs => rw [←mul_one B]
        exact mul_le_mul_right ((Order.one_le_iff_pos.2 (Ordinal.opow_pos _ omega0_pos))) B
      exact (lt_add_one _).trans_le le
    · have two : (B*(ω:O)^i)*2 < B*(ω:O)^(i+1) := by
        rw [step]
        exact (mul_lt_mul_iff_right₀ posX).2 (Ordinal.lt_omega0.2 ⟨2,by simp⟩)
      rcases short_below_secondEps_except hρ H J ie id with eq|lt
      · rw [eq]
        exact K.trans_lt (by rw [step]; simpa using (mul_lt_mul_iff_right₀ posX).2 one_lt_omega0)
      · apply lt.trans_le
        exact (add_le_add K K).trans (by rw [←Ordinal.mul_two]; exact two.le)

theorem scale_lt_secondEps {ρ d e : O} (H : NextEps ρ d) (J : NextEps d e) :
    d*(ω+1)+1<e := by
  have om : (ω:O)<d := by
    rw [←Ordinal.opow_one (ω:O)]
    exact ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).2 (admissible_epsilon H.2.1).1).trans_eq H.2.1
  have om1 := (eps_isSuccLimit H.2.1).add_one_lt om
  have B := eps_mul_lt J.2.1 J.1 (om1.trans J.1)
  exact (eps_isSuccLimit J.2.1).add_one_lt B

theorem walls_lt_secondEps {ρ d e i : O} (hρ : AddIndec ρ) (H : NextEps ρ d)
    (J : NextEps d e) (ie : i<e) : relLh ρ (relKappa ρ i)<e :=
  ((bounds_below_secondEps hρ H J i ie).2).trans
    (eps_mul_lt J.2.1 (scale_lt_secondEps H J)
      (eps_opow_lt J.2.1 ((eps_isSuccLimit J.2.1).add_one_lt ie)))

theorem kappa_at_secondEps {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d)
    (J : NextEps d e) : HasRelKappa ρ e ∧ relKappa ρ e=e := by
  have L := eps_isSuccLimit J.2.1
  have all : ∀ i<e,HasRelKappa ρ i := fun i h=>(secondEps_data_below hρ H J h).1
  have E := hasRelKappa_limit L all
  refine ⟨E,le_antisymm ?_ (le_relKappa E)⟩
  rw [relKappa_limit_eq_iSup_lh hρ.pos L all]
  exact Ordinal.iSup_le fun i=>(walls_lt_secondEps hρ H J i.2).le

theorem chainTop_one_iff {ρ t : O} (p : 0<ρ) :
    RelativeChainTop ρ 1 t ↔ ∃ a b,Triple ρ a b t := by
  constructor
  · rintro ⟨f,m,g,top⟩
    have E : nativeChainLast (n:=1)=(2:Fin 3) := by apply Fin.ext; rfl
    rw [E] at top
    exact ⟨f 0,f 1,m (by decide : (0:Fin 3)<1),(m (by decide : (1:Fin 3)<2)).trans_eq top,
      g 0 1 (by decide),top ▸ g 1 2 (by decide)⟩
  · rintro ⟨a,b,ab,bt,ab2,bt2⟩
    let f : Fin 3→O := ![a,b,t]
    refine ⟨f,?_,?_,?_⟩
    · intro i j ij
      have hat : a<t := ab.trans bt
      fin_cases i <;> fin_cases j <;> simp_all [f]
    · intro i j ij
      have hat : DotAnswerCoreWall.rel2 ρ a t := relative_second_trans p ab2 bt2
      fin_cases i <;> fin_cases j <;> simp_all [f,rel2_refl]
    · rfl

/-- The next chain length cannot occur in a component before the
second epsilon: a short component would reflect a least triple down,
and the only long exception has exactly the known first-pair wall. -/
theorem secondEps_le_triple_source {ρ d e a b t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (F : Triple ρ a b t) : e≤a := by
  by_contra! ae
  have p := hρ.pos
  have K := kappa_at_secondEps hρ H J
  have Me : Min1 (rel1 ρ) e := K.2 ▸ relKappa_min1 K.1
  have te : t<e := by
    by_contra! et
    exact no_rel1_across_min1 Me ae et (relative_first_trans p
      (rel2_le_rel1 F.2.2.1) (rel2_le_rel1 F.2.2.2))
  let X := {z : O | RelativeChainTop ρ 1 z}
  have nt : t∈X := (chainTop_one_iff p).2 ⟨a,b,F⟩
  have lm : IsLeast X (sInf X) := ⟨csInf_mem ⟨t,nt⟩,fun _ m=>csInf_le' m⟩
  let z := sInf X
  have ze : z<e := (lm.2 nt).trans_lt te
  let c := relRoot ρ z
  have reach := relRoot_reaches ρ z
  have M := relRoot_minimal (b:=z) p
  have abs := least_chain_target_absorbs_root p lm
  have long : rel1 ρ c (c+c) := relative_first_between le_self_add
    (((add_le_add_iff_left c).2 (rel1_le reach)).trans_eq abs) reach
  obtain ⟨i,ic,I⟩ := exists_isKappaIndex_of_min1 M
  have Kc := relKappa_eq_of_isKappaIndex I
  have ie : i<e := (ic.trans (rel1_le reach)).trans_lt ze
  by_cases id : i=d
  · have cd : c=d := Kc.symm.trans (id.symm ▸ (relKappa_nextEps hρ H).2)
    have rz : d*(ω+1)<z := by
      obtain ⟨x,y,R⟩ := (chainTop_one_iff p).1 lm.1
      exact (first_wall_lt_triple_source hρ H R).trans (R.1.trans R.2.1)
    exact rz.not_ge ((first_relative_component_wall hρ H).2 (cd ▸ reach))
  · have data := secondEps_data_below hρ H J ie
    have L' : rel1 ρ (relKappa ρ i) (relKappa ρ i+relKappa ρ i) := by rw [Kc]; exact long
    have h := (relLh_spec p data.2.1).2 L'
    rcases short_below_secondEps_except hρ H J ie id with eq|lt
    · rw [eq,Kc] at h
      obtain ⟨x,y,R⟩ := (chainTop_one_iff p).1 lm.1
      have zp := (zero_le.trans_lt (R.1.trans R.2.1))
      exact (lt_add_of_pos_right _ (relRoot_pos p zp)).not_ge h
    · exact lt.not_ge h

#print axioms bounds_below_secondEps
#print axioms kappa_at_secondEps
#print axioms secondEps_le_triple_source
end LogicUnity.CrossRepo.DotRelativeSecondEpsilonTriple
