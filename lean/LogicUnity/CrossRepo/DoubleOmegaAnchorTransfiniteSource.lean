import LogicUnity.CrossRepo.DoubleOmegaAnchorOrdinalSource

/-! The source multiplier below the two anchors supports limit
recursion on *every* countable ordinal, not only finite omega blocks. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def twoAnchorOrdinalRange (m : O) : O→O :=
  Ordinal.limitRecOn m (twoAnchorSourcesRange 0) (fun _ f=>deriv f)
    (fun m _ f=>derivFamily (fun i : Set.Iio m=>f i i.property))

@[simp] theorem twoAnchorOrdinalRange_zero :
    twoAnchorOrdinalRange 0=twoAnchorSourcesRange 0 := by
  simp [twoAnchorOrdinalRange]

@[simp] theorem twoAnchorOrdinalRange_add_one (m : O) :
    twoAnchorOrdinalRange (m+1)=deriv (twoAnchorOrdinalRange m) := by
  simp [twoAnchorOrdinalRange]

theorem twoAnchorOrdinalRange_limit {m : O} (lm : IsSuccLimit m) :
    twoAnchorOrdinalRange m=derivFamily (fun i : Set.Iio m=>twoAnchorOrdinalRange i) := by
  simp [twoAnchorOrdinalRange,Ordinal.limitRecOn_limit _ _ _ _ lm]

private theorem two_anchor_above {a : O} (ea : (ω:O)^a=a) :
    a<doubleOmegaCopies 2 a := by
  have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
  have h : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [h]
  exact A.trans_le le_self_add

private theorem endpoint_of_nonzero (m : O) (mz : m≠0)
    (hR : presents (·≤1) true R) {f : O→O}
    (N : IsNormal f) (E : ∀ i, (ω:O)^(f i)=f i)
    (B : ∀ {a : O}, (ω:O)^a=a → m<a →
      (R 1 a (doubleOmegaCopiesOrdinalSource 2 m a) ↔ a∈Set.range f)) :
    CofinalEndpoint R (doubleOmegaCopiesOrdinalSource 2 m) f m := by
  refine ⟨N,E,?_,B,?_⟩
  · intro a ea _
    exact (two_anchor_above ea).le.trans le_self_add
  · intro a r ea ma ra
    exact double_omega_ordinal_source_short_succ_iff hR (by decide) ea mz ma ra

theorem range_at_limit_iff {m : O} (lm : IsSuccLimit m)
    (N : ∀ j<m, IsNormal (twoAnchorOrdinalRange j)) {a : O} :
    a∈Set.range (twoAnchorOrdinalRange m) ↔ ∀ j<m, a∈Set.range (twoAnchorOrdinalRange j) := by
  rw [twoAnchorOrdinalRange_limit lm,mem_range_derivFamily (fun i : Set.Iio m=>N i i.property)]
  constructor
  · intro H j jm
    exact ⟨a,H ⟨j,jm⟩⟩
  · intro H j
    have S : (j:O)+1<m := by
      rw [←Order.succ_eq_add_one]
      exact lm.isSuccPrelimit.succ_lt j.property
    have F := H ((j:O)+1) S
    rw [twoAnchorOrdinalRange_add_one,mem_range_deriv (N j j.property)] at F
    exact F

theorem two_anchor_transfinite_source_endpoint (hR : presents (·≤1) true R) (m : O) :
    CofinalEndpoint R (doubleOmegaCopiesOrdinalSource 2 m) (twoAnchorOrdinalRange m) m := by
  induction m using Ordinal.limitRecOn with
  | zero=>
    rw [twoAnchorOrdinalRange_zero]
    have E : doubleOmegaCopiesOrdinalSource 2 0=doubleOmegaCopiesSource 2 0 := by
      funext a
      simp [doubleOmegaCopiesOrdinalSource,doubleOmegaCopiesSource]
    rw [E]
    exact two_anchor_sources_endpoint hR 0
  | add_one m prev=>
    rw [twoAnchorOrdinalRange_add_one]
    refine endpoint_of_nonzero _ ((zero_le.trans_lt (lt_add_of_pos_right m (show (0:O)<1 from zero_lt_one))).ne') hR
      (isNormal_deriv (twoAnchorOrdinalRange m)) ?_ ?_
    · intro i
      have F := deriv_fp prev.normal i
      have E := prev.eps (deriv (twoAnchorOrdinalRange m) i)
      rwa [F] at E
    · intro a ea ma
      have eq : doubleOmegaCopiesOrdinalSource 2 (m+1) a=doubleOmegaCopiesOrdinalSource 2 m a+a := by
        simp [doubleOmegaCopiesOrdinalSource,mul_add,add_assoc]
      rw [eq]
      exact (prev.whole_source hR ea (lt_of_le_of_lt le_self_add ma)).trans
        (mem_range_deriv prev.normal).symm
  | limit m lm prev=>
    have N (j : O) (h : j<m) := (prev j h).normal
    have NZ := lm.ne_bot
    have zeroM : 0<m := pos_of_ne_zero NZ
    refine endpoint_of_nonzero _ NZ hR ?_ ?_ ?_
    · rw [twoAnchorOrdinalRange_limit lm]
      exact isNormal_derivFamily (fun j : Set.Iio m=>twoAnchorOrdinalRange j)
    · intro i
      let a := twoAnchorOrdinalRange m i
      have F := (range_at_limit_iff lm N).mp (show a∈Set.range (twoAnchorOrdinalRange m) from ⟨i,rfl⟩)
      obtain ⟨k,hk⟩ := F 0 zeroM
      change (ω:O)^a=a
      rw [←hk]
      exact (prev 0 zeroM).eps k
    · intro a ea ma
      rw [range_at_limit_iff lm N]
      let M := (isNormal_add_right (doubleOmegaCopies 2 a)).comp (isNormal_mul_right (epsilon_pos ea))
      have lo := two_anchor_above ea
      constructor
      · intro H j jm
        exact ((prev j jm).base ea (jm.trans ma)).mp
          (rowOne_between hR le_rfl (lo.le.trans le_self_add) (M.monotone jm.le) H)
      · intro H
        have lim := M.map_isSuccLimit lm
        apply rowOne_right_at_limit hR le_rfl (lo.trans_le le_self_add)
          (fun _ x=>lim.isSuccPrelimit.lt_iff_exists_lt.mp x)
        intro x ax xM
        obtain ⟨j,jm,xj⟩ := (M.lt_iff_exists_lt lm).mp xM
        exact rowOne_between hR le_rfl ax xj.le (((prev j jm).base ea (jm.trans ma)).mpr (H j jm))

/-- Diagonal continuity removes the strict coefficient bound at the
particular diagonal multiplier equal to the source itself. -/
theorem two_anchor_transfinite_diagonal_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopiesOrdinalSource 2 a a) ↔
      a∈Set.range (twoAnchorOrdinalRange a) := by
  have la := epsilon_is_limit ea
  have N j (_ : j<a) := (two_anchor_transfinite_source_endpoint hR j).normal
  rw [range_at_limit_iff la N]
  let M := (isNormal_add_right (doubleOmegaCopies 2 a)).comp (isNormal_mul_right (epsilon_pos ea))
  have lo := two_anchor_above ea
  constructor
  · intro H j ja
    exact ((two_anchor_transfinite_source_endpoint hR j).base ea ja).mp
      (rowOne_between hR le_rfl (lo.le.trans le_self_add) (M.monotone ja.le) H)
  · intro H
    have lim := M.map_isSuccLimit la
    apply rowOne_right_at_limit hR le_rfl (lo.trans_le le_self_add)
      (fun _ x=>lim.isSuccPrelimit.lt_iff_exists_lt.mp x)
    intro x ax xM
    obtain ⟨j,ja,xj⟩ := (M.lt_iff_exists_lt la).mp xM
    exact rowOne_between hR le_rfl ax xj.le (((two_anchor_transfinite_source_endpoint hR j).base ea ja).mpr (H j ja))

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.two_anchor_transfinite_diagonal_iff
