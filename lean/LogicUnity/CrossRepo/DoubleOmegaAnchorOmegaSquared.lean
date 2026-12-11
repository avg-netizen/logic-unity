import LogicUnity.CrossRepo.DoubleOmegaAnchorOmegaBlocks

/-! Two successive countable limits of source coefficients give
exact admission at two anchors plus a whole omega-square of
source copies. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def atomDerivatives (f : O→O) : ℕ→O→O
  | 0=>f
  | j+1=>deriv (atomDerivatives f j)

noncomputable def twoAnchorBlockSeed : ℕ→O→O
  | 0=>twoAnchorSourcesRange 0
  | k+1=>derivFamily (atomDerivatives (twoAnchorBlockSeed k))

noncomputable abbrev twoAnchorBlockRanges (k j : ℕ) := atomDerivatives (twoAnchorBlockSeed k) j

private theorem zero_block_range (j : ℕ) :
    twoAnchorBlockRanges 0 j=twoAnchorSourcesRange j := by
  induction j with
  | zero=>rfl
  | succ j ih=>change deriv (twoAnchorBlockRanges 0 j)=deriv (twoAnchorSourcesRange j); rw [ih]

private theorem blocks_atom_add (c k j : ℕ) (a : O) :
    doubleOmegaCopiesOmegaBlocks c k (j+1) a=doubleOmegaCopiesOmegaBlocks c k j a+a := by
  simp only [doubleOmegaCopiesOmegaBlocks,Nat.cast_succ,mul_add,mul_one,add_assoc]

private theorem blocks_next (c k : ℕ) (a : O) :
    doubleOmegaCopiesOmegaBlocks c (k+1) 0 a=doubleOmegaCopiesOmegaBlocks c k 0 a+a*ω := by
  simp only [doubleOmegaCopiesOmegaBlocks,Nat.cast_succ,Nat.cast_zero,mul_add,mul_one,mul_zero,add_zero,add_assoc]

private theorem above_block {a : O} (ea : (ω:O)^a=a) (k j : ℕ) :
    a<doubleOmegaCopiesOmegaBlocks 2 k j a := by
  have low := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
  have AB : doubleOmegaAnchor a≤doubleOmegaCopies 2 a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    exact le_self_add
  exact low.trans_le (AB.trans (le_self_add.trans le_self_add))

private theorem atom_endpoint {k : ℕ} (hR : presents (·≤1) true R)
    (base : CofinalEndpoint R (doubleOmegaCopiesOmegaBlocks 2 k 0) (twoAnchorBlockSeed k) 0) :
    ∀ j, CofinalEndpoint R (doubleOmegaCopiesOmegaBlocks 2 k j) (twoAnchorBlockRanges k j) 0 := by
  by_cases zero : k=0
  · subst k
    intro j
    rw [zero_block_range]
    have E : doubleOmegaCopiesOmegaBlocks 2 0 j=doubleOmegaCopiesSource 2 j := by
      funext a
      simp [doubleOmegaCopiesOmegaBlocks,doubleOmegaCopiesSource]
    rw [E]
    exact two_anchor_sources_endpoint hR j
  have kp := Nat.pos_of_ne_zero zero
  intro j
  induction j with
  | zero=>exact base
  | succ j prev=>
    refine ⟨isNormal_deriv _,?_,?_,?_,?_⟩
    · intro i
      have F := deriv_fp prev.normal i
      have E := prev.eps (deriv (twoAnchorBlockRanges k j) i)
      rwa [F] at E
    · intro a ea _
      exact (above_block ea k (j+1)).le
    · intro a ea fa
      rw [blocks_atom_add]
      exact (prev.whole_source hR ea fa).trans (mem_range_deriv prev.normal).symm
    · intro a r ea _ ra
      rw [double_omega_blocks_short_succ_iff hR (by decide) kp (j+1) ea ra]
      constructor
      · intro H p pa
        obtain ⟨d,pd,da,rd,ed,reach⟩ := H p pa
        exact ⟨d,pd,da,epsilon_pos ed,rd,ed,reach⟩
      · intro H p pa
        obtain ⟨d,pd,da,_,rd,ed,reach⟩ := H p pa
        exact ⟨d,pd,da,rd,ed,reach⟩

private theorem next_blocks_range_iff (hR : presents (·≤1) true R) {k : ℕ}
    (H : ∀ j, CofinalEndpoint R (doubleOmegaCopiesOmegaBlocks 2 k j) (twoAnchorBlockRanges k j) 0)
    {a : O} :
    a∈Set.range (twoAnchorBlockSeed (k+1)) ↔ ∀ j, a∈Set.range (twoAnchorBlockRanges k j) := by
  change a∈Set.range (derivFamily (atomDerivatives (twoAnchorBlockSeed k))) ↔ _
  rw [mem_range_derivFamily (fun j=>(H j).normal)]
  constructor
  · intro e j
    exact ⟨a,e j⟩
  · intro e j
    have F : a∈Set.range (deriv (twoAnchorBlockRanges k j)) := e (j+1)
    exact (mem_range_deriv (H j).normal).mp F

theorem two_anchor_block_endpoints (hR : presents (·≤1) true R) :
    ∀ k j, CofinalEndpoint R (doubleOmegaCopiesOmegaBlocks 2 k j) (twoAnchorBlockRanges k j) 0 := by
  intro k
  induction k with
  | zero=>
    intro j
    rw [zero_block_range]
    have E : doubleOmegaCopiesOmegaBlocks 2 0 j=doubleOmegaCopiesSource 2 j := by
      funext a
      simp [doubleOmegaCopiesOmegaBlocks,doubleOmegaCopiesSource]
    rw [E]
    exact two_anchor_sources_endpoint hR j
  | succ k H=>
    apply atom_endpoint hR
    refine ⟨isNormal_derivFamily _,?_,?_,?_,?_⟩
    · intro i
      let a := twoAnchorBlockSeed (k+1) i
      have F : ∀ j, twoAnchorBlockRanges k j a=a :=
        (mem_range_derivFamily (fun j=>(H j).normal)).mp ⟨i,rfl⟩
      have E := (H 0).eps a
      rw [F 0] at E
      exact E
    · intro a ea _
      exact (above_block ea (k+1) 0).le
    · intro a ea ap
      rw [next_blocks_range_iff hR H,blocks_next]
      let B := doubleOmegaCopiesOmegaBlocks 2 k 0 a
      have A : a<B := above_block ea k 0
      let M := (isNormal_add_right B).comp (isNormal_mul_right ap)
      have term (j : ℕ) : doubleOmegaCopiesOmegaBlocks 2 k j a=B+a*(j:O) := by
        simp only [B,doubleOmegaCopiesOmegaBlocks,Nat.cast_zero,mul_zero,add_zero]
      constructor
      · intro reach j
        apply (H j).base ea ap |>.mp
        rw [term]
        exact rowOne_between hR le_rfl (A.le.trans le_self_add) (M.monotone (natCast_lt_omega0 j).le) reach
      · intro all
        have lim := M.map_isSuccLimit isSuccLimit_omega0
        apply rowOne_right_at_limit hR le_rfl (A.trans_le le_self_add) (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xA
        obtain ⟨j,jω,xj⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xA
        obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jω
        have Rn := ((H n).base ea ap).mpr (all n)
        rw [term] at Rn
        exact rowOne_between hR le_rfl ax xj.le Rn
    · intro a r ea _ ra
      rw [double_omega_blocks_short_succ_iff hR (by decide) (Nat.succ_pos _) 0 ea ra]
      constructor
      · intro J p pa
        obtain ⟨d,pd,da,rd,ed,reach⟩ := J p pa
        exact ⟨d,pd,da,epsilon_pos ed,rd,ed,reach⟩
      · intro J p pa
        obtain ⟨d,pd,da,_,rd,ed,reach⟩ := J p pa
        exact ⟨d,pd,da,rd,ed,reach⟩

noncomputable def twoAnchorOmegaSquaredRange : O→O :=
  derivFamily twoAnchorBlockSeed

theorem two_anchor_omega_squared_range_iff (hR : presents (·≤1) true R) (a : O) :
    a∈Set.range twoAnchorOmegaSquaredRange ↔ ∀ k, a∈Set.range (twoAnchorBlockSeed k) := by
  have N (k : ℕ) : IsNormal (twoAnchorBlockSeed k) := (two_anchor_block_endpoints hR k 0).normal
  rw [twoAnchorOmegaSquaredRange,mem_range_derivFamily N]
  constructor
  · intro H k
    exact ⟨a,H k⟩
  · intro H k
    have F := (mem_range_derivFamily (fun j=>(two_anchor_block_endpoints hR k j).normal)).mp (H (k+1)) 0
    exact F

theorem two_anchor_omega_squared_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a+(a*ω)*ω) ↔ a∈Set.range twoAnchorOmegaSquaredRange := by
  rw [two_anchor_omega_squared_range_iff hR]
  let B := doubleOmegaCopies 2 a
  have ap := epsilon_pos ea
  have Gp : 0<a*ω := mul_pos ap omega0_pos
  have low : a<B := by simpa [doubleOmegaCopiesOmegaBlocks] using above_block ea 0 0
  let M := (isNormal_add_right B).comp (isNormal_mul_right Gp)
  have cut (k : ℕ) : doubleOmegaCopiesOmegaBlocks 2 k 0 a = B+(a*ω)*(k:O) := by
    simp [B,doubleOmegaCopiesOmegaBlocks]
  constructor
  · intro H k
    apply ((two_anchor_block_endpoints hR k 0).base ea ap).mp
    rw [cut]
    exact rowOne_between hR le_rfl (low.le.trans le_self_add) (M.monotone (natCast_lt_omega0 k).le) H
  · intro H
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl (low.trans_le le_self_add) (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xA
    obtain ⟨k,kω,xk⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xA
    obtain ⟨j,rfl⟩ := Ordinal.lt_omega0.mp kω
    have G := ((two_anchor_block_endpoints hR j 0).base ea ap).mpr (H j)
    rw [cut] at G
    exact rowOne_between hR le_rfl ax xk.le G

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.two_anchor_omega_squared_iff
