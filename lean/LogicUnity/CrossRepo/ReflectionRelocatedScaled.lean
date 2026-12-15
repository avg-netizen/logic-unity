import LogicUnity.CrossRepo.ReflectionScaledFence
import LogicUnity.CrossRepo.ReflectionFirstLongWave

/-! A long wave above an arbitrary old prefix. Only the *new* strip
must have the ordinary canonical row classification. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RelocatedScaled

open Ordinal Order PureGameTypes ScaledCellChart ScaledFence
open FiniteScaleGrid
open FirstLongWave (pin_bound terminal_fact_from_pushCap)
open TransfiniteWaveInduction (rho)
open PureTailChart (pushCap)

abbrev O := Ordinal.{0}
noncomputable def src (n : ℕ) (base : O) : O := grid n (base+rho)
noncomputable def dst (n : ℕ) (base : O) : O := grid n (base+rho*2)

theorem src_lt_dst (n : ℕ) (base : O) : src n base < dst n base := by
  apply (grid_normal n).strictMono
  apply (isNormal_add_right base).strictMono
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  exact lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem positive (n : ℕ) (base : O) : 0 < src n base := by
  change 0 < grid n (base+rho)
  rw [←grid_zero n]
  exact (grid_normal n).strictMono (WaveGeometry.rho_pos.trans_le le_add_self)

private theorem cofinal_prefix {n : ℕ} {base : O} {x : O} (xe : x < src n base) :
    ∃ j, base < j ∧ j < base+rho ∧ IsSuccLimit j ∧ x < grid n j ∧
      cap n j rho=src n base ∧ cap n j (rho*2)=dst n base := by
  obtain ⟨q,qb,xq⟩ := ((grid_normal n).lt_iff_exists_lt (isSuccLimit_add _ WaveGeometry.rho_limit)).mp xe
  let r := q-base
  have qr : q ≤ base+r := by
    rcases le_total base q with old|hi
    · exact (Ordinal.add_sub_cancel_of_le old).ge
    · exact hi.trans le_self_add
  have short : r < rho := by
    rcases le_total base q with old|hi
    · apply (isNormal_add_right base).strictMono.lt_iff_lt.mp
      rwa [Ordinal.add_sub_cancel_of_le old]
    · change q-base < rho
      rw [Ordinal.sub_eq_zero_iff_le.mpr hi]
      exact WaveGeometry.rho_pos
  have ωρ : ω < rho := by
    change ω < ω^(ω:O)
    calc
      ω = ω^(1:O) := (opow_one _).symm
      _ < ω^(ω:O) := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
  have rs : r+ω < rho := (isPrincipal_add_omega0_opow (ω:O)) short ωρ
  let j := base+(r+ω)
  have fj : base+r < j := by
    change base+r < base+(r+ω)
    rw [←add_assoc]
    exact lt_add_of_pos_right _ omega0_pos
  have jb : base < j := (show base ≤ base+r from le_self_add).trans_lt fj
  have jr : j < base+rho := (isNormal_add_right base).strictMono rs
  refine ⟨j,jb,jr,isSuccLimit_add _ (isSuccLimit_add _ isSuccLimit_omega0),xq.trans ((grid_normal n).strictMono (qr.trans_lt fj)),?_,?_⟩
  · rw [cap,←next_grid,src]
    change grid n ((base+(r+ω))+rho)=_
    rw [add_assoc,add_omega0_opow rs]
  · rw [cap,←next_grid,dst,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    change grid n ((base+(r+ω))+(rho+rho))=_
    rw [←add_assoc (base+(r+ω)),add_assoc base (r+ω),add_omega0_opow rs,add_assoc]

theorem chart {n : ℕ} {base : O}
    (ordinary : ∀ z, grid n base < z → z < dst n base → ExactAt n z)
    (skipS : ∀ ys, ys.getLast?=some (src n base) → ¬ Fact ys 1)
    (skipT : ∀ ys, ys.getLast?=some (dst n base) → ¬ Fact ys 1)
    (arity : ℕ) (pars : Fin arity → Point (src n base)) :
    Nonempty (LocalFencedChart.{1,1,1} (view Fact (src n base) true) (view Fact (dst n base) true)
      pars (pushCap (src_lt_dst n base) ∘ pars)) := by
  obtain ⟨d,de,pins⟩ := pin_bound (positive n base) arity pars
  obtain ⟨j,jb,_,jl,dj,e,c⟩ := cofinal_prefix de
  have lift : ∀ (e' c' : O), e'=cap n j rho → c'=cap n j (rho*2) →
      ∀ (ec : e' < c') (a : Fin arity → Point e'),
      (∀ z, grid n j ≤ z → z < e' → ExactAt n z) → (∀ z, grid n j ≤ z → z < c' → ExactAt n z) →
      (∀ ys, ys.getLast?=some e' → ¬ Fact ys 1) →
      (∀ ys, ys.getLast?=some c' → ¬ Fact ys 1) →
      (∀ i, (a i).val < grid n j ∨ (a i).val=e') →
      Nonempty (LocalFencedChart.{1,1,1} (view Fact e' true) (view Fact c' true) a (pushCap ec ∘ a)) := by
    intro e' c' es cs
    subst e' c'
    intro ec a p q skip1 skip2 fixed
    exact ⟨localChart WaveGeometry.rho_limit WaveGeometry.rho_mul_two_limit jl ec
      p q skip1 skip2 OrdinalSplitGame.rho_equiv a fixed⟩
  apply lift (src n base) (dst n base) e.symm c.symm (src_lt_dst n base) pars
  · exact fun z lo hi => ordinary z (((grid_normal n).strictMono jb).trans_le lo) (hi.trans (src_lt_dst n base))
  · exact fun z lo hi => ordinary z (((grid_normal n).strictMono jb).trans_le lo) hi
  · exact skipS
  · exact skipT
  · intro i
    exact (pins i).imp_left (fun p => p.trans_lt dj)

noncomputable def capMap {n : ℕ} {base : O}
    (ordinary : ∀ z, grid n base < z → z < dst n base → ExactAt n z)
    (skipS : ∀ ys, ys.getLast?=some (src n base) → ¬ Fact ys 1)
    (skipT : ∀ ys, ys.getLast?=some (dst n base) → ¬ Fact ys 1) :
    Map Fact (src n base) (dst n base) true :=
  elementary_of_local_charts (view Fact (src n base) true) (view Fact (dst n base) true)
    (pushCap (src_lt_dst n base)) (chart ordinary skipS skipT)

theorem relocated_fact {n : ℕ} {base : O}
    (ordinary : ∀ z, grid n base < z → z < dst n base → ExactAt n z)
    (skipS : ∀ ys, ys.getLast?=some (src n base) → ¬ Fact ys 1)
    (skipT : ∀ ys, ys.getLast?=some (dst n base) → ¬ Fact ys 1)
    {xs : List O} {l : ℕ} (head : xs.head?=some (src n base)) (last : xs.getLast?=some (dst n base))
    (inc : xs.Pairwise (· < ·)) (len : xs.length=l+1) (l2 : 2 ≤ l) : Fact xs l :=
  terminal_fact_from_pushCap (src_lt_dst n base) (capMap ordinary skipS skipT) rfl head last inc len l2

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RelocatedScaled

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RelocatedScaled.relocated_fact
