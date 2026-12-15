import LogicUnity.CrossRepo.ReflectionFirstLongWave

/-! A long wave above an arbitrary old prefix. Only the *new* strip
must have the ordinary canonical row classification. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RelocatedLong

open Ordinal Order PureGameTypes OrdinaryWaveTail OrdinaryWaveFence
open FirstLongWave (pin_bound terminal_fact_from_pushCap)
open TransfiniteWaveInduction (rho D D_mono D_normal D_zero CorrectAt)
open PureTailChart (pushCap)

abbrev O := Ordinal.{0}
noncomputable def src (base : O) : O := D (base+rho)
noncomputable def dst (base : O) : O := D (base+rho*2)

theorem src_lt_dst (base : O) : src base < dst base := by
  apply D_mono
  apply (isNormal_add_right base).strictMono
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  exact lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem positive (base : O) : 0 < src base := by
  change 0 < D (base+rho)
  rw [←D_zero]
  exact D_mono (WaveGeometry.rho_pos.trans_le le_add_self)

private theorem cofinal_prefix {base : O} {x : O} (xe : x < src base) :
    ∃ j, base < j ∧ j < base+rho ∧ IsSuccLimit j ∧ x < D j ∧
      cap j rho=src base ∧ cap j (rho*2)=dst base := by
  obtain ⟨q,qb,xq⟩ := (D_normal.lt_iff_exists_lt (isSuccLimit_add _ WaveGeometry.rho_limit)).mp xe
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
  refine ⟨j,jb,jr,isSuccLimit_add _ (isSuccLimit_add _ isSuccLimit_omega0),xq.trans (D_mono (qr.trans_lt fj)),?_,?_⟩
  · rw [cap,←D_shift,src]
    change D ((base+(r+ω))+rho)=_
    rw [add_assoc,add_omega0_opow rs]
  · rw [cap,←D_shift,dst,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    change D ((base+(r+ω))+(rho+rho))=_
    rw [←add_assoc (base+(r+ω)),add_assoc base (r+ω),add_omega0_opow rs,add_assoc]

theorem chart {base : O}
    (ordinary : ∀ z, D base < z → z < dst base → CorrectAt z)
    (skipS : ∀ ys, ys.getLast?=some (src base) → ¬ Fact ys 1)
    (skipT : ∀ ys, ys.getLast?=some (dst base) → ¬ Fact ys 1)
    (n : ℕ) (pars : Fin n → Point (src base)) :
    Nonempty (LocalFencedChart.{1,1,1} (view Fact (src base) true) (view Fact (dst base) true)
      pars (pushCap (src_lt_dst base) ∘ pars)) := by
  obtain ⟨d,de,pins⟩ := pin_bound (positive base) n pars
  obtain ⟨j,jb,_,jl,dj,e,c⟩ := cofinal_prefix de
  have lift : ∀ (e' c' : O), e'=cap j rho → c'=cap j (rho*2) →
      ∀ (ec : e' < c') (a : Fin n → Point e'),
      (∀ z, D j ≤ z → z < e' → CorrectAt z) → (∀ z, D j ≤ z → z < c' → CorrectAt z) →
      (∀ ys, ys.getLast?=some e' → ¬ Fact ys 1) →
      (∀ ys, ys.getLast?=some c' → ¬ Fact ys 1) →
      (∀ i, (a i).val < D j ∨ (a i).val=e') →
      Nonempty (LocalFencedChart.{1,1,1} (view Fact e' true) (view Fact c' true) a (pushCap ec ∘ a)) := by
    intro e' c' es cs
    subst e' c'
    intro ec a p q skip1 skip2 fixed
    exact ⟨localChart WaveGeometry.rho_limit WaveGeometry.rho_mul_two_limit jl ec
      p q skip1 skip2 OrdinalSplitGame.rho_equiv a fixed⟩
  apply lift (src base) (dst base) e.symm c.symm (src_lt_dst base) pars
  · exact fun z lo hi => ordinary z ((D_mono jb).trans_le lo) (hi.trans (src_lt_dst base))
  · exact fun z lo hi => ordinary z ((D_mono jb).trans_le lo) hi
  · exact skipS
  · exact skipT
  · intro i
    exact (pins i).imp_left (fun p => p.trans_lt dj)

noncomputable def capMap {base : O}
    (ordinary : ∀ z, D base < z → z < dst base → CorrectAt z)
    (skipS : ∀ ys, ys.getLast?=some (src base) → ¬ Fact ys 1)
    (skipT : ∀ ys, ys.getLast?=some (dst base) → ¬ Fact ys 1) :
    Map Fact (src base) (dst base) true :=
  elementary_of_local_charts (view Fact (src base) true) (view Fact (dst base) true)
    (pushCap (src_lt_dst base)) (chart ordinary skipS skipT)

theorem relocated_fact {base : O}
    (ordinary : ∀ z, D base < z → z < dst base → CorrectAt z)
    (skipS : ∀ ys, ys.getLast?=some (src base) → ¬ Fact ys 1)
    (skipT : ∀ ys, ys.getLast?=some (dst base) → ¬ Fact ys 1)
    {xs : List O} {l : ℕ} (head : xs.head?=some (src base)) (last : xs.getLast?=some (dst base))
    (inc : xs.Pairwise (· < ·)) (len : xs.length=l+1) (l2 : 2 ≤ l) : Fact xs l :=
  terminal_fact_from_pushCap (src_lt_dst base) (capMap ordinary skipS skipT) rfl head last inc len l2

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RelocatedLong

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.RelocatedLong.relocated_fact
