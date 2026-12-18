import LogicUnity.CrossRepo.DotRelativeTripleWall

namespace LogicUnity.CrossRepo.DotRelativeTripleWallIndex
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel1_laws rel1_refl rel1_le)
open RnCarlson2016Part1Sec2 (AddIndec)
open RnKappaIndex (Min1 IsLh Wall)
open RelativeKappaWallRecurrence RelativeBelowEpsilon
open DotRelativeTripleWall DotWilkenHeight RelativeMinShift

theorem finite_cofinal_mul {d x : O} (p : 0<d) (h : x<d*ω) :
    ∃ n : ℕ,x<d*(n:O) := by
  have hq := (Ordinal.lt_mul_iff_div_lt p.ne').1 h
  obtain ⟨n,e⟩ := Ordinal.lt_omega0.1 hq
  refine ⟨n.succ,(Ordinal.lt_mul_iff_div_lt p.ne').2 ?_⟩
  rw [e,Nat.cast_succ]
  exact lt_add_one _

theorem mul_nat_lt_mul_omega {d : O} (p : 0<d) (n : ℕ) :
    d*(n:O)<d*ω :=
  ((Ordinal.isNormal_mul_right p).strictMono.lt_iff_lt).2 (Ordinal.lt_omega0.2 ⟨n,rfl⟩)

/-- The κ-index of the nth completed repeat is d·n, and its exact wall
is (d·(ω+1))·n. The index shift is the proved divisible-wall law. -/
theorem indexed_finite_repeats {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d)
    (Kd : HasRelKappa ρ d) :
    ∀ n : ℕ, HasRelKappa ρ (d*(n:O)) ∧
      IsLh (rel1 ρ) (relKappa ρ (d*(n:O))) (d*(ω+1)*(n:O)) := by
  let T := d*(ω+1)
  have p := hρ.pos
  have d0 := p.trans H.1
  have K := (relKappa_nextEps hρ H).2
  have B : IsLh (rel1 ρ) (relKappa ρ d) T := K.symm ▸ first_relative_component_wall hρ H
  have D : ρ∣T := (first_relative_wall hρ H).1
  intro n
  induction n with
  | zero => simpa [relKappa_zero] using ⟨hasRelKappa_zero ρ,rel_isLh_zero p⟩
  | succ n ih =>
    obtain ⟨Kn,Bn⟩ := ih
    let u := d*(n:O)
    let c := T*(n:O)
    have C : relLh ρ (relKappa ρ u)=c := relLh_eq_of_isLh Bn
    have Bnd := Bn.boundedReach (rel1_laws p)
    have Wn : Wall (rel1 ρ) c := RnKappaIndex.wall_of_isLh (rel1_laws p) (relKappa_min1 Kn) Bn
    have Dn : ρ∣c := D.trans (dvd_mul_right _ _)
    have D' : ρ∣relLh ρ (relKappa ρ u) := C.symm ▸ Dn
    obtain ⟨H',Eq⟩ := relKappa_add_of_dvd_wall p Kn Bnd D' d d0
    rw [C] at Eq
    have K' := H'.2 Kd
    have B' := (rel_isLh_add_iff_of_dvd_wall p Dn Wn).2 B
    rw [←Eq Kd] at B'
    have E : d*(Nat.succ n:O)=u+d := by simp only [u,Nat.cast_succ,mul_add_one]
    have Ev : d*(ω+1)*(Nat.succ n:O)=c+T := by
      change T*(Nat.succ n:O)=c+T
      rw [Nat.cast_succ,mul_add_one]
    rw [E,Ev]
    exact ⟨K',B'⟩

/-- A previously unknown exact index at the limit of the repeats.
It is beyond the first relative epsilon but requires no later
relative-to-relative order reduction. -/
theorem indexed_limit_of_repeats {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d)
    (Kd : HasRelKappa ρ d) : HasRelKappa ρ (d*ω) ∧
      relKappa ρ (d*ω) = d*(ω+1)*ω := by
  let T := d*(ω+1)
  have p := hρ.pos
  have d0 := p.trans H.1
  have T0 : 0<T := mul_pos d0 (zero_le.trans_lt (lt_add_one _))
  have L : Order.IsSuccLimit (d*ω) := Ordinal.isSuccLimit_mul_right d0 Ordinal.isSuccLimit_omega0
  have all : ∀ i<d*ω,HasRelKappa ρ i := by
    intro i hi
    obtain ⟨n,in'⟩ := finite_cofinal_mul d0 hi
    exact hasRelKappa_of_lt (indexed_finite_repeats hρ H Kd n).1 in'
  refine ⟨hasRelKappa_limit L all,?_⟩
  rw [relKappa_limit_eq_iSup_lh p L all]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro i
    obtain ⟨n,in'⟩ := finite_cofinal_mul d0 i.2
    obtain ⟨Kn,Wn⟩ := indexed_finite_repeats hρ H Kd n
    exact (relLh_lt_relKappa_of_lt p Kn in').le.trans
      ((rel1_le Wn.1).trans (mul_nat_lt_mul_omega T0 n).le)
  · by_contra! low
    obtain ⟨n,less⟩ := finite_cofinal_mul T0 low
    have Q := indexed_finite_repeats hρ H Kd n
    have w := relLh_eq_of_isLh Q.2
    have b := Ordinal.le_iSup (fun i : Set.Iio (d*ω)=>relLh ρ (relKappa ρ i.val))
      ⟨d*(n:O),mul_nat_lt_mul_omega d0 n⟩
    exact less.not_ge (w ▸ b)

#print axioms indexed_finite_repeats
#print axioms indexed_limit_of_repeats
end LogicUnity.CrossRepo.DotRelativeTripleWallIndex
