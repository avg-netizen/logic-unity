-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightGammaNativeMu; 67 of 79 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightGammaStops

/-! # DotWilkenHeightGammaNativeMu

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`native_Gamma_wall_and_mu_of_self_exceeding`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (A)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

private abbrev O := Ordinal.{0}

theorem native_Gamma_wall_and_mu_of_self_exceeding {rows : Rows}
    (hR : presents (·≤2) false rows) (H : (Γ₀:O)<muVal rows Γ₀) :
    lhVal (Γ₀:O)=((Γ₀:O)*Γ₀)*(ω+1)+Γ₀ ∧ muVal rows Γ₀=(Γ₀:O)*ω := by
  let α : O := Γ₀
  let q := α*ω
  let c := α*α*ω
  let b := α*α*(ω+1)
  let d := b+α
  have aa : α<A := RnGammaZero.gamma0_lt_canonicalAnswer
  have ep : (ω:O)^α=α := RnGammaZero.omega0_opow_gamma0
  obtain ⟨a1,ai⟩ := DotAnswerCoreWall.admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have early (β : O) (ba:β<α) (eb:(ω:O)^β=β) : muVal rows β≤β :=
    no_self_exceeding_below_gamma0 hR β ba eb
  have kap : kappaVal rows α=α := (native_epsilon_fixed_through_gamma0 hR (α:=α) le_rfl ep).1
  have hq : q≤muVal rows α := mu_self_exceeds_to_mul_omega hR aa ep H
  have V : nuVal rows α q=c := (nuVal_at_self_exceeding_mul_omega hR aa ep H).trans
    (congrArg (fun x=>x*α*ω) kap)
  have ⟨cb,bd,rc,rb,rd⟩ := first_self_exceeding_G0_diagram hR aa ep H early
  have vd := (nuVal_mem_nuSet hR a1 aa ai hq).1
  have lo : d≤lhVal α := by
    have rr : rows 2 (nuVal rows α q) d := V.symm ▸ rd
    exact ((isLhK_two_lh2_of_mem_compI hR aa vd).2 d rr).trans
      (nuVal_le_lh2_le_lhVal hR a1 aa ai hq).2.1
  have eq : lhVal α=d := by
    apply le_antisymm _ lo
    by_contra! D
    have edge := (laws hR).between (kappaVal_spec hR aa).2.1.1
      (kap.symm ▸ ((show α≤c from by
        calc
          α = α*1*1 := by simp
          _ ≤ α*α*ω := mul_le_mul' (mul_le_mul' le_rfl a1.le) Ordinal.one_lt_omega0.le).trans
            (cb.le.trans (bd.le.trans (lt_add_one d).le)))) (Order.add_one_le_of_lt D)
    rw [kap] at edge
    let Z : Finset O := {c,b,d}
    have cz : c∈Z := by simp [Z]
    have bz : b∈Z := by simp [Z]
    have dz : d∈Z := by simp [Z]
    have zd (x : O) (hx:x∈Z) : x<d+1 := by
      rcases (by simpa [Z] using hx : x=c ∨ x=b ∨ x=d) with rfl|rfl|rfl
      · exact cb.trans (bd.trans (lt_add_one d))
      · exact bd.trans (lt_add_one d)
      · exact lt_add_one d
    obtain ⟨f,F,fb,_⟩ := RnCarlsonIncompressible.covering_lt_of_rowOne hR edge zd
    have L := RnSharpGammaZero.g0_sharp_top_gamma0_sq hR
      (F.1 c cz b bz cb) (F.1 b bz d dz bd) (F.2.2 c cz b bz rc) (F.2.1 b bz d dz rb) (F.2.2 c cz d dz rd)
    have G : α≤(α:O)^(2:O)*(ω+1)+α := le_add_self
    exact (fb d dz).not_ge (G.trans L)
  refine ⟨eq,le_antisymm ?_ hq⟩
  by_contra! nq
  have W : nuWidth rows α ((ω:O)^α)=α*(α+1) := by
    have cap := powerCap_at_base hR aa ep H
    have I : powerWidthIdx rows α α=α+1 := mul_left_cancel₀ ap.ne' cap
    rw [←powerWidthIdx_mul hR aa ep (ep.trans_lt H),I,kap]
  have Q : (ω:O)^(α+1)=q := by rw [Ordinal.opow_add_one,ep]
  have width := nu_width_strict_power_nonterminal hR aa ep (lt_add_one α) (Q.trans_lt nq)
  rw [Q,W] at width
  have e := nuWidth_endpoint hR aa ep nq
  rw [V] at e
  have C : c+α*(α+1)=d := by
    change α*α*ω+α*(α+1)=α*α*(ω+1)+α
    rw [mul_add_one,mul_add_one,add_assoc]
  have lt := ((add_lt_add_iff_left c).2 width).trans_eq e
  rw [C] at lt
  have next := (nuVal_mem_nuSet hR a1 aa ai (Order.add_one_le_of_lt nq)).1.2
  exact lt.not_ge (next.trans_eq eq)

end LogicUnity.CrossRepo.DotWilkenHeight
