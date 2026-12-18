import LogicUnity.CrossRepo.RelativeBelowEpsilon
import LogicUnity.CrossRepo.DotWilkenHeightTerminalRank
import LogicUnity.CrossRepo.DotWilkenHeightCapCriterion

/-!
# Pure consequences of the relative structure below the next epsilon number (A = C, link 3)

For an epsilon index `α < A` with `μ_α = ω^η` and `l` the least epsilon number above `α`:

* `relative_position_lt`: a relative position whose root has relative index `< j` (`j < l`)
  lies below `α * ω^j`.
* `terminalCap_lt_of_mu_lt_nextEps`: if `μ_α < l` then
  `terminalCap rows α η < α * ω^(α*(η+1)) < l`.
* `wall_lt_eps_of_mu_lt_nextEps`: if `μ_α < l` then `lhVal α` lies below every epsilon number
  above `κ_α` (the wall stays below the next epsilon number above `κ_α`).
* `kappa_fixed_of_charts_below_nextEps`: if every epsilon `β < α` has `μ_β` below the next
  epsilon number above `β`, then `κ_α = α`.
-/

namespace LogicUnity.CrossRepo.RelativeBelowEpsilonCaps

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon tower)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnKappaIndex (Min1 IsLh)
open RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.DotWilkenHeight (terminalCap terminal_rank_window relRoot relRoot_reaches
  relRoot_minimal relativeIndex wall_lt_caps_multiplier initial_terminal_caps_envelope)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence
open LogicUnity.CrossRepo.RelativeBelowEpsilon

theorem addIndec_of_eps {α : O} (ep : (ω : O) ^ α = α) : AddIndec α :=
  ⟨zero_lt_one.trans (admissible_epsilon ep).1, fun _ _ ha hb => eps_add_lt ep ha hb⟩

/-- A relative position whose root has relative index below `j < l` lies below `ρ * ω^j`. -/
theorem relative_position_lt {ρ l j b : O} (hρ : AddIndec ρ) (hl : NextEps ρ l) (jl : j < l)
    (hj : relativeIndex ρ (relRoot ρ b) < Ordinal.lift.{1} j) : b < ρ * (ω : O) ^ j := by
  obtain ⟨ξ, -, K⟩ := exists_isKappaIndex_of_min1 (relRoot_minimal (ρ := ρ) (b := b) hρ.pos)
  have I := (isKappaIndex_iff_relativeIndex.1 K).2
  rw [I] at hj
  have ξj : ξ < j := Ordinal.lift_lt.1 hj
  have E := relKappa_eq_of_isKappaIndex K
  have ξl := ξj.trans jl
  obtain ⟨-, Bd⟩ := has_below_nextEps hρ hl ξl
  have L := relLh_spec hρ.pos Bd
  rw [E] at L
  have bL : b ≤ relLh ρ (relRoot ρ b) := L.2 (relRoot_reaches ρ b)
  have R := (bounds_below_nextEps hρ hl ξ ξl).2
  rw [E] at R
  exact (bL.trans_lt R).trans_le (mul_le_mul_right
    (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.add_one_le_of_lt ξj)) ρ)

/-- **Terminal caps below the next epsilon number.** -/
theorem terminalCap_lt_of_mu_lt_nextEps {rows : Rows} (hR : presents (·≤2) false rows)
    {α η l : O} (aa : α < A) (ep : (ω : O) ^ α = α) (hl : NextEps α l)
    (h : (ω : O) ^ η = muVal rows α) (hμ : muVal rows α < l) :
    terminalCap rows α η < α * (ω : O) ^ (α * (η + 1)) ∧ α * (ω : O) ^ (α * (η + 1)) < l := by
  have ηl : η < l :=
    (Ordinal.right_le_opow η Ordinal.one_lt_omega0).trans_lt (h.trans_lt hμ)
  have jl : α * (η + 1) < l :=
    eps_mul_lt hl.2.1 hl.1 ((eps_isSuccLimit hl.2.1).add_one_lt ηl)
  obtain ⟨_, _, _, _, W⟩ := terminal_rank_window hR aa ep h
  exact ⟨relative_position_lt (addIndec_of_eps ep) hl jl W,
    eps_mul_lt hl.2.1 hl.1 (eps_opow_lt hl.2.1 jl)⟩

/-- **Walls below the next epsilon number.** If `μ_α` is below the next epsilon number `l`
above `α`, the wall `lhVal α` is below every epsilon number above `κ_α`. -/
theorem wall_lt_eps_of_mu_lt_nextEps {rows : Rows} (hR : presents (·≤2) false rows)
    {α l l' : O} (aa : α < A) (ep : (ω : O) ^ α = α) (hl : NextEps α l)
    (hμ : muVal rows α < l) (e' : (ω : O) ^ l' = l') (kl : kappaVal rows α < l') :
    lhVal α < l' := by
  obtain ⟨γ, -, hγ⟩ := muVal_exists_opow hR aa ep
  obtain ⟨C, Cl⟩ := terminalCap_lt_of_mu_lt_nextEps hR aa ep hl hγ.symm hμ
  have W := wall_lt_caps_multiplier hR aa ep hγ.symm C
  have ll' : l ≤ l' := nextEps_le hl ((le_kappaVal hR aa).trans_lt kl) e'
  have M := Cl.trans_le ll'
  have lim := eps_isSuccLimit e'
  exact W.trans (eps_mul_lt e' kl (eps_opow_lt e' (eps_opow_lt e' (lim.add_one_lt M))))

/-- The bound `β * ω^(β * (μ_β + 1))` dominates every terminal cap of `β`. -/
private theorem cap_le_K {rows : Rows} (hR : presents (·≤2) false rows)
    {β η l : O} (ba : β < A) (eb : (ω : O) ^ β = β) (hl : NextEps β l)
    (h : (ω : O) ^ η = muVal rows β) (hμ : muVal rows β < l) :
    terminalCap rows β η < β * (ω : O) ^ (β * (muVal rows β + 1)) ∧
      β * (ω : O) ^ (β * (muVal rows β + 1)) < l := by
  have ηm : η ≤ muVal rows β := (Ordinal.right_le_opow η Ordinal.one_lt_omega0).trans_eq h
  have C := (terminalCap_lt_of_mu_lt_nextEps hR ba eb hl h hμ).1
  refine ⟨C.trans_le (mul_le_mul_right (Ordinal.opow_le_opow_right Ordinal.omega0_pos
    (mul_le_mul_right (add_le_add ηm le_rfl) β)) β), ?_⟩
  exact eps_mul_lt hl.2.1 hl.1 (eps_opow_lt hl.2.1
    (eps_mul_lt hl.2.1 hl.1 ((eps_isSuccLimit hl.2.1).add_one_lt hμ)))

/-- **κ fixes every epsilon index up to the first chart that reaches the next epsilon number.**
If every epsilon number `β < α` has `μ_β` below the least epsilon number above `β`, then
`κ_α = α`. -/
theorem kappa_fixed_of_charts_below_nextEps {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α < A) (ep : (ω : O) ^ α = α)
    (early : ∀ β < α, (ω : O) ^ β = β → ∀ l, NextEps β l → muVal rows β < l) :
    kappaVal rows α = α := by
  have lim := eps_isSuccLimit ep
  apply (RnAnswerCoreReduction.kappaVal_eq_self_iff hR lim aa).2
  intro s sa
  -- every epsilon `β ≤ s` has its next epsilon number at most `α`
  have nα : ∀ β ≤ s, (ω : O) ^ β = β → ∀ l, NextEps β l → l ≤ α :=
    fun β bs _ l hl => nextEps_le hl (bs.trans_lt sa) ep
  let K : O → O := fun β => β * (ω : O) ^ (β * (muVal rows β + 1))
  have bound : ∃ M < α, ∀ β ≤ s, (ω : O) ^ β = β → ∀ η, (ω : O) ^ η = muVal rows β →
      terminalCap rows β η < M := by
    by_cases P : ∃ β₀ ≤ s, (ω : O) ^ β₀ = β₀ ∧ ∀ l, NextEps β₀ l → s < l
    · obtain ⟨β₀, b₀s, e₀, big⟩ := P
      obtain ⟨l₀, hl₀⟩ := exists_nextEps β₀
      have b₀a := b₀s.trans_lt sa
      obtain ⟨γ₀, -, hγ₀⟩ := muVal_exists_opow hR (b₀a.trans aa) e₀
      have K₀ : K β₀ < α :=
        ((cap_le_K hR (b₀a.trans aa) e₀ hl₀ hγ₀.symm
          (early β₀ b₀a e₀ l₀ hl₀)).2).trans_le (nα β₀ b₀s e₀ l₀ hl₀)
      refine ⟨s + K β₀, eps_add_lt ep sa K₀, ?_⟩
      intro β bs eb η h
      have ba := bs.trans_lt sa
      obtain ⟨l, hl⟩ := exists_nextEps β
      have cap := cap_le_K hR (ba.trans aa) eb hl h (early β ba eb l hl)
      rcases lt_trichotomy β β₀ with lt | rfl | gt
      · have : l ≤ β₀ := nextEps_le hl lt e₀
        exact (cap.1.trans (cap.2.trans_le (this.trans b₀s))).trans_le le_self_add
      · exact cap.1.trans_le le_add_self
      · exact absurd ((nextEps_le hl₀ gt eb).trans bs) (not_le.2 (big l₀ hl₀))
    · push Not at P
      refine ⟨s, sa, ?_⟩
      intro β bs eb η h
      have ba := bs.trans_lt sa
      obtain ⟨l, hl, ls⟩ := P β bs eb
      exact ((cap_le_K hR (ba.trans aa) eb hl h (early β ba eb l hl)).1.trans
        ((cap_le_K hR (ba.trans aa) eb hl h (early β ba eb l hl)).2)).trans_le ls
  obtain ⟨M, Ma, small⟩ := bound
  have E := initial_terminal_caps_envelope hR (sa.trans aa) small s le_rfl
  have a1 := (admissible_epsilon ep).1
  have C : (ω : O) ^ (M + 1) + s + 1 < α :=
    eps_add_lt ep (eps_add_lt ep (eps_opow_lt ep (eps_add_lt ep Ma a1)) sa) a1
  exact E.trans (eps_opow_lt ep (eps_opow_lt ep C))

#print axioms relative_position_lt
#print axioms terminalCap_lt_of_mu_lt_nextEps
#print axioms wall_lt_eps_of_mu_lt_nextEps
#print axioms kappa_fixed_of_charts_below_nextEps
end LogicUnity.CrossRepo.RelativeBelowEpsilonCaps
