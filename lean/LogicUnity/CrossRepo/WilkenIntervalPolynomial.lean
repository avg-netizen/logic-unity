import LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
import LogicUnity.CrossRepo.WilkenIntervalGamma

/-!
# Exact polynomial collapse under a condition on earlier operands
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad V_normal V_pos V_single base_fixes coord_le)
open HeightStopsTernaryVeblen Wilken2021W22Witness
open WilkenBridgeFiniteArityVeblenMu
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenLocation (ExactWall Agreement)
open DotWilkenHeight (towerID)

noncomputable section
set_option maxHeartbeats 1700000

/- The polynomial comparison is the padded lexicographic argument
of WilkenBridgeFiniteArityVeblenMu.V_exact_theta, with one extra
case for identical coefficients and a smaller final operand. -/
theorem poly_exact_of_earlier {l₀ : List O} {t : O}
    (Eb : (ω:O)^(V (ω ^ ·) l₀ t) = V (ω ^ ·) l₀ t)
    (hlt : V (ω ^ ·) l₀ t < Ω)
    (hcoeff : ∀ c ∈ l₀, c < V (ω ^ ·) l₀ t)
    (ht : t < V (ω ^ ·) l₀ t)
    (earlier : ∀ y < t, theta stdΩ 2 0 (poly l₀ y) < V (ω ^ ·) l₀ t) :
    theta stdΩ 2 0 (poly l₀ t) = V (ω ^ ·) l₀ t := by
  let b := V (ω ^ ·) l₀ t
  have wn : IsNormal (ω ^ · : O → O) := isNormal_opow one_lt_omega0
  have wp : (0:O) < (ω:O)^(0:O) := by simp
  have coeff_lt_Omega : ∀ c ∈ l₀, c < Ω := fun c hc => (hcoeff c hc).trans hlt
  have low : b ≤ theta stdΩ 2 0 (poly l₀ t) :=
    V_le_theta_poly coeff_lt_Omega (ht.trans hlt)
  have Ac : poly l₀ t < Ω^ω := poly_lt_opow_omega coeff_lt_Omega (ht.trans hlt)
  have b1 := (admissible_epsilon Eb).1
  have bp := b1.pos
  have closedPow : ∀ r < b, (ω:O)^r < b := fun r hr =>
    (wn.strictMono hr).trans_eq Eb
  have hull : ∀ {u : O}, C stdΩ 2 0 (poly l₀ t) b u → PolyLt b u := by
    refine polyLt_of_hull bp hlt.le (principal_of_eps Eb) closedPow ?_
    intro ξ ξA Ξ
    obtain ⟨l', y', ll, yy, rfl⟩ := Ξ (ξA.trans Ac)
    let m := max l'.length l₀.length
    let p := List.replicate (m - l'.length) 0 ++ l'
    let q := List.replicate (m - l₀.length) 0 ++ l₀
    have len : p.length = q.length := by
      simp only [p, q, List.length_append, List.length_replicate]; omega
    have PB : ∀ c ∈ p, c < b := by
      intro c hc
      rcases List.mem_append.1 hc with L | L
      · rw [List.eq_of_mem_replicate L]; exact bp
      · exact ll c L
    have QB : ∀ c ∈ q, c < Ω := by
      intro c hc
      rcases List.mem_append.1 hc with L | L
      · rw [List.eq_of_mem_replicate L]; exact Ω₁_pos
      · exact coeff_lt_Omega c L
    have pp : poly p y' = poly l' y' := poly_pad _ _ _
    have qp : poly q t = poly l₀ t := poly_pad _ _ _
    have cmp : poly p y' < poly q t := by rw [pp, qp]; exact ξA
    have T : b = V (ω ^ ·) q t := congrFun (V_pad wn wp (m - l₀.length) l₀).symm t
    rcases (poly_lt_iff_lex len (fun c hc => (PB c hc).trans hlt) QB (yy.trans hlt)
      (ht.trans hlt)).1 cmp with Lex | ⟨U,J⟩
    case inr =>
      have Z := earlier _ J
      rw [← pp,U,show poly q y' = poly l₀ y' from poly_pad _ _ _]
      exact Z
    have Vt : V (ω ^ ·) p (y' + 1) < b := by
      rw [T]
      exact V_lt_of_lexLt wn wp len Lex (fun c hc => T ▸ PB c hc)
        (T ▸ ((principal_of_eps Eb) yy b1))
    have L := theta_poly_le_V_succ (fun c hc => (PB c hc).trans hlt) (yy.trans hlt) (Vt.trans hlt)
    rw [pp] at L
    exact L.trans_lt Vt
  have H : ∀ z, C stdΩ 2 0 (poly l₀ t) b z → z < Ω → z < b := by
    intro z Z zΩ
    have hz : z < Ω^ω := zΩ.trans (by
      simpa only [opow_one] using (isNormal_opow one_lt_Ω₁).strictMono one_lt_omega0)
    obtain ⟨l, y, _, Y, rfl⟩ := hull Z hz
    rw [poly_allzero (poly_lt_Ω₁_implies_allzero zΩ)]
    exact Y
  exact (theta_le_of_candidate (by decide) ⟨hlt, H, poly_mem_C bp hlt.le hcoeff ht⟩).antisymm low

#print axioms poly_exact_of_earlier

end
end LogicUnity.CrossRepo.WilkenInterval
