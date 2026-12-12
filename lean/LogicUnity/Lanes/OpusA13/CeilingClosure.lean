import LogicUnity.CrossRepo.EarlierPartner
import LogicUnity.CrossRepo.HowardThreshold
import LogicUnity.Lanes.OpusA.ReachGadget

/-! Discharge the partner premise of Unity main's earlier epsilon
ceiling reduction in the additive order-one presentation. -/
namespace LogicUnity.Lanes.OpusA13
open Ordinal Order OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open LogicUnity.CrossRepo LogicUnity.Lanes.OpusA
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- An actual reach to a later epsilon point supplies a specific
internal proper partner with both arcs. -/
theorem ceiling_has_partner (hR : presents (·≤1) true R)
    {r Q : O} (pos : 0<r) (lt : r<Q) (eQ : (ω:O)^Q=Q) (edge : R 1 r Q) :
    let b := r^(ε_ 0)
    r<b ∧ b<Q ∧ b+r<Q ∧ R 1 r (b+r) ∧ R 1 b (b+r) := by
  intro b
  have rIndex := (howard_target_bound hR le_rfl lt eQ edge).1
  have er : (ω:O)^r=r := by rw [←rIndex,omega0_opow_epsilon]
  have e0 : (ω:O)^(ε_ 0)=ε_ 0 := omega0_opow_epsilon _
  have e0r : (ε_ 0 : O)<r :=
    ((isNormal_veblen 1).strictMono pos).trans_eq rIndex
  have P : IsPrincipal (·+·) Q := eQ ▸ isPrincipal_add_omega0_opow _
  have ps (x : O) (h : x<Q) : (ω:O)^x<Q :=
    ((isNormal_opow one_lt_omega0).strictMono h).trans_eq eQ
  have eq : B (r+(ε_ 0)) = b := earlierPartner_power er e0
  have low : b<Q := eq ▸ ps _ (ps _ (P lt (e0r.trans lt)))
  have one : (1:O) ≤ ε_ 0 := (one_lt_omega0.trans (omega_lt_of_epsilon e0)).le
  have rb : r≤b := by
    simpa only [b,opow_one] using opow_le_opow_right pos one
  obtain ⟨p,cap⟩ := earlierPartner_realize hR e0 e0r er
    (rowOne_between hR le_rfl rb low.le edge)
  have bound : b+r<Q := P low lt
  exact ⟨p.2.1,low,bound,rowOne_between hR le_rfl
    (rb.trans le_self_add) bound.le edge,
    (cap.2 _ le_self_add).2 (add_le_add le_rfl le_self_add)⟩

theorem gamma_of_epsilon_ceiling (hR : presents (·≤1) true R)
    {r Q : O} (pos : 0<r) (lt : r<Q) (eQ : (ω:O)^Q=Q) (edge : R 1 r Q) :
    veblen r 0=r ∧ gamma 0≤r := by
  obtain ⟨rb,_,_,ra,pa⟩ := ceiling_has_partner hR pos lt eQ edge
  exact gamma_zero_le_of_gadget hR le_rfl pos rb ra pa

end LogicUnity.Lanes.OpusA13
