import LogicUnity.CrossRepo.WideOuterHeadShift

/-! A stem or capsule never introduces an intermediate
old name. It uses one of its seven already named older
entries, or an address in its new suffix. -/
namespace LogicUnity.CrossRepo.WideOuterHeadTail

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideWarmExit (firstRow)
open LogicUnity.CrossRepo.WideWarmRibbon (X_head)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier (lead)
open LogicUnity.CrossRepo.WideNativeHeadFan (replicas)

def Head.fixed (H : Head) : List ℕ := [H.s,H.t,H.t+1,H.g,H.l,H.l+1,H.p]

def Head.named (H : Head) (x : ℕ) : Prop := x∈H.fixed ∨ H.a≤x

def Head.names (H : Head) (P : Pat) : Prop := ∀ r∈P,∀ x∈r.1,H.named x

theorem Head.first_named (H : Head) {a c : ℕ} (aa : H.a≤a) (ac : a≤c) :
    ∀ x∈(firstRow H.s H.t a c).1,H.named x := by
  intro x hx
  simp only [firstRow,X_head,List.mem_cons,List.not_mem_nil,or_false] at hx
  unfold Head.named
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | (right; omega) | (left; simp [Head.fixed])

theorem Head.lead_named (H : Head) {a c j : ℕ} (aa : H.a≤a) (ac : a≤c) (cj : c≤j) :
    ∀ x∈(lead H.g H.l H.p a c j).1,H.named x := by
  intro x hx
  simp only [lead,List.mem_cons,List.not_mem_nil,or_false] at hx
  unfold Head.named
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | (right; omega) | (left; simp [Head.fixed])

theorem Head.replicas_named (H : Head) {a c : ℕ} (aa : H.a≤a) (ac : a≤c) (q : ℕ) :
    H.names (replicas H.s H.t a c q) := by
  induction q with
  | zero => intro r h; simp [replicas] at h
  | succ q ih =>
    intro r hr x hx
    rw [replicas] at hr
    rcases List.mem_append.mp hr with old|new
    · exact ih r old x hx
    · obtain rfl := List.mem_singleton.mp new
      exact H.first_named aa (by omega) x hx

theorem Head.rows_named (H : Head) {j : ℕ} (aj : H.a≤j) (S : Symbol) : H.names (H.rows j S) := by
  intro r hr x hx
  cases S with
  | first =>
    obtain rfl := List.mem_singleton.mp hr
    exact H.first_named le_rfl aj x hx
  | capsule q =>
    simp only [Head.rows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (rfl|rfl)|old
    · exact H.first_named le_rfl aj x hx
    · exact H.lead_named le_rfl aj (by omega) x hx
    · exact H.replicas_named (a:=j) (c:=j+2) aj (by omega) q r old x hx

theorem Head.tape_named (H : Head) {j : ℕ} (aj : H.a≤j) (w : List Symbol) : H.names (H.tape j w) := by
  induction w generalizing j with
  | nil => intro r h; simp [Head.tape] at h
  | cons s w ih =>
    intro r hr x hx
    rcases List.mem_append.mp hr with first|rest
    · exact H.rows_named aj s r first x hx
    · exact ih (aj.trans (Nat.le_add_right ..)) r rest x hx

end LogicUnity.CrossRepo.WideOuterHeadTail
