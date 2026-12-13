import LogicUnity.Lanes.AstraA8.HistoryWorldPayments
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

/-! The canonical payment at a cut adds precisely the missing named
addresses up through that cut, including any intervening non-receiver
names needed for Horizon. The exact tests are sequential. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ Δ : List ℕ} {W : Pat} {q : R} {n p x : ℕ}

def Due (Γ : List ℕ) (q : R) (p : ℕ) : List ℕ :=
  q.1.filter (fun x=>decide (3≤x ∧ x≤p ∧ x∉Γ))

def Paid (Γ : List ℕ) (q : R) (p : ℕ) : List ℕ := (Due Γ q p).reverse++Γ

theorem due_mem : x∈Due Γ q p ↔ x∈q.1 ∧ 3≤x ∧ x≤p ∧ x∉Γ := by simp [Due]

theorem paid_past (row : x∈q.1) (lo : 3≤x) (le : x≤p) : x∈Paid Γ q p := by
  by_cases saved : x∈Γ
  · exact List.mem_append_right _ saved
  exact List.mem_append_left _ (List.mem_reverse.mpr (due_mem.mpr ⟨row,lo,le,saved⟩))

theorem paid_contains : Γ ⊆ Paid Γ q p := fun _ h=>List.mem_append_right _ h

theorem paid_horizon (h : Horizon Γ q) : Horizon (Paid Γ q p) q := by
  intro y my ly no x mx
  by_contra! ge
  have past : p<y := by
    by_contra! le
    exact no (paid_past my ly le)
  rcases List.mem_append.mp mx with add|old
  · have lim := (due_mem.mp (List.mem_reverse.mp add)).2.2.1
    omega
  exact ge.not_gt (h _ my ly (fun m=>no (paid_contains m)) _ old)

/-- Among supersets of the old saves satisfying Horizon and containing
p, these are necessary addresses. This does not imply semantic
weakening from an arbitrary enlarged world. -/
theorem paid_minimal (incl : Γ⊆Δ) (h : Horizon Δ q) (target : p∈Δ) :
    Paid Γ q p ⊆ Δ := by
  intro x mx
  rcases List.mem_append.mp mx with add|old
  · obtain ⟨row,lo,le,_⟩ := due_mem.mp (List.mem_reverse.mp add)
    by_contra no
    exact le.not_gt (h _ row lo no _ target)
  exact incl old

theorem plan_iff_paid (u : Real Γ W) (s : Tape W)
    (v : RowAt n q) (h : Horizon Γ q) (pW : p≤W.length) :
    Worlds.Plan Tape W Γ (Due Γ q p) ↔ Real (Paid Γ q p) W := by
  apply u.plan_iff s.1 (clean_stable s.1 s.2)
  · exact v.increasing.filter _
  intro x hx
  obtain ⟨m,lo,le,no⟩ := due_mem.mp hx
  exact ⟨lo,le.trans pW,h _ m lo no⟩

/-- An arbitrary-width moving obstruction with every missing image
below the paid cut now admits ordinary saved-support descent. -/
theorem Obstruction.pay_and_descend_labeled (o : Obstruction Γ W q) (h : Horizon Γ q)
    (s : Tape W) (pW : p≤W.length)
    (cover : ∀ t∈spanRows W q, src t<cutLo q → cutLo q<act q (src t) → act q (src t)≤p)
    (plan : Worlds.Plan Tape W Γ (Due Γ q p)) :
    ∃ g Z r, Carries (Paid Γ q p) g ∧ Obstruction ((Paid Γ q p).map g) Z r ∧
      Horizon ((Paid Γ q p).map g) r ∧ weight ((Paid Γ q p).map g) r<weight (Paid Γ q p) q := by
  have row := rowAt_last o.2.2.tape.1
  have u := (plan_iff_paid o.1 s row h pW).mp plan
  have b : Obstruction (Paid Γ q p) W q :=
    ⟨u,fun x m lo le=>paid_contains (o.2.1 x m lo le),o.2.2⟩
  apply b.descend_labeled (paid_horizon h)
  rintro ⟨t,mt,before,after,no⟩
  have hi := o.moving.1
  have lo : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
  have inQ := (act_old row before (by omega) (by omega)).2
  exact no (paid_past inQ (by omega) (cover _ mt before after))

theorem Obstruction.pay_and_descend (o : Obstruction Γ W q) (h : Horizon Γ q)
    (s : Tape W) (pW : p≤W.length)
    (cover : ∀ t∈spanRows W q, src t<cutLo q → cutLo q<act q (src t) → act q (src t)≤p)
    (plan : Worlds.Plan Tape W Γ (Due Γ q p)) :
    ∃ Δ Z r, Obstruction Δ Z r ∧ Horizon Δ r ∧ weight Δ r<weight (Paid Γ q p) q := by
  obtain ⟨g,Z,r,_,b,h,lt⟩ := o.pay_and_descend_labeled h s pW cover plan
  exact ⟨(Paid Γ q p).map g,Z,r,b,h,lt⟩

namespace PaymentExample
open Unbounded.Example

local macro "syntax_tape" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide⟩)

local macro "add_node" u:term : tactic =>
  `(tactic| exact Worlds.Real.cons policy $u (by decide)
    (simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) (by syntax_tape))

theorem dense_middle : Real [5,4,3] P₅ := by
  have u₀ : Real [] base := ⟨by decide,(ranked_iff_acc
    (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have u₁ : Real [3] P₃ := by add_node u₀
  have u₂ : Real [4,3] P₄ := by add_node u₁
  add_node u₂

/-- The two actual receivers are 8 and 9, but the canonical horizon
requires paying the intervening caller slot 7 as well. Save 6 is not
needed. The exact sequential plan is inhabited. -/
theorem two_receivers_three_saves :
    Due [5,4,3] tag 9=[7,8,9] ∧ ¬Horizon [9,8,5,4,3] tag ∧
    Worlds.Plan Tape P₉ [5,4,3] [7,8,9] := by
  have s : Tape P₉ := by syntax_tape
  have t : Tape (P₉++[tag]) := by syntax_tape
  have u₆ : Real [5,4,3] P₆ := by
    apply Worlds.Real.extend policy dense_middle
    · exact simple_row (Or.inl (by decide)) (by unfold Clear;decide)
    · syntax_tape
  have u₇ : Real [7,5,4,3] P₇ := by add_node u₆
  have u₈ : Real [8,7,5,4,3] P₈ := by add_node u₇
  have u₉ : Real [9,8,7,5,4,3] P₉ := by add_node u₈
  have canonical : Real (Paid [5,4,3] tag 9) P₉ := u₉
  have checks := (plan_iff_paid two_fresh.1 s (rowAt_last t.1) two_fresh.2.2.2.1
    (by decide : 9≤P₉.length)).mpr canonical
  exact ⟨by decide,by unfold Horizon;decide,checks⟩

#print axioms two_receivers_three_saves
end PaymentExample

#print axioms paid_horizon
#print axioms paid_minimal
#print axioms plan_iff_paid
#print axioms Obstruction.pay_and_descend_labeled
#print axioms Obstruction.pay_and_descend
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
