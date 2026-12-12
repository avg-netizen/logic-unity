import LogicUnity.Lanes.AstraA6.OlderCopyInvariant

/-! The actual mixed-word and stem traversal appends only even rows.
Every address in those rows is in the fixed small head or at/above
the active owner. This is stronger than the global entry ceiling. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def TerminalTail (d h : ℕ) (P : Pat) : Prop :=
  ∀ z∈P, suitable z.1=false ∧ ∀ x∈z.1,x≤d+2 ∨ h≤x

theorem TerminalTail.append {d h : ℕ} {U V : Pat}
    (a : TerminalTail d h U) (b : TerminalTail d h V) : TerminalTail d h (U++V) := by
  intro z hz
  exact (List.mem_append.mp hz).elim (a z) (b z)

theorem TerminalTail.stems (d h a v k : ℕ) (ha : h≤a) (hv : h≤v) :
    TerminalTail d h (fixedStemRows [d,d+1,d+2,a] 3 v k) := by
  induction k with
  | zero=>simp [TerminalTail,fixedStemRows]
  | succ k ih=>
    rw [fixedStemRows]
    apply ih.append
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨by simp [suitable,escapeLink,escapeAnchor],?_⟩
    intro x hx
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem TerminalTail.pairLink (d h v r : ℕ) (hv : h≤v) :
    TerminalTail d h (pairLinkRows d h v r) := by
  unfold pairLinkRows
  apply TerminalTail.append _ (TerminalTail.stems d h v (v+2) r hv (by omega))
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · refine ⟨by simp [suitable,escapeLink,escapeAnchor],?_⟩
    intro x hx
    simp only [escapeLink,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · refine ⟨by simp [suitable,escapeLink,escapeAnchor],?_⟩
    intro x hx
    simp only [escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega

theorem TerminalTail.mixedPair (d h v : ℕ) (hv : h≤v) (w : List ℕ) :
    TerminalTail d h (mixedPairRows d h v w) := by
  induction w generalizing v with
  | nil=>simp [TerminalTail,mixedPairRows]
  | cons r w ih=>
    rw [mixedPairRows]
    exact (TerminalTail.pairLink d h v r hv).append (ih (v+(2+r)) (by omega))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.TerminalTail.mixedPair
