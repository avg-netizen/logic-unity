import LogicUnity.Lanes.AstraA6.FirstLimitBoundary
import LogicUnity.Lanes.AstraA6.FirstLimitCompletion

/-! Certificates for the copied rows at the boundaries of the recursive trace. -/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA.Named LogicUnity.Lanes.AstraA.Relocation

private def readyRow (k : ℕ) (r : Row × ℕ) : Prop :=
  r.1 ≠ [] ∧ fromEnd r.1 3 < k+1 ∧
    (suitable r.1 = true → r.2 < r.1.length ∧ r.1.getD r.2 0 < k+1)

private instance (k : ℕ) (r : Row × ℕ) : Decidable (readyRow k r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ (_ → _ ∧ _)))

def completionReadyCheck (p : Pat) : Prop :=
  p[0]? = some ([0,1,2],1) ∧ ∀ i : Fin p.length, readyRow i p[i]

instance (p : Pat) : Decidable (completionReadyCheck p) := by
  unfold completionReadyCheck
  infer_instance

theorem completionReady_of_check {p : Pat} (h : completionReadyCheck p) : CompletionReady p := by
  refine ⟨h.1, ?_⟩
  intro k r hr
  have hk : k < p.length := (List.getElem?_eq_some_iff.mp hr).choose
  rw [List.getElem?_eq_getElem hk] at hr
  cases hr
  exact h.2 ⟨k,hk⟩

private theorem ready_snoc {p : Pat} {r : Row × ℕ} (hp : CompletionReady p)
    (hr : readyRow p.length r) : CompletionReady (p ++ [r]) := by
  have hpos : 0 < p.length := (List.getElem?_eq_some_iff.mp hp.first).choose
  constructor
  · rw [List.getElem?_append_left hpos]
    exact hp.first
  · intro k s hk
    by_cases h : k < p.length
    · rw [List.getElem?_append_left h] at hk
      exact hp.row hk
    · have hlen := (List.getElem?_eq_some_iff.mp hk).choose
      simp only [List.length_append,List.length_singleton] at hlen
      have he : k = p.length := by omega
      subst k
      simp at hk
      cases hk
      exact hr

private theorem ready_replace_last {p : Pat} {r s : Row × ℕ}
    (hp : CompletionReady (p ++ [r])) (hpos : 0 < p.length) (hs : readyRow p.length s) :
    CompletionReady (p ++ [s]) := by
  apply ready_snoc _ hs
  constructor
  · simpa only [List.getElem?_append_left hpos] using hp.first
  · intro k t ht
    exact hp.row (by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ht).choose])

private theorem ready_root (n : ℕ) (hn : 2 ≤ n) : readyRow n (root (n+1)) := by
  simp [readyRow,root,fromEnd,suitable]
  omega

private theorem ready_child (n : ℕ) : readyRow (n+1) (child (n+1) (n+2)) := by
  simp [readyRow,child,fromEnd,suitable]

theorem paired_ready (n : ℕ) : CompletionReady (paired n) := by
  induction n with
  | zero => exact completionReady_of_check (by decide)
  | succ n ih =>
    have he : paired (n+1) = (paired n ++ [root (2*n+5)]) ++ [start (2*n+5)] := by
      simp [paired,pairs,pair,start,root,nodeRow,List.append_assoc,Nat.add_comm]
    rw [he]
    apply ready_snoc (ready_snoc ih ?_) ?_
    · rw [paired_length, show 2*n+5 = (2*n+4)+1 by omega]
      exact ready_root _ (by omega)
    · simp [readyRow,start,fromEnd,suitable,paired_length]

theorem head_ready (n : ℕ) : CompletionReady (head n) := by
  have h : head n = (paired n ++ [root (2*n+5)]) ++ [child (2*n+5) (2*n+6)] := by
    simp [head,root,child,nodeRow,List.append_assoc]
  rw [h]
  apply ready_snoc (ready_snoc (paired_ready n) ?_) ?_
  · rw [paired_length, show 2*n+5 = (2*n+4)+1 by omega]
    exact ready_root _ (by omega)
  · simpa [paired_length] using ready_child (2*n+4)

theorem head_parent (n : ℕ) : fromEnd ((head n).getD (2*n+5) ([],0)).1 3 = 2*n+5 := by
  have h : head n = (paired n ++ [nodeRow 0 (2*n+5)]) ++ [nodeRow (2*n+5) (2*n+6)] := by
    simp [head,List.append_assoc]
  rw [h]
  have hlen : (paired n ++ [nodeRow 0 (2*n+5)]).length = 2*n+5 := by simp [paired_length]
  rw [← hlen]
  simp [nodeRow,fromEnd]

theorem pair_first_copy_ready (n : ℕ) :
    CompletionReady (owner (2*n+5) (PairMoves.history n) ++ [oddLast (2*n+5)]) := by
  rw [owner,← paired_history]
  apply ready_snoc (ready_snoc (paired_ready n) ?_) ?_
  · rw [paired_length, show 2*n+5 = (2*n+4)+1 by omega]
    exact ready_root _ (by omega)
  · simp [readyRow,oddLast,fromEnd,suitable,paired_length]

theorem L_completionReady (n : ℕ) : CompletionReady (L (n+1)) := by
  induction n with
  | zero => exact completionReady_of_check (by decide)
  | succ n ih =>
    let c := 2*(n+1)+5
    let a := (n+1)*(n+1+4)
    obtain ⟨pre,mid,hpre,hin,hout⟩ := headerShift_firstLimit_rows n
    have hready := CompletionReady.headerShift (c := c) (by simp [head_length,c]) (head_ready (n+1)) ih
    change CompletionReady (headerShift c (head (n+1)) (L (n+1))) at hready
    rw [hin] at hready
    change CompletionReady (L (n+2))
    rw [hout]
    apply ready_replace_last hready
    · simp [hpre]
    · have hlen := congrArg List.length hout
      rw [L_length (n+1)] at hlen
      simp only [List.length_append,List.length_singleton] at hlen ⊢
      have hquad : (n+1+1)*(n+1+1+4) = a+c := by dsimp [a,c]; ring
      rw [hquad] at hlen
      simp [readyRow,fromEnd,suitable]
      omega

end LogicUnity.Lanes.AstraA6
