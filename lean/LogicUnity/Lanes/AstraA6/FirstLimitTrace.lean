import LogicUnity.Lanes.AstraA6.FirstLimitReady
import LogicUnity.Lanes.AstraA6.FirstLimitWindows
import LogicUnity.Lanes.AstraA6.FirstLimitRanks

/-! The complete uniform transient normalization of the original BO pairs. -/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open Ordinal

/-- Each transient step keeps its copy window and the input to the completion fold. -/
inductive ReadyTrace : ℕ → Pat → Pat → Prop
  | nil (p : Pat) : ReadyTrace 0 p p
  | cons {k : ℕ} {p q r w : Pat} : Raw.case p = .M → CopyWindow p → copied p = some w →
      CompletionReady w → M p = some q → ReadyTrace k q r → ReadyTrace (k+1) p r

theorem ReadyTrace.moves {k : ℕ} {p q : Pat} (h : ReadyTrace k p q) : moves k p = some q := by
  induction h with
  | nil => rfl
  | cons hc _ _ _ hm _ ih =>
    simp only [LogicUnity.Lanes.AstraA2.moves,hc,hm,if_true,Option.bind_some,ih]

private theorem ReadyTrace.append {k j : ℕ} {p q r : Pat} (h : ReadyTrace k p q)
    (tail : ReadyTrace j q r) : ReadyTrace (k+j) p r := by
  induction h with
  | nil => simpa using tail
  | cons hc hw hcopy hready hm _ ih =>
    simpa only [Nat.succ_add] using ReadyTrace.cons hc hw hcopy hready hm (ih tail)

/-- A checked transient trace can be transported under a completion-stable header. -/
theorem ReadyTrace.headerShift {c k : ℕ} {h p q : Pat} (trace : ReadyTrace k p q)
    (hc : 0<c) (hh : h.length=c+1) (root : fromEnd (h.getD c ([],0)).1 3 = c)
    (ready : CompletionReady h) (stable : Stable h) :
    ReadyTrace k (AstraA6.headerShift c h p) (AstraA6.headerShift c h q) := by
  induction trace with
  | nil => exact .nil _
  | @cons k p q r w _ hw hcopy hready hm _ ih =>
    have hcopy' : copied (AstraA6.headerShift c h p) = some (AstraA6.headerShift c h w) := by
      rw [copied_headerShift hh hw,hcopy,Option.map_some]
    have hm' : M (AstraA6.headerShift c h p) = some (AstraA6.headerShift c h q) := by
      change (copied _).map completeCopied = _
      rw [hcopy',Option.map_some,completionFold_headerShift hh root stable hready]
      change (copied p).map completeCopied = some q at hm
      rw [hcopy,Option.map_some] at hm
      rw [Option.some.inj hm]
    exact .cons (case_headerShift hc (by have := hw.1; omega) (by rw [hcopy']; simp))
      (hw.headerShift hh) hcopy' (CompletionReady.headerShift hh ready hready) hm' ih

private def traceCheck : ℕ → Pat → Option Pat
  | 0, p => some p
  | k+1, p =>
      if Raw.case p = .M ∧ CopyWindow p then
        match copied p with
        | none => none
        | some w => if completionReadyCheck w then (M p).bind (traceCheck k) else none
      else none

private theorem ReadyTrace.of_check {k : ℕ} {p q : Pat} (h : traceCheck k p = some q) :
    ReadyTrace k p q := by
  induction k generalizing p with
  | zero => obtain rfl := Option.some.inj h; exact .nil _
  | succ k ih =>
    simp only [traceCheck] at h
    split at h
    · next hc =>
      cases hcopy : copied p with
      | none => rw [hcopy] at h; contradiction
      | some w =>
        rw [hcopy] at h
        change (if completionReadyCheck w then (M p).bind (traceCheck k) else none) = some q at h
        split at h
        · next hready =>
          obtain ⟨q',hm,htail⟩ := Option.bind_eq_some_iff.mp h
          exact .cons hc.1 hc.2 hcopy (completionReady_of_check hready) hm (ih htail)
        · contradiction
    · contradiction

theorem paired_readyTrace (n : ℕ) : ReadyTrace (3*(n+1)+4) (paired (n+1)) (L (n+1)) := by
  induction n with
  | zero => exact ReadyTrace.of_check (by decide)
  | succ n ih =>
    let c := 2*(n+1)+5
    let h := head (n+1)
    have hh : h.length = c+1 := by simp [h,c,head_length]
    have hprefix : ReadyTrace 2 (paired (n+2)) (headerShift c h (paired (n+1))) := by
      obtain ⟨hc₁,hm₁,hc₂,hm₂⟩ := pair_boundary (n+1)
      obtain ⟨hcopy₁,hcopy₂⟩ := pair_boundary_copies (n+1)
      exact .cons hc₁ (paired_copyWindow (n+1)) hcopy₁ (pair_first_copy_ready (n+1)) hm₁
        (.cons hc₂ (pair_mid_copyWindow (n+1)) hcopy₂
          (CompletionReady.headerShift hh (head_ready (n+1)) (paired_ready (n+1))) hm₂ (.nil _))
    have hmiddle := ih.headerShift (c := c) (h := h) (by dsimp [c]; omega) hh
      (head_parent (n+1)) (head_ready (n+1)) (head_anchored (n+1)).stable
    obtain ⟨hc,hcopy⟩ := headerShift_firstLimit_copy n
    have ht : ReadyTrace 1 (headerShift c h (L (n+1))) (L (n+2)) :=
      .cons hc (shifted_limit_copyWindow n) hcopy (L_completionReady (n+1))
        (M_of_triv hcopy (fun r hr hs => by simpa using L_stable (n+1) [] r hr hs)) (.nil _)
    have hall := hprefix.append (hmiddle.append ht)
    convert hall using 1
    omega

/-- Every positive BO pair reaches the original recursive first limit after `3*n+4` moves. -/
theorem uniformTrace : UniformTrace := by
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact (paired_readyTrace i).moves

theorem bo_rank_iff_ranked_firstLimits :
    (∃ α, HasRankRaw Named.bo α) ↔ (∀ i : ℕ, ∃ n ≥ i, 0 < n ∧ ∃ β, HasRankRaw (L n) β) :=
  bo_rank_iff_unbounded_firstLimits uniformTrace

theorem bo_rank_of_firstLimits (ρ : ℕ → Ordinal.{0}) (hρ : ∀ n, HasRankRaw (L (n+1)) (ρ n)) :
    HasRankRaw Named.bo (⨆ n, ρ n) :=
  bo_rank_iSup_firstLimit uniformTrace ρ hρ

theorem bo_rank_has_cofinality_omega {α : Ordinal.{0}} (h : HasRankRaw Named.bo α) :
    α.cof = Cardinal.aleph0 := bo_rank_cof uniformTrace h

theorem ranked_firstLimits_gain {n : ℕ} (hn : 0 < n) {α β : Ordinal.{0}}
    (hα : HasRankRaw (L n) α) (hβ : HasRankRaw (L (n+1)) β) :
    α + Operators.candidate ≤ β := firstLimit_rank_gain uniformTrace hn hα hβ

end LogicUnity.Lanes.AstraA6
