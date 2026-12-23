import LogicUnity.CrossRepo.DotWitnessReverseThinBarrier
import LogicUnity.CrossRepo.RealizeCompletionConverse

namespace LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RealizeTapeRecognition RealizeCompletion RoadmapFront
open AppMixedSuffix ReflectionCompletion RawBLPWellFormed RawOrderedCopy
open DotWitnessReverseThinBarrier

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {H : Leveled} {P : Pat} {k : ℕ} {xs ys us vs : List ℕ}

/-- Admitted completions are subject to the chart bound on every new
coordinate, not merely the upper and lower bounds from the row word. -/
theorem owner_alignment (s : Step P k) (X : Admitted P xs) (F : s.Feasible H xs us)
    {n j : ℕ} (B : j < (ask P k).length)
    (Pos : 0 < read xs (k+1)) (D : 2^n ∣ read xs (k+1)) :
    read xs (k+1) + 2^n ≤ read us j := by
  let z := splice P k xs us
  have Z : Admitted (target P k) z := s.lift X F
  have I : k+1 < P.length+2 := by have := s.fit; omega
  have own := congrArg (fun z => read z (k+1)) (s.project_splice X.length us)
  rw [read_project I,show shift P k (k+1)=k+1 by simp [shift,bump]] at own
  have rep := congrArg (fun z => read z j) (s.replies_splice xs F.len)
  rw [read_replies B] at rep
  have J : k+2+j < z.length := (s.slot_lt B).trans_eq Z.length.symm
  have U := aligned_later_bound Z (by omega : 0 < k+1)
    (by omega : k+1 < k+2+j) J (own.symm ▸ Pos) (own.symm ▸ D)
  change read (splice P k xs us) (k+1)+2^n ≤ read (splice P k xs us) (k+2+j) at U
  rw [own,rep] at U
  exact U

/-- An alternative sufficient certificate for reverse failure. The old
dominator's owner (not its gap pin) may decrease. If the first new
reply is below the intrinsic alignment bound of every old dominator,
no old witness can undercut it. -/
theorem escapes_of_owner_barriers (s : Step P k) (F : s.Feasible H xs us)
    (D : ∀ ys, Admitted P ys → ys ⊑ xs → ys ≠ xs →
      ∃ n, 0 < read ys (k+1) ∧ 2^n ∣ read ys (k+1) ∧
        read us 0 < read ys (k+1) + 2^n) :
    s.Escapes H xs us := by
  refine ⟨F,?_⟩
  intro ys Y Le Ne vs G B
  obtain ⟨n,P₀,Div,S⟩ := D ys Y Le Ne
  have nonempty : 0 < (ask P k).length := Nat.pos_of_ne_zero s.nz
  have R := owner_alignment s Y G nonempty P₀ Div
  have J := (List.forall₂_iff_get.mp B).2 0 (nonempty.trans_eq G.len.symm) (nonempty.trans_eq F.len.symm)
  change vs[0]'(nonempty.trans_eq G.len.symm) ≤ us[0]'(nonempty.trans_eq F.len.symm) at J
  rw [←RealizeTapePointwise.read_pos (nonempty.trans_eq G.len.symm),
      ←RealizeTapePointwise.read_pos (nonempty.trans_eq F.len.symm)] at J
  exact S.not_ge (R.trans J)

theorem failure_of_owner_barriers (s : Step P k) (X : Admitted P xs)
    (F : s.Feasible H xs us) (Y : Admitted P ys) (Le : ys ⊑ xs) (Ne : ys ≠ xs)
    (D : ∀ ys, Admitted P ys → ys ⊑ xs → ys ≠ xs →
      ∃ n, 0 < read ys (k+1) ∧ 2^n ∣ read ys (k+1) ∧
        read us 0 < read ys (k+1)+2^n) :
    ¬ Descends H P k := by
  have Esc := escapes_of_owner_barriers s F D
  obtain ⟨z,M,E⟩ := (s.seen_iff H).mpr ⟨X,us,Esc⟩
  intro Fwd
  have Mx : xs ∈ front H P := E ▸ Fwd z M
  exact Ne (((exact_front H).mp Mx).2 _ Y Le)

#print axioms owner_alignment
#print axioms escapes_of_owner_barriers
#print axioms failure_of_owner_barriers

end LogicUnity.CrossRepo.DotWitnessReverseOwnerBarrier
