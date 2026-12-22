import LogicUnity.CrossRepo.RealizeCompletionLogBounds

/-!
# From a sharp bound on a full interval to a decision at a completion

Only values at request addresses have to agree. The reverse test
compares an exact lower chart with any bound on the projection,
even when the projection itself has substantial slack.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}

open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt)

variable {us vs : List ℕ} {p q : ℕ}

open RealizeTapePointwise (Triple origin origin_gap factor)
variable {i n : ℕ} {s : Step P k}

namespace Step
variable {j t : ℕ} {f : (initial H).A}

variable {L : ℕ → ℕ} {b : ℕ}

theorem Feasible.profile (d : s.Feasible H xs us)
    (h : ∀ f, s.Matches H xs f → ∀ i ∈ ask P k, (initial H).act f (read xs i) = L i) :
    us = (ask P k).map L := by
  obtain ⟨f,r,rfl⟩ := d
  rw [List.map_map]
  exact List.map_congr_left (fun _ v => h _ r _ v)

theorem profile_forward (s : Step P k) (m : xs ∈ front H P)
    (h : ∀ f, s.Matches H xs f → ∀ i ∈ ask P k, (initial H).act f (read xs i) = L i) :
    forward H P k xs ∈ front H (target P k) := by
  have a := ((exact_front H).mp m).1
  exact (s.preservation_iff m).mpr fun _ r _ =>
    (r.profile h).trans ((s.chosen_ok H a).profile h).symm

theorem profile_projection (s : Step P k) (m : zs ∈ front H (target P k))
    (a : Admitted P xs) (d : xs ⊑ project P k zs)
    (h : ∀ f, s.Matches H xs f → ∀ i ∈ ask P k, (initial H).act f (read xs i) = L i)
    (l : ∀ f, s.Matches H (project P k zs) f → ∀ i ∈ ask P k,
      L i ≤ (initial H).act f (read (project P k zs) i)) : project P k zs = xs := by
  have w := s.escape_of_minimal m
  by_contra e
  have u := s.chosen_ok H a
  apply w.2 _ a d (Ne.symm e) _ u
  rw [u.profile h]
  obtain ⟨f,r,q⟩ := w.1
  rw [←q,List.map_map]
  have aux (is' : List ℕ) (g : ∀ i ∈ is', i ∈ ask P k) :
      is'.map L ⊑ is'.map ((initial H).act f ∘ read (project P k zs)) := by
    induction is' with
    | nil => exact .nil
    | cons i is' ih =>
      exact .cons (l f r i (g _ (by simp))) (ih fun j y => g _ (List.mem_cons_of_mem _ y))
  exact aux _ fun _ x => x

theorem near_forward (s : Step P k) (m : xs ∈ front H P) (u : s.near xs) :
    forward H P k xs ∈ front H (target P k) := by
  apply s.profile_forward (L:=s.boundAt xs) m
  intro f r i y
  obtain ⟨l,v⟩ := s.gap.2 _ y
  exact r.exact_at ((exact_front H).mp m).1 l.le v u

theorem log_forward (s : Step P k) (m : xs ∈ front H P)
    (h : s.RangeData xs b t) (z : s.logNear xs t) :
    forward H P k xs ∈ front H (target P k) := by
  apply s.profile_forward (L:=s.logBound xs t) m
  intro f r i y
  obtain ⟨l,v⟩ := s.gap.2 _ y
  exact r.log_exact ((exact_front H).mp m).1 h z l.le v

theorem near_projection (s : Step P k) (m : zs ∈ front H (target P k))
    (a : Admitted P xs) (d : xs ⊑ project P k zs) (u : s.near xs)
    (h : ∀ i ∈ ask P k, s.boundAt xs i ≤ s.boundAt (project P k zs) i) :
    project P k zs = xs := by
  apply s.profile_projection (L:=s.boundAt xs) m a d
  · intro f r i y
    obtain ⟨l,v⟩ := s.gap.2 _ y
    exact r.exact_at a l.le v u
  intro f r i y
  obtain ⟨l,v⟩ := s.gap.2 _ y
  exact (h _ y).trans (r.lower (s.projected H ((exact_front H).mp m).1) l.le v.le)

theorem log_projection (s : Step P k) (m : zs ∈ front H (target P k))
    (a : Admitted P xs) (d : xs ⊑ project P k zs)
    (h : s.RangeData xs b t) (z : s.logNear xs t)
    (u : s.baseImage (project P k zs) = s.baseImage xs) : project P k zs = xs := by
  apply s.profile_projection (L:=s.logBound xs t) m a d
  · intro f r i y
    obtain ⟨l,v⟩ := s.gap.2 _ y
    exact r.log_exact a h z l.le v
  intro f r i y
  obtain ⟨l,v⟩ := s.gap.2 _ y
  have g := s.fit
  have q := (pointwise_iff d.length_eq).mp d (k+1) (by rw [a.length];omega)
  have w : s.RangeData (project P k zs) b t :=
    ⟨h.1.trans_eq u.symm,u.trans_lt h.2.1,h.2.2.trans q⟩
  exact (Nat.mul_le_mul_left _ q).trans
    (r.log_lower (s.projected H ((exact_front H).mp m).1) w l.le v.le)

end Step
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.log_forward
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.log_projection
