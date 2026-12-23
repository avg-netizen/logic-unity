import LogicUnity.CrossRepo.DotWitnessReverseGap

namespace LogicUnity.CrossRepo.DotWitnessReverseCertificate

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy AppMixedSuffix ReflectionCompletion
open RealizeTapeRecognition RealizeCompletion RoadmapFront DotWitnessReverseGap
open RealizeTapePointwise (pointwise_iff read_lt)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys us : List ℕ} {H : Leveled}

/-- Within the old dominance box, every strict decrease is confined to
the lower source pin of the active gap and lowers it by at least d. -/
def OneGapDrop (s : Step P k) (xs : List ℕ) (d : ℕ) : Prop :=
  ∀ ys, Admitted P ys → ys ⊑ xs → ys ≠ xs →
    (∀ i < xs.length, i ≠ gapLo (P[k]'s.fit) → read ys i = read xs i) ∧
    read ys (gapLo (P[k]'s.fit)) + d ≤ read xs (gapLo (P[k]'s.fit))

/-- A nearly left-packed *actual* reply escapes every old dominator
under a one-pin drop. Slack smaller than the minimum source drop is
enough; no enumeration of the other source reply fibers is needed. -/
theorem escapes_of_small_slack (s : Step P k) (X : Admitted P xs)
    (F : s.Feasible H xs us) {d j : ℕ} (D : OneGapDrop s xs d)
    (B : j < (ask P k).length)
    (Slack : us[j]'(B.trans_eq F.len.symm) < replyLower s xs (ask P k)[j]+d) :
    s.Escapes H xs us := by
  refine ⟨F,?_⟩
  intro ys Y Le Ne vs V Below
  let t := (ask P k)[j]
  let lo := gapLo (P[k]'s.fit)
  have M : t ∈ ask P k := List.getElem_mem _
  have T : lo < t := (s.gap.2 t M).1
  have O : lo < k+1 := by
    have Q := (gap_bounds (s.valid.rows k s.fit) s.suit).2.1
    have Z := (s.gap.2 t M).2
    dsimp [lo] at T ⊢
    omega
  have At : t < xs.length := by
    rw [X.length]
    have := s.request_lt M
    omega
  have R := read_lt X.sorted T At
  obtain ⟨Same,Drop⟩ := D ys Y Le Ne
  have J := (reply_bounds s Y V B).1
  have K := (List.forall₂_iff_get.mp Below).2 j
    (B.trans_eq V.len.symm) (B.trans_eq F.len.symm)
  change replyLower s ys t ≤ _ at J
  change _ < replyLower s xs t + d at Slack
  unfold replyLower at J Slack
  have Owner : k+1 < xs.length := by rw [X.length]; have := s.fit; omega
  have S₀ := Same (k+1) Owner O.ne'
  have S₁ := Same t At T.ne' 
  change vs[j]'(B.trans_eq V.len.symm) ≤ us[j]'(B.trans_eq F.len.symm) at K
  rw [S₀,S₁] at J
  dsimp [lo] at R Drop
  omega

/-- Sufficient certificate for a genuine failure of reverse projection:
one dominated old chart and one checked feasible low-slack reply. The
existence theorem then supplies a truly minimal completed chart, not
merely a selected or fiber-minimal example. -/
theorem failure_of_small_slack (s : Step P k) (X : Admitted P xs)
    (F : s.Feasible H xs us) (Y : Admitted P ys) (Le : ys ⊑ xs) (Ne : ys ≠ xs)
    {d j : ℕ} (D : OneGapDrop s xs d) (B : j < (ask P k).length)
    (Slack : us[j]'(B.trans_eq F.len.symm) < replyLower s xs (ask P k)[j]+d) :
    ¬Descends H P k := by
  have Escape := escapes_of_small_slack s X F D B Slack
  obtain ⟨z,M,E⟩ := (s.seen_iff H).mpr ⟨X,us,Escape⟩
  intro Fwd
  have Mx : xs ∈ front H P := E ▸ Fwd z M
  exact Ne (((exact_front H).mp Mx).2 _ Y Le)

/-- A practical way to check the one-pin drop hypothesis: certify
every other coordinate at its global minimum. Then any old strict
dominator is forced to lower only the chosen pin, by at least one. -/
theorem one_gap_drop_of_minima (s : Step P k) (X : Admitted P xs)
    (Floor : ∀ i < xs.length, i ≠ gapLo (P[k]'s.fit) →
      ∀ ys, Admitted P ys → read xs i ≤ read ys i) :
    OneGapDrop s xs 1 := by
  intro ys Y Le Ne
  let l := gapLo (P[k]'s.fit)
  have hL : l < ys.length := by
    have Q : ask P k ≠ [] := fun E => s.nz (by rw [E]; rfl)
    obtain ⟨t,M⟩ := List.exists_mem_of_ne_nil _ Q
    have W := (s.gap.2 t M).1
    have T := s.request_lt M
    rw [Y.length]
    change l < t at W
    omega
  have Eq (i : ℕ) (I : i < xs.length) (N : i ≠ l) : read ys i = read xs i :=
    le_antisymm ((pointwise_iff Le.length_eq).mp Le i (I.trans_eq Le.length_eq.symm))
      (Floor i I N ys Y)
  refine ⟨Eq,?_⟩
  have B := (pointwise_iff Le.length_eq).mp Le l hL
  have C : read ys l ≠ read xs l := by
    intro Q
    apply Ne
    apply List.ext_getElem Le.length_eq
    intro i I J
    rw [←RealizeTapePointwise.read_pos I,←RealizeTapePointwise.read_pos J]
    by_cases E : i = l
    · exact E.symm ▸ Q
    exact Eq i J E
  have := B.lt_of_ne C
  change read ys l + 1 ≤ read xs l
  omega

#print axioms one_gap_drop_of_minima
#print axioms escapes_of_small_slack
#print axioms failure_of_small_slack
end LogicUnity.CrossRepo.DotWitnessReverseCertificate
