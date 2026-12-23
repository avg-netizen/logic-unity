import LogicUnity.CrossRepo.RealizeCompletionConverse

namespace LogicUnity.CrossRepo.DotWitnessReverseGap

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy AppMixedSuffix ReflectionCompletion
open AppPartialCopy AppSemanticCompletion RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeCompletion RoadmapFront
open RealizeTapePointwise (pointwise_iff read_pos read_lt)

local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys us vs : List ℕ} {H : Leveled}

theorem nat_expands {f : ℕ → ℕ} (F : StrictMono f) {a b : ℕ} (L : a ≤ b) :
    f a + (b-a) ≤ f b := by
  induction b, L using Nat.le_induction with
  | base => simp
  | succ b L ih =>
    have O : f b < f (b+1) := F (Nat.lt_succ_self b)
    omega

theorem owner_images (s : Step P k) {xs : List ℕ} {w : (initial H).A}
    (A : RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2) :
    (initial H).act w (read xs (gapLo (P[k]'s.fit))) = read xs (k+1) ∧
    (initial H).act w (read xs (gapHi (P[k]'s.fit))) = read xs (k+2) := by
  let r := P[k]'s.fit
  have row : RowAt (k+1) r := s.valid.rows k s.fit
  obtain ⟨sz,l2⟩ := suitable_size row s.suit
  have ownEq : r.1[r.1.length-2]'(by omega) = k+1 := by
    have h := row.own
    unfold fromEnd at h
    rwa [List.getD_eq_getElem _ _ (by omega)] at h
  have nextEq : r.1[2*r.2]'(by omega) = k+2 := by
    have h := row.next
    unfold fromEnd at h
    rw [List.getD_eq_getElem _ _ (by omega)] at h
    rw [←h]
    congr 1
    omega
  change RowActs (initial H) w (r.1.map (read xs)) r.2 at A
  constructor
  · have E := row_image A (r.2-1) (by omega)
    change (initial H).act w (read xs (gapLo r)) = _ at E
    rw [show r.2-1+r.2=r.1.length-2 by omega,List.getD_eq_getElem _ _ (by omega),ownEq] at E
    exact E
  · have E := row_image A r.2 (by omega)
    change (initial H).act w (read xs (gapHi r)) = _ at E
    rw [←two_mul,List.getD_eq_getElem _ _ (by omega),nextEq] at E
    exact E

def replyLower (s : Step P k) (xs : List ℕ) (t : ℕ) : ℕ :=
  read xs (k+1) + (read xs t - read xs (gapLo (P[k]'s.fit)))

def replyUpper (s : Step P k) (xs : List ℕ) (t : ℕ) : ℕ :=
  read xs (k+2) - (read xs (gapHi (P[k]'s.fit)) - read xs t)

/-- Strictly increasing actions on natural critical indices must leave
room for all intermediate indices, not just for the listed pins. -/
theorem reply_bounds (s : Step P k) (X : Admitted P xs) (F : s.Feasible H xs us)
    {j : ℕ} (B : j < (ask P k).length) :
    replyLower s xs (ask P k)[j] ≤ us[j]'(B.trans_eq F.len.symm) ∧
    us[j]'(B.trans_eq F.len.symm) ≤ replyUpper s xs (ask P k)[j] := by
  obtain ⟨w,A,E⟩ := F
  let t := (ask P k)[j]
  let r := P[k]'s.fit
  have M : t ∈ ask P k := List.getElem_mem _
  obtain ⟨Lo,Hi⟩ := s.gap.2 _ M
  have L₀ : t < xs.length := by
    rw [X.length]
    have := s.request_lt M
    omega
  have H₀ : gapHi r < xs.length := by
    change gapHi (P[k]'s.fit) < xs.length
    rw [X.length]
    have B := (gap_bounds (s.valid.rows k s.fit) s.suit).2.1
    have K := s.fit
    omega
  have a := (read_lt X.sorted Lo L₀).le
  have b := (read_lt X.sorted Hi H₀).le
  obtain ⟨O,R⟩ := owner_images s A
  have Am := (initial H).act_strictMono w
  have Left := nat_expands Am a
  have Right := nat_expands Am b
  have Eq : us[j]'(B.trans_eq (by rw [← E]; simp)) = (initial H).act w (read xs t) := by
    have h := congrArg (fun l : List ℕ => l[j]?.getD 0) E
    have Lj : j < us.length := B.trans_eq (by rw [←E]; simp)
    have J : j < (((ask P k).map (read xs)).map ((initial H).act w)).length := by simpa using B
    rw [List.getElem?_eq_getElem J, List.getElem?_eq_getElem Lj] at h
    simpa only [Option.getD_some,List.getElem_map,t] using h.symm
  change read xs (k+1) + (read xs t - read xs (gapLo r)) ≤ _ ∧
    _ ≤ read xs (k+2) - (read xs (gapHi r) - read xs t)
  rw [Eq]
  rw [O] at Left
  rw [R] at Right
  change _ + (read xs (gapHi r) - read xs t) ≤ read xs (k+2) at Right
  exact ⟨Left, Nat.le_sub_of_add_le Right⟩

/-- If the upper room for replies over the lower source is below the
lower room over the larger source, every feasible pair compares below. -/
theorem ordered_replies_of_gap (s : Step P k)
    (X : Admitted P xs) (Y : Admitted P ys)
    (F : s.Feasible H xs us) (G : s.Feasible H ys vs)
    (Separate : ∀ t ∈ ask P k, replyUpper s ys t ≤ replyLower s xs t) :
    vs ⊑ us := by
  apply List.forall₂_iff_get.mpr
  refine ⟨G.len.trans F.len.symm,?_⟩
  intro j a b
  have B := a.trans_eq G.len
  exact ((reply_bounds s Y G B).2.trans (Separate _ (List.getElem_mem _))).trans
    (reply_bounds s X F B).1

/-- At every admitted strict old dominator of an escaping reply,
some requested position must retain overlapping numerical room. -/
theorem escape_requires_overlap (s : Step P k) (X : Admitted P xs)
    (Y : Admitted P ys) (le : ys ⊑ xs) (ne : ys ≠ xs) (F : s.Escapes H xs us)
    (G : s.Feasible H ys vs) :
    ∃ t ∈ ask P k, replyLower s xs t < replyUpper s ys t := by
  by_contra! N
  exact F.2 ys Y le ne vs G (ordered_replies_of_gap s X Y F.1 G N)

#print axioms owner_images
#print axioms reply_bounds
#print axioms ordered_replies_of_gap
#print axioms escape_requires_overlap
end LogicUnity.CrossRepo.DotWitnessReverseGap
