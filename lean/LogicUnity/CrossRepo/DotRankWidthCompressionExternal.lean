import LogicUnity.CrossRepo.RawBLPWellFormed
import LogicUnity.CrossRepo.RawValidCopy

namespace LogicUnity.CrossRepo.DotRankWidthCompressionExternal
open LogicUnity.TrackA.Raw RawOrderedCopy RawBLPWellFormed

/-- A name strictly before the affine cut and at or above the critical
point must occur in the explicitly named initial segment. -/
theorem external_named {r : Row×ℕ} {i x y : ℕ} (V : RowAt i r)
    (H : r.1.headD 0 ≤ x) (L : x < fromEnd r.1 (r.2+2))
    (A : apEntry r.1 r.2 x = some y) :
    x ∈ r.1.take (r.1.length-(r.2+2)) := by
  let k := r.1.length-(r.2+2)
  have K : k < r.1.length := by dsimp [k];have := V.nontrivial;omega
  have M : x∈r.1 := by
    unfold apEntry at A
    split at A
    · contradiction
    by_contra N
    simp only [if_neg (not_lt.mpr H), if_neg N] at A
    contradiction
  obtain ⟨j,J,E⟩ := List.getElem_of_mem M
  have Lt : j<k := by
    by_contra! N
    have W : r.1[k] ≤ r.1[j] := by
      rcases N.eq_or_lt with e|l
      · subst j; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp V.increasing k j K J l).le
    rw [E] at W
    change x < r.1.getD k 0 at L
    rw [List.getD_eq_getElem _ _ K] at L
    omega
  have T : j < (r.1.take k).length := by rw [List.length_take];omega
  have F : (r.1.take k)[j] = r.1[j] := by simp only [List.getElem_take]
  rw [E] at F
  rw [←F]
  exact List.getElem_mem T

theorem names_capacity {r : Row×ℕ} {i : ℕ} (V : RowAt i r)
    (W : r.1.length≤6) : r.1.length-(r.2+2)≤2 := by
  rcases V.step with a|a|a
  · omega
  · omega
  · rcases a.2.2 with a|a <;> omega

/-- Every active tracked name is external: it stays strictly to the
left of the copier's affine interval. A stage retains all such names. -/
structure ExternalStage (n : ℕ) (xs ys : Row) where
  r : Row×ℕ
  i : ℕ
  valid : RowAt i r
  width : r.1.length ≤ n
  external : ∀ x ∈ xs, x < fromEnd r.1 (r.2+2)
  image : optMap (apEntry r.1 r.2) xs = some ys

private theorem map_length {f : ℕ → Option ℕ} {xs ys : Row}
    (H : optMap f xs = some ys) : ys.length=xs.length := by
  induction xs generalizing ys with
  | nil => simpa [optMap] using congrArg (Option.map List.length) H.symm
  | cons x xs ih =>
    cases A : f x <;> cases B : optMap f xs <;> simp [optMap,A,B] at H
    rename_i a bs
    subst ys
    simp [ih B]

private theorem map_at {f : ℕ → Option ℕ} {xs ys : Row}
    (H : optMap f xs = some ys) {x : ℕ} (M : x ∈ xs) : ∃ y, f x=some y := by
  induction xs generalizing ys with
  | nil => simp at M
  | cons z xs ih =>
    cases A : f z <;> cases B : optMap f xs <;> simp [optMap,A,B] at H
    rcases List.mem_cons.mp M with rfl|M
    · exact ⟨_,A⟩
    · exact ih B M

theorem ExternalStage.length_eq {n : ℕ} {xs ys : Row} (S : ExternalStage n xs ys) :
    ys.length=xs.length := map_length S.image

theorem ExternalStage.increasing {n : ℕ} {xs ys : Row} (S : ExternalStage n xs ys)
    (I : Increasing xs) : Increasing ys :=
  partial_ordered _ S.image I (fun _ _ _ _ h => apEntry_strict S.valid.increasing
    S.valid.step_pos S.valid.step_fits h)

/-- A stage that keeps at least three distinct external names live
cannot move the least of them with a copier of width at most six. -/
theorem ExternalStage.least_fixed {xs ys : Row} (S : ExternalStage 6 xs ys)
    (I : Increasing xs) (L : 3≤xs.length) : ys.headD 0=xs.headD 0 := by
  cases xs with
  | nil => simp at L
  | cons x xs =>
    have M : x∈x::xs := by simp
    obtain ⟨y,A⟩ := map_at S.image M
    have H : x<S.r.1.headD 0 := by
      by_contra! H
      let pre := S.r.1.take (S.r.1.length-(S.r.2+2))
      have Sub : ∀ z∈x::xs, z∈pre := by
        intro z Z
        have HZ : x≤z := by
          rcases List.mem_cons.mp Z with rfl|Z
          · exact le_rfl
          · exact ((List.pairwise_cons.mp I).1 z Z).le
        obtain ⟨v,B⟩ := map_at S.image Z
        exact external_named S.valid (H.trans HZ) (S.external z Z) B
      have N : (x::xs).Nodup := I.imp (fun h=>ne_of_lt h)
      have SubF : (x::xs).toFinset ⊆ pre.toFinset := by
        intro z Z
        exact List.mem_toFinset.mpr (Sub z (List.mem_toFinset.mp Z))
      have Card := Finset.card_le_card SubF
      rw [List.toFinset_card_of_nodup N] at Card
      have Bd : pre.length≤2 := by unfold pre;rw [List.length_take];exact (Nat.min_le_left ..).trans (names_capacity S.valid S.width)
      have Q := List.toFinset_card_le pre
      omega
    have Y : apEntry S.r.1 S.r.2 x=some x := by
      unfold apEntry at *
      split at A
      · contradiction
      · rename_i B
        rw [if_neg B,if_pos H]
    rw [Y] at A
    obtain rfl := Option.some.inj A
    have Z := S.image
    cases K : optMap (apEntry S.r.1 S.r.2) xs with
    | none => simp [optMap,Y,K] at Z
    | some zs =>
      have F : ys=x::zs := (Option.some.inj (by simpa [optMap,Y,K] using Z)).symm
      simp [F]

inductive ExternalPath (n : ℕ) : Row → Row → Prop
  | nil (xs) : ExternalPath n xs xs
  | cons {xs ys zs} : ExternalStage n xs ys → ExternalPath n ys zs → ExternalPath n xs zs

/-- This holds for arbitrarily long staged factorizations, not just one
step. A successful compression must either put tracked names into the
affine region, release and reconstruct names, or use wider live rows. -/
theorem arbitrary_stages {xs ys : Row} (S : ExternalPath 6 xs ys)
    (I : Increasing xs) (L : 3≤xs.length) :
    ys.headD 0=xs.headD 0 := by
  induction S with
  | nil => rfl
  | cons H T IH =>
    have L' := H.length_eq
    exact (IH (H.increasing I) (by omega)).trans (H.least_fixed I L)

/-- An actual ordered width-eight Qi row has three externally moved
names; the obstruction is to factorizing its partial action while
keeping all names external throughout. -/
def wide : Row×ℕ := ([3,4,5,6,7,8,9,10],3)
theorem wide_at : RowAt 9 wide := by
  refine ⟨?_,by decide,by decide,by decide,?_⟩
  · unfold wide Increasing; decide
  · unfold wide StepAllowed; decide
theorem wide_move : optMap (apEntry wide.1 wide.2) [3,4,5] = some [6,7,8] := by decide
theorem no_external_factorization : ¬ ExternalPath 6 [3,4,5] [6,7,8] := by
  intro H
  have B := arbitrary_stages H (by unfold Increasing; decide) (by decide)
  exact (by decide : ([6,7,8] : Row).headD 0 ≠ ([3,4,5] : Row).headD 0) B

#print axioms external_named
#print axioms ExternalStage.least_fixed
#print axioms arbitrary_stages
#print axioms no_external_factorization
end LogicUnity.CrossRepo.DotRankWidthCompressionExternal
