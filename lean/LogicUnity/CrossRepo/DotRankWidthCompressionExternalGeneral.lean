import LogicUnity.CrossRepo.DotRankWidthCompressionExternal

namespace LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral
open LogicUnity.TrackA.Raw RawOrderedCopy RawBLPWellFormed
open DotRankWidthCompressionExternal

theorem names_capacity {r : Row×ℕ} {i n : ℕ} (V : RowAt i r)
    (W : r.1.length≤n) : r.1.length-(r.2+2)≤n/2-1 := by
  rcases V.step with a|a|a
  · omega
  · omega
  · rcases a.2.2 with a|a <;> omega

private theorem map_at {f : ℕ → Option ℕ} {xs ys : Row}
    (H : optMap f xs = some ys) {x : ℕ} (M : x ∈ xs) : ∃ y, f x=some y := by
  induction xs generalizing ys with
  | nil => simp at M
  | cons z xs ih =>
    cases A : f z <;> cases B : optMap f xs <;> simp [optMap,A,B] at H
    rcases List.mem_cons.mp M with rfl|M
    · exact ⟨_,A⟩
    · exact ih B M

/-- A stage that keeps at least n/2 distinct external names live
cannot move the least of them with a copier of width at most n (with n ≥ 4). -/
theorem least_fixed {xs ys : Row} {n : ℕ} (S : ExternalStage n xs ys)
    (G : 4≤n) (I : Increasing xs) (L : n/2≤xs.length) : ys.headD 0=xs.headD 0 := by
  cases xs with
  | nil => simp at L; omega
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
      have Bd : pre.length≤n/2-1 := by unfold pre;rw [List.length_take];exact (Nat.min_le_left ..).trans (names_capacity S.valid S.width)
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

/-- This holds for arbitrarily long staged factorizations, not just one
step. A successful compression must either put tracked names into the
affine region, release and reconstruct names, or use wider live rows. -/
theorem arbitrary_stages {xs ys : Row} {n : ℕ} (S : ExternalPath n xs ys)
    (G : 4≤n) (I : Increasing xs) (L : n/2≤xs.length) :
    ys.headD 0=xs.headD 0 := by
  induction S with
  | nil => rfl
  | cons H T IH =>
    have L' := H.length_eq
    exact (IH (H.increasing I) (by omega)).trans (least_fixed H G I L)

#print axioms names_capacity
#print axioms least_fixed
#print axioms arbitrary_stages
end LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral
