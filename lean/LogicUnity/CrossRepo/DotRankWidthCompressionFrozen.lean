import LogicUnity.CrossRepo.DotRankWidthCompressionExternalGeneral

namespace LogicUnity.CrossRepo.DotRankWidthCompressionFrozen
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open DotRankWidthCompressionExternal

/-- A successful literal partial copy never decreases an address. -/
theorem entry_inflates {r : Row×ℕ} {i x y : ℕ} (V : RowAt i r)
    (A : apEntry r.1 r.2 x=some y) : x≤y := by
  have Pos := V.step_pos
  have Fit := V.step_fits
  have Bound := cuts V
  have Hi : x≤cutHi r := by
    by_contra! H
    change fromEnd r.1 (r.2+1)<x at H
    simp only [apEntry,if_pos H] at A
    contradiction
  by_cases H : x<r.1.headD 0
  · have E : apEntry r.1 r.2 x=some x := by
      unfold apEntry
      exact if_neg (not_lt.mpr Hi) |>.trans (if_pos H)
    exact (Option.some.inj (E.symm.trans A)) ▸ le_rfl
  by_cases L : x<cutLo r
  · have M := external_named V (not_lt.mp H) L A
    obtain ⟨j,J,E⟩ := List.getElem_of_mem M
    have Jlt : j<r.1.length-(r.2+2) := by
      simp only [List.length_take] at J; omega
    have I : j<r.1.length := by omega
    have F : r.1[j]=x := by simpa only [List.getElem_take] using E
    have Nm : x∈r.1 := F ▸ List.getElem_mem I
    change x<fromEnd r.1 (r.2+2) at L
    change x≤fromEnd r.1 (r.2+1) at Hi
    have Q : apEntry r.1 r.2 x=some (r.1.getD (r.1.idxOf x+r.2) 0) := by
      simp only [apEntry,if_neg (not_lt.mpr Hi),if_neg H,if_pos L,if_pos Nm]
    have Z : r.1.idxOf x=j := by rw [←F,V.increasing.nodup.idxOf_getElem]
    rw [Z,List.getD_eq_getElem _ _ (by omega : j+r.2<r.1.length)] at Q
    have R := (List.pairwise_iff_getElem.mp V.increasing _ _ I (by omega : j+r.2<r.1.length) (by omega : j<j+r.2)).le
    exact (F.symm.trans_le R).trans_eq (Option.some.inj (Q.symm.trans A))
  · have E := entry_affine V.increasing Fit (not_lt.mp L) Hi
    rw [V.own] at E
    rw [←Option.some.inj (E.symm.trans A)]
    change x ≤ i+x-cutLo r
    omega

theorem external_of_landing {r : Row×ℕ} {i x y : ℕ} (V : RowAt i r)
    (A : apEntry r.1 r.2 x=some y) (L : y < i) : x<cutLo r := by
  by_contra! H
  have Hi : x≤cutHi r := by
    by_contra! K
    change fromEnd r.1 (r.2+1)<x at K
    simp only [apEntry,if_pos K] at A
    contradiction
  have E := entry_affine V.increasing V.step_fits H Hi
  rw [V.own] at E
  have F := Option.some.inj (E.symm.trans A)
  change i+x-cutLo r=y at F
  omega

/-- A copy stage whose caller lies strictly above a frozen prefix B.
No externality hypothesis on its tracked registers. -/
structure SuffixStage (n B : ℕ) (xs ys : Row) where
  r : Row×ℕ
  i : ℕ
  valid : RowAt i r
  width : r.1.length≤n
  owner_above : B < i
  image : optMap (apEntry r.1 r.2) xs=some ys

theorem SuffixStage.backward {n B : ℕ} {xs ys : Row} (S : SuffixStage n B xs ys)
    (H : ∀ y∈ys, y≤B) :
    (∀ x∈xs,x≤B) ∧ Nonempty (ExternalStage n xs ys) := by
  have R := optMap_rel _ S.image
  have Move : ∀ x∈xs, ∃ y∈ys, apEntry S.r.1 S.r.2 x=some y := by
    intro x X
    obtain ⟨j,J,E⟩ := List.getElem_of_mem X
    have K : j<ys.length := R.length_eq ▸ J
    have A := R.get J K
    change apEntry S.r.1 S.r.2 xs[j]=some ys[j] at A
    rw [E] at A
    exact ⟨ys[j],List.getElem_mem K,A⟩
  constructor
  · intro x X
    obtain ⟨y,Y,A⟩ := Move x X
    exact (entry_inflates S.valid A).trans (H y Y)
  · refine ⟨⟨S.r,S.i,S.valid,S.width,?_,S.image⟩⟩
    intro x X
    obtain ⟨y,Y,A⟩ := Move x X
    exact external_of_landing S.valid A ((H y Y).trans_lt S.owner_above)

inductive SuffixPath (n B : ℕ) : Row → Row → Prop
  | nil (xs) : SuffixPath n B xs xs
  | cons {xs ys zs} : SuffixStage n B xs ys → SuffixPath n B ys zs → SuffixPath n B xs zs

/-- Even if intermediate promotions are initially allowed, inflation
and the final landing inside the frozen prefix force every stage to
have been external. No boundedness hypothesis on intermediate names. -/
theorem suffix_external {n B : ℕ} {xs ys : Row} (S : SuffixPath n B xs ys)
    (H : ∀ y∈ys,y≤B) :
    (∀ x∈xs,x≤B) ∧ ExternalPath n xs ys := by
  induction S with
  | nil => exact ⟨H,.nil _⟩
  | cons A T IH =>
    obtain ⟨Y,F⟩ := IH H
    obtain ⟨X,⟨E⟩⟩ := A.backward Y
    exact ⟨X,.cons E F⟩

theorem frozen_least_fixed {n B : ℕ} {xs ys : Row} (S : SuffixPath n B xs ys)
    (N : 4≤n) (I : Increasing xs) (L : n/2≤xs.length)
    (H : ∀ y∈ys,y≤B) : ys.headD 0=xs.headD 0 :=
  DotRankWidthCompressionExternalGeneral.arbitrary_stages (suffix_external S H).2 N I L

#print axioms entry_inflates
#print axioms external_of_landing
#print axioms suffix_external
#print axioms frozen_least_fixed
end LogicUnity.CrossRepo.DotRankWidthCompressionFrozen
