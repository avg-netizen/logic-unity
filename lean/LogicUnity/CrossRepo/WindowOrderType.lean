import LogicUnity.CrossRepo.WindowDirectLimit

/-! A coherent labeling need not have the right numeric values. The
actual raw rank is the order type below the represented point in the
image, with every gap in the labels removed. -/
namespace LogicUnity.CrossRepo.Window.Machine

open Ordinal
private abbrev O := Ordinal.{0}
variable {D : Machine} {size : ℕ → ℕ} {v : ℕ → ℕ → O}

/-- Function notation for the label of a valid representative. -/
def siteLabel (v : ℕ → ℕ → O) (x : Site size) : O := v x.1 x.2

theorem Labels.address_agree (L : D.Labels size v) (x : Site size)
    {w : ℕ} (h : x.1 ≤ w) : v w (D.address x w) = siteLabel v x := by
  have e : x.1+(w-x.1)=w := by omega
  simpa only [address,siteLabel,e] using L.agree x.1 x.2 (w-x.1) x.2.isLt

theorem Labels.before_iff (L : D.Labels size v) (C : D.Coherent size) (x y : Site size) :
    D.Before x y ↔ siteLabel v x < siteLabel v y := by
  let w := max x.1 y.1
  have hx : x.1 ≤ w := le_max_left _ _
  have hy : y.1 ≤ w := le_max_right _ _
  rw [← L.address_agree x hx, ← L.address_agree y hy, C.before_iff_at hx hy]
  constructor
  · exact L.mono _ _ _ (C.address_valid y hy)
  · intro h
    by_contra! le
    rcases le.eq_or_lt with eq | lt
    · rw [eq] at h
      exact lt_irrefl _ h
    · exact (not_lt_of_ge (L.mono _ _ _ (C.address_valid x hx) lt).le) h

/-- Order reflection and exhaustion can be proved just on one
initial segment. This computes one rank without ranking other cuts. -/
theorem Coherent.rank_of_local_order (C : D.Coherent size) {x : Site size}
    (v : Site size → O)
    (mono : ∀ {y z}, (z = x ∨ D.Before z x) → (D.Before y z ↔ v y < v z))
    (cover : ∀ {z}, (z = x ∨ D.Before z x) → ∀ b < v z,
      ∃ y, D.Before y z ∧ v y = b) :
    D.Rank (.cut x.1 x.2) (v x) := by
  suffices ∀ a, ∀ z : Site size, (z = x ∨ D.Before z x) →
      v z = a → D.Rank (.cut z.1 z.2) a from this _ _ (Or.inl rfl) rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rintro z hz rfl
    have lower {y : Site size} (h : D.Before y z) : D.Before y x := by
      rcases hz with e | lt
      · simpa [e] using h
      · exact C.before_trans h lt
    have locate {w j : ℕ} (r : D.Jump (w,j) (z.1,z.2)) :
        ∃ y : Site size, y.1 = w ∧ (y.2 : ℕ) = j ∧ D.Before y z := by
      have h : j < size w := by
        cases r with
        | move m e =>
          have va := C.valid z.1 z.2 (m+1) z.2.isLt
          rw [e] at va
          exact Nat.lt_of_succ_lt va
      exact ⟨⟨w,⟨j,h⟩⟩,rfl,rfl,C.before_of_jump r⟩
    have ac : Acc D.Jump (z.1,z.2) := by
      refine .intro _ ?_
      rintro ⟨w,j⟩ r
      obtain ⟨y,rfl,rfl,h⟩ := locate r
      exact jump_acc (ih (v y) ((mono hz).1 h) y (Or.inr (lower h)) rfl)
    obtain ⟨c,rc⟩ := rank_of_acc ac
    have cle : c ≤ v z := by
      apply le_of_jumps rc
      intro w j h b hr
      obtain ⟨y,rfl,rfl,byz⟩ := locate h
      exact (rank_unique hr (ih _ ((mono hz).1 byz) y (Or.inr (lower byz)) rfl)).trans_lt
        ((mono hz).1 byz)
    have vle : v z ≤ c := by
      by_contra! h
      obtain ⟨y,hy,eq⟩ := cover hz c h
      obtain ⟨t,j,nyt,_⟩ := C.before_dominated hy
      have ht := C.before_of_jump j
      obtain ⟨b,lt,rb⟩ := jump_rank j rc
      have tt := ih _ ((mono hz).1 ht) t (Or.inr (lower ht)) rfl
      have vt : v t < c := (rank_unique tt rb).trans_lt lt
      exact nyt ((mono (Or.inr (lower hy))).2 (eq.symm ▸ vt))
    exact (le_antisymm cle vle) ▸ rc

/-- The image uses only labels of valid sites; it does not include
the labels assigned to invalid numerical addresses. -/
abbrev LabelImage (size : ℕ → ℕ) (v : ℕ → ℕ → O) :=
  Set.range (siteLabel v : Site size → O)

def imagePoint (v : ℕ → ℕ → O) (x : Site size) : LabelImage size v :=
  ⟨siteLabel v x,⟨x,rfl⟩⟩

/-- A type-zero copy of the image exists because representatives are
a countable type, even though ordinal values live in Type 1. -/
abbrev SmallImage (size : ℕ → ℕ) (v : ℕ → ℕ → O) :=
  Shrink.{0} (LabelImage size v)

noncomputable def imageLT (size : ℕ → ℕ) (v : ℕ → ℕ → O) :
    SmallImage size v → SmallImage size v → Prop :=
  (equivShrink (LabelImage size v)).symm ⁻¹'o (· < ·)

instance : IsWellOrder (SmallImage size v) (imageLT size v) :=
  (RelIso.preimage (equivShrink (LabelImage size v)).symm (· < ·)).toRelEmbedding.isWellOrder

/-- Remove the gaps in a labeling by taking its index within the image. -/
noncomputable def collapsedLabel (v : ℕ → ℕ → O) (x : Site size) : O :=
  Ordinal.typein (imageLT size v) (equivShrink (LabelImage size v) (imagePoint v x))

theorem Labels.before_iff_collapsed (L : D.Labels size v) (C : D.Coherent size)
    (x y : Site size) :
    D.Before x y ↔ collapsedLabel v x < collapsedLabel v y := by
  rw [L.before_iff C, collapsedLabel, collapsedLabel, Ordinal.typein_lt_typein]
  change siteLabel v x < siteLabel v y ↔
    (equivShrink (LabelImage size v)).symm (equivShrink (LabelImage size v) (imagePoint v x)) <
      (equivShrink (LabelImage size v)).symm (equivShrink (LabelImage size v) (imagePoint v y))
  simp [imagePoint]

/-- Any ordinal realization gives the exact cut rank after collapsing
its image, whether or not its original labels were contiguous. -/
theorem Labels.rank_collapsed (L : D.Labels size v) (C : D.Coherent size)
    (x : Site size) : D.Rank (.cut x.1 x.2) (collapsedLabel v x) := by
  apply C.rank_of_local_order (collapsedLabel v) (fun {_ _} _ => L.before_iff_collapsed C _ _)
  intro z _ b hb
  have h : b < Ordinal.type (imageLT size v) :=
    hb.trans (Ordinal.typein_lt_type _ _)
  obtain ⟨p,e⟩ := Ordinal.typein_surj (imageLT size v) h
  obtain ⟨q,rfl⟩ := (equivShrink (LabelImage size v)).surjective p
  rcases q with ⟨a,y,rfl⟩
  have he : collapsedLabel v y = b := e
  exact ⟨y,(L.before_iff_collapsed C y z).2 (he.symm ▸ hb),he⟩

/-- Exact labeling without a collapse when every smaller value already
occurs. This hypothesis is needed only below the cut in question. -/
theorem Labels.rank_of_local_cover (L : D.Labels size v) (C : D.Coherent size)
    (x : Site size) (full : ∀ b < siteLabel v x, ∃ y : Site size, siteLabel v y = b) :
    D.Rank (.cut x.1 x.2) (siteLabel v x) := by
  apply C.rank_of_local_order (siteLabel v) (fun {_ _} _ => L.before_iff C _ _)
  intro z hz b hb
  have le : siteLabel v z ≤ siteLabel v x := by
    rcases hz with rfl | hz
    · exact le_rfl
    · exact ((L.before_iff C z x).1 hz).le
  obtain ⟨y,e⟩ := full b (hb.trans_le le)
  exact ⟨y,(L.before_iff C y z).2 (e.symm ▸ hb),e⟩

end LogicUnity.CrossRepo.Window.Machine
