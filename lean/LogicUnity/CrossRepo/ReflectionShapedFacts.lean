import LogicUnity.CrossRepo.ReflectionCountableHull

/-! Facts outside a strictly increasing list with bounded positive step
can be omitted. This gives finite checks for the positive fact
preservation part of any finite reflection request. -/
namespace LogicUnity.CrossRepo.ReflectionCompletion.ShapedFacts

open ReflectionCertificates
open LogicUnity.TrackA.Raw RawBLPWellFormed

variable {Ω : Type*} [LinearOrder Ω]

def Shape (xs : List Ω) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ 0 < l ∧ l < xs.length

/-- Retain exactly the ordered, bounded-step facts of the original system. -/
def shaped (S : Sys Ω) : Sys Ω where
  Fact xs l := S.Fact xs l ∧ Shape xs l
  reflect := by
    intro xs top l f F lt
    obtain ⟨h,hm,fix,pin,preserve⟩ := S.reflect xs top l f.1 F lt
    refine ⟨h,hm,fix,pin,?_⟩
    intro ys m old inside
    refine ⟨preserve _ _ old.1 inside, ?_, old.2.2.1, ?_⟩
    · rw [List.pairwise_map]
      apply old.2.1.imp_of_mem
      intro a b ha hb e
      exact hm a (inside a ha) b (inside b hb) e
    · simpa using old.2.2.2
  pointer := by
    intro a b c x y z left right
    refine ⟨S.pointer a b c x y z left.1 right.1, ?_, by decide, by simp⟩
    exact right.2.1.sublist (List.sublist_append_right [a,b,c] [x,y,z])

private theorem ordered_append {A B : List Ω}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (between : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    (A ++ B).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨hA,hB,between⟩

theorem shaped_singleInterp {S : Sys Ω} (J : SingleInterp S) : SingleInterp (shaped S) := by
  intro A B c t len enough f inGap
  obtain ⟨y, outGap, even, odd⟩ := J A B c t len enough f.1 inGap
  have ha := (List.pairwise_append.mp f.2.1).1
  obtain ⟨sortedA, sortedB, ab⟩ := List.pairwise_append.mp ha
  have sortAB : (A ++ [t] ++ B).Pairwise (· < ·) := by
    apply ordered_append
    · exact ordered_append sortedA (by simp) (by simpa using inGap.1)
    · exact sortedB
    · intro x hx z hz
      rcases List.mem_append.mp hx with hx | hx
      · exact ab x hx z hz
      · obtain rfl := List.mem_singleton.mp hx
        exact inGap.2 z (List.mem_append_left _ hz)
  have Bne : B ≠ [] := by
    intro e
    have zero : B.length = 0 := by simp [e]
    omega
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B Bne
  have ty : t < y := (inGap.2 b (List.mem_append_left _ hb)).trans
    (outGap.1 b (List.mem_append_right _ hb))
  have sortEven : (A ++ [t] ++ B ++ [y]).Pairwise (· < ·) := by
    apply ordered_append sortAB (by simp)
    intro x hx z hz
    have ez := List.mem_singleton.mp hz
    subst z
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with ha | ht
      · exact outGap.1 x (List.mem_append_left _ ha)
      · obtain rfl := List.mem_singleton.mp ht
        exact ty
    · exact outGap.1 x (List.mem_append_right _ hx)
  have sortOdd : (A ++ [t] ++ B ++ [y] ++ [c]).Pairwise (· < ·) := by
    apply ordered_append sortEven (by simp)
    intro x hx z hz
    have ez := List.mem_singleton.mp hz
    subst z
    have older (u) (hu : u ∈ A ++ B) : u < c :=
      (List.pairwise_append.mp f.2.1).2.2 _ hu _ (by simp)
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact older _ (List.mem_append_left _ h)
        · obtain rfl := List.mem_singleton.mp h
          exact inGap.2 _ (by simp)
      · exact older _ (List.mem_append_right _ h)
    · obtain rfl := List.mem_singleton.mp h
      exact outGap.2 _ (by simp)
  exact ⟨y, outGap, ⟨even,sortEven,by omega,by simp⟩, ⟨odd,sortOdd,by omega,by simp⟩⟩

theorem cert_shaped {S : Sys Ω} {P : Pat} (v : Valid P) {θ : ℕ → Ω}
    (c : Cert S P θ) : Cert (shaped S) P θ := by
  refine ⟨c.mono, ?_⟩
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have row := v.rows i hi
  refine ⟨c.rows _ (List.getElem_mem hi), ?_, row.step_pos, ?_⟩
  · rw [List.pairwise_map]
    apply row.increasing.imp_of_mem
    intro x y _ hy lt
    have yl := row.entry_le hy
    exact c.mono x y lt (by omega)
  · simp
    have e := row.step_fits
    omega

def IsShaped (S : Sys Ω) : Prop :=
  ∀ xs l, S.Fact xs l → Shape xs l

theorem shaped_isShaped (S : Sys Ω) : IsShaped (shaped S) :=
  fun _ _ f => f.2

/-- The countable hull of an arbitrary certified valid family may be
chosen with only ordered, bounded-step facts. -/
theorem countable_shaped_family [Nonempty Ω] {ι : Type*} [Countable ι]
    (S : Sys Ω) (J : SingleInterp S) (P : ι → Pat) (θ : ι → ℕ → Ω)
    (v : ∀ i, Valid (P i)) (cert : ∀ i, Cert S (P i) (θ i)) :
    ∃ W : Set Ω, W.Countable ∧ ∃ S' : Sys W, SingleInterp S' ∧ IsShaped S' ∧
      ∀ i, ∃ θ' : ℕ → W, Cert S' (P i) θ' := by
  obtain ⟨W, w, S', J', c'⟩ := CountableHull.countable_family S J P θ v cert
  refine ⟨W, w, shaped S', shaped_singleInterp J', shaped_isShaped S', ?_⟩
  intro i
  obtain ⟨f,c⟩ := c' i
  exact ⟨f,cert_shaped (v i) c⟩

end LogicUnity.CrossRepo.ReflectionCompletion.ShapedFacts

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.ShapedFacts.shaped_singleInterp
#print axioms LogicUnity.CrossRepo.ReflectionCompletion.ShapedFacts.countable_shaped_family
