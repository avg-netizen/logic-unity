import LogicUnity.CrossRepo.RealizeLimitQuestions

/-!
# Complete finite types and ultrafilter limits of application words

An assignment of answers has a unique profile exactly when its every
finite part is attained by an actual word. Equivalently it is given by
an ultrafilter on words, modulo agreement on the critical questions.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open LogicUnity.TrackA LaverFBridge AppDyadicCritical Filter Topology

namespace Question

def FinitelyRealized (t : Question → Bool) :=
  ∀ s : Finset Question, ∃ w : LTerm, ∀ q ∈ s, test w q = t q

theorem separate {x y : Point} (e : ∀ q, yes x q = yes y q) : x = y := by
  apply ext
  intro n
  rw [←atom,e]
  exact (atom _ _ _).mpr rfl

theorem compactness (t : Question → Bool) :
    FinitelyRealized t ↔ ∃! x : Point, ∀ q, yes x q = t q := by
  constructor
  · intro h
    let T (q : Question) := {x : Point | yes x q = t q}
    have cl (q) : IsClosed (T q) := by
      unfold T
      cases t q with
      | true => exact (clopen q).isClosed
      | false =>
        have d : {x : Point | yes x q = false} = q.setᶜ := by ext; simp [set]
        rw [d]
        exact (clopen q).isOpen.isClosed_compl
    have good (s : Finset Question) : (Set.univ ∩ ⋂ q ∈ s, T q).Nonempty := by
      obtain ⟨w,u⟩ := h s
      refine ⟨word w,Set.mem_univ _,Set.mem_iInter.mpr fun q =>
        Set.mem_iInter.mpr fun a => ?_⟩
      exact (on_word w q).trans (u _ a)
    obtain ⟨x,_,m⟩ := isCompact_univ.inter_iInter_nonempty T cl good
    have b : ∀ q, yes x q = t q := Set.mem_iInter.mp m
    exact ⟨x,b,fun y k => separate (fun q => (k q).trans (b q).symm)⟩
  · rintro ⟨x,h,_⟩ s
    let n := s.sup depth
    refine ⟨sample x n,fun q a => ?_⟩
    rw [← on_word,← h]
    exact at_depth q (Finset.le_sup (f:=depth) a) (sample_eq x le_rfl)

theorem ext_models {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (j : E.A) (t : Question → Bool) :
    FinitelyRealized t ↔ ∀ s : Finset Question, ∃ w : LTerm, ∀ q ∈ s,
      (reads E j w q ↔ t q = true) := by
  simp only [FinitelyRealized,← semantics,on_word]
  exact forall_congr' fun _ => exists_congr fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => Bool.eq_iff_iff

end Question

variable {α : Type*}

theorem limit_exists (U : Ultrafilter α) (f : α → Point) :
    ∃ x : Point, Tendsto f (U : Filter α) (𝓝 x) := by
  obtain ⟨x,_,h⟩ := isCompact_univ.ultrafilter_le_nhds (U.map f) (by simp)
  rw [Ultrafilter.coe_map] at h
  exact ⟨x,h⟩

noncomputable def lim (U : Ultrafilter α) (f : α → Point) := (limit_exists U f).choose

theorem tends_lim (U : Ultrafilter α) (f : α → Point) :
    Tendsto f (U : Filter α) (𝓝 (lim U f)) := (limit_exists U f).choose_spec

theorem mem_lim {U : Ultrafilter α} {f : α → Point} {S : Set Point} (c : IsClopen S) :
    lim U f ∈ S ↔ f ⁻¹' S ∈ U := by
  constructor
  · intro p
    exact (tends_lim U f).eventually (c.isOpen.eventually_mem p)
  · intro h
    by_contra b
    have v : (f ⁻¹' S)ᶜ ∈ U :=
      (tends_lim U f).eventually (c.compl.isOpen.eventually_mem (show lim U f ∈ Sᶜ from b))
    exact (Ultrafilter.compl_mem_iff_notMem.mp v) h

theorem read_lim (U : Ultrafilter α) (f : α → Point) (n a : ℕ) :
    (lim U f).val n = a ↔ {i | (f i).val n = a} ∈ U :=
  mem_lim ((isClopen_discrete {a}).preimage (cont_read n))

theorem answer (U : Ultrafilter LTerm) (q : Question) :
    Question.yes (lim U word) q = true ↔ {w | Question.test w q = true} ∈ U := by
  have e : word ⁻¹' q.set = {w | Question.test w q = true} := by
    ext a
    simp [Question.set,Question.on_word]
  rw [← e]
  exact mem_lim q.clopen

theorem surj_lim (x : Point) : ∃ U : Ultrafilter LTerm, lim U word = x := by
  obtain ⟨u,h⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let U := u.map (sample x)
  refine ⟨U,ext _ _ fun n => (read_lim _ _ _ _).mpr ?_⟩
  change {m : ℕ | evalL n (sample x m) = x.val n} ∈ (u : Filter ℕ)
  exact h ((eventually_ge_atTop n).mono (fun _ b => sample_eq x b))

theorem same_type (U V : Ultrafilter LTerm) :
    lim U word = lim V word ↔ ∀ q, ({w | Question.test w q = true} ∈ U ↔
      {w | Question.test w q = true} ∈ V) := by
  simp only [← answer]
  exact ⟨fun e q => by rw [e],fun h => Question.separate (fun q => Bool.eq_iff_iff.mpr (h q))⟩

theorem types (t : Question → Bool) :
    Question.FinitelyRealized t ↔ ∃ U : Ultrafilter LTerm,
      ∀ q, (t q = true ↔ {w | Question.test w q = true} ∈ U) := by
  rw [Question.compactness]
  constructor
  · rintro ⟨x,p,_⟩
    obtain ⟨U,rfl⟩ := surj_lim x
    exact ⟨U,fun q => by rw [←p,answer]⟩
  · rintro ⟨U,h⟩
    have p (q) : Question.yes (lim U word) q = t q :=
      Bool.eq_iff_iff.mpr ((answer _ _).trans (h q).symm)
    exact ⟨_,p,fun y e => Question.separate (fun q => (e q).trans (p q).symm)⟩

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Question.compactness
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Question.ext_models
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.surj_lim
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.same_type
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.types
