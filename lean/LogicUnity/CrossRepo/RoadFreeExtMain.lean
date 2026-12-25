import LogicUnity.CrossRepo.RoadFreeExtTop

/-!
# Chains of order 2: the main theorem

C_k is the pattern of k indecomposable points in which each earlier point is related (2) to each
later one. We build a model that contains C_k, in k steps. One step uses one set of models that
agrees with the truth on the existence of extensions (`Agr`). So the free extension of the empty
model by C_k (Carlson's generated order of C_k) is well-founded.
-/

namespace LogicUnity.CrossRepo.RoadFree

open Set

/-- the empty model -/
def emp : Str O := ⟨∅, fun _ _ => False, fun _ _ => False, ∅⟩

theorem emp_mod : Mod emp 0 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, fun x => ?_, Set.countable_empty, ?_, ?_, ?_⟩
  case refine_12 => exact ⟨fun h => h.elim, fun h => absurd h not_lt_zero⟩
  all_goals (try intros); simp_all [emp]

/-- **States of the construction**: T is a model; X is a set of good points of T, each related (2)
to every later good point; and each h ∈ X was put on top of a model with `Star`. -/
structure Chn (T : Str O) (X : Finset O) (β : O) : Prop where
  mod : Mod T β
  good : ∀ h ∈ X, h ∈ T.G
  rel : ∀ h ∈ X, ∀ g ∈ T.G, h < g → T.R2 h g
  star : ∀ h ∈ X, ∃ T' X' N', Mod N' h ∧ X' ⊆ X ∧ Sub T' T ∧ Sub T' N' ∧ Sub N' T ∧ Star T' X' N' h

theorem emp_chn : Chn emp ∅ 0 := ⟨emp_mod, by simp, by simp, by simp⟩

/-- **One step.** From one set M of models that contains T and agrees with the truth on the class
of T and X: one more point in the chain. -/
theorem Chn.step {T : Str O} {X : Finset O} {β : O} (h : Chn T X β) {M : Set (Str O)} (hT : T ∈ M)
    (hA : Agr M T X) : ∃ N γ, Pre N γ X ∧ Sub T N ∧ γ ∉ X ∧
      Chn (top N γ X) (insert γ X) (Order.succ γ) := by
  classical
  obtain ⟨N, γ, h1, h2, h3, h4, h5, -⟩ := exists_limit hA hT
    ⟨⟨β, h.mod⟩, Sub.rfl' h.mod.gd.laws, h.rel⟩
  have hgood : ∀ x ∈ X, x ∈ N.G := fun x hx =>
    (h3.g (h.mod.gd.gE x (h.good x hx))).2 (h.good x hx)
  have hp : Pre N γ X := by
    refine ⟨h1, h4, hgood, h2.2.2, fun x hx => ?_⟩
    obtain ⟨T', X', N', g1, g2, g3, g4, g5, g6⟩ := h.star x hx
    exact ⟨T', X', N', g1, ⟨⟨γ, h1⟩, g3.trans h3, fun a ha => h2.2.2 a (g2 ha)⟩, g4, g5.trans h3, g6⟩
  have hsub := top_sub hp
  have hγ : γ ∉ X := fun hh => hp.not_mem (h1.gd.gE γ (hgood γ hh))
  refine ⟨N, γ, hp, h3, hγ, top_mod hp, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [Or.inr rfl, Or.inl (hgood x hx)]
  · intro x hx g hg hxg
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rcases hg with hg | rfl
      · exact absurd hxg (not_lt.2 (hp.lt (h1.gd.gE g hg)).le)
      · exact absurd hxg (lt_irrefl _)
    · rcases hg with hg | rfl
      · exact Or.inl (h2.2.2 x hx g hg hxg)
      · exact Or.inr ⟨rfl, Or.inr ⟨x, by assumption, Or.inl rfl⟩⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨T, X, N, h1, Finset.subset_insert _ _, h3.trans hsub, h3, hsub, h5⟩
    · obtain ⟨T', X', N', g1, g2, g3, g4, g5, g6⟩ := h.star x hx
      exact ⟨T', X', N', g1, g2.trans (Finset.subset_insert _ _), (g3.trans h3).trans hsub, g4,
        (g5.trans h3).trans hsub, g6⟩

/-- **The hypothesis on reflection of existence statements**: each state lies in a set of models
that agrees with the truth on the class of the state. -/
def Refl : Prop := ∀ T X, (∃ β, Chn T X β) → ∃ M : Set (Str O), T ∈ M ∧ Agr M T X

/-- it holds in ZFC -/
theorem refl_holds : Refl := fun T X _ => by
  obtain ⟨M, -, h1, h2⟩ := exists_agr T X
  exact ⟨M, h1, h2⟩

/-- k uses of the hypothesis give k points -/
theorem exists_chn (hR : Refl) (k : ℕ) : ∃ T X β, Chn T X β ∧ X.card = k := by
  classical
  induction k with
  | zero => exact ⟨emp, ∅, 0, emp_chn, rfl⟩
  | succ k ih =>
    obtain ⟨T, X, β, h, hk⟩ := ih
    obtain ⟨M, h1, h2⟩ := hR T X ⟨β, h⟩
    obtain ⟨N, γ, -, -, h3, h4⟩ := h.step h1 h2
    exact ⟨_, _, _, h4, by rw [Finset.card_insert_of_notMem h3, hk]⟩

/-- the pattern C_k -/
noncomputable def Ck (k : ℕ) : Tm O where
  n := k
  P1 := (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).image fun p => (p.1, [ir p.2])
  P2 := Finset.univ.filter fun p => p.1 < p.2
  Px := ∅

theorem mem_ck1 {k} {i : Fin k} {t} : (i, t) ∈ (Ck k).P1 ↔ ∃ j, i < j ∧ t = [ir j] := by
  refine Finset.mem_image.trans ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, h, h'⟩
    cases h'
    exact ⟨b, (Finset.mem_filter.1 h).2, rfl⟩
  · rintro ⟨j, h, rfl⟩
    exact ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem mem_ck2 {k} {i j : Fin k} : (i, j) ∈ (Ck k).P2 ↔ i < j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem ck_x {k} {x} {i : Fin k} : (x, i) ∉ (Ck k).Px := Finset.notMem_empty _

theorem ck_par {k} (x : O) : ¬ (Ck k).Par x := by
  rintro (⟨i, h⟩ | ⟨i, t, h, h'⟩)
  · exact ck_x h
  · obtain ⟨j, -, rfl⟩ := mem_ck1.1 h
    exact absurd (toLex.injective (List.mem_singleton.1 h')) Sum.inl_ne_inr

theorem ir_le {k} {i j : Fin k} : ([ir (A := O) i] : List _) ≤ [ir j] ↔ i ≤ j := by
  rw [single_le_single, ← not_lt, ← not_lt]
  exact not_congr Sum.Lex.inr_lt_inr_iff

theorem ck_clo (N : Str O) (k : ℕ) : Clo N (Ck k) := by
  refine ⟨fun x hx => absurd hx (ck_par x), ?_, ?_, ?_, ?_, ?_, fun h => (ck_x h).elim,
    fun h => (ck_x h).elim⟩
  · intro i t h
    obtain ⟨j, hij, rfl⟩ := mem_ck1.1 h
    exact ⟨List.pairwise_singleton _ _, not_le.1 fun h' => absurd (ir_le.1 h') (not_le.2 hij)⟩
  · intro i j t t' h h' hij _
    obtain ⟨l, hl, rfl⟩ := mem_ck1.1 h'
    exact ⟨_, mem_ck1.2 ⟨l, hij.trans hl, rfl⟩, le_rfl⟩
  · intro i j h
    have := mem_ck2.1 h
    exact ⟨this, _, mem_ck1.2 ⟨j, this, rfl⟩, le_rfl⟩
  · exact fun {i j l} h h' => mem_ck2.2 ((mem_ck2.1 h).trans (mem_ck2.1 h'))
  · exact fun {i j l t} _ h _ _ _ => mem_ck2.2 h

/-- a state with k points contains C_k -/
theorem Chn.rea {T : Str O} {X : Finset O} {β : O} (h : Chn T X β) {k : ℕ} (hk : X.card = k) :
    ∃ g, Rea T (Ck k) id g ∧ ∀ i, g i ∈ T.G := by
  let g : Fin k → O := X.orderEmbOfFin hk
  have hg : ∀ i, g i ∈ X := fun i => X.orderEmbOfFin_mem hk i
  have hm : StrictMono g := (X.orderEmbOfFin hk).strictMono
  have h2 : ∀ {i j}, i < j → T.R2 (g i) (g j) := fun {i j} hij =>
    h.rel _ (hg i) _ (h.good _ (hg j)) (hm hij)
  refine ⟨g, ⟨hm, fun i => h.mod.gd.gE _ (h.good _ (hg i)), fun i t ht => ?_, fun i j hij =>
    h2 (mem_ck2.1 hij), fun x i hx => (ck_x hx).elim⟩, fun i => h.good _ (hg i)⟩
  obtain ⟨j, hj, rfl⟩ := mem_ck1.1 ht
  exact h.mod.gd.laws.sub (h2 hj)

theorem emp_sub (T : Str O) : Sub emp T :=
  ⟨fun _ h => h.elim, fun _ _ _ h => h.elim, fun h => h.elim, fun h => h.elim, fun h => h.elim,
    fun h => h.elim⟩

/-- a template realized in a model is legal over the empty model, and its free extension has a
covering in the model -/
theorem legal_emp {T : Str O} {β : O} (hT : Mod T β) {Q : Tm O} (hQ : Clo emp Q) {g}
    (hg : Rea T Q id g) (e) : Legal emp Q e ∧ ∃ f, Cov (free emp Q e) T f ∧ ∀ i, f (w0 i) = g i := by
  obtain ⟨h1, f, h2, -, h3⟩ := legal_of_real (e := e) (D := univ) emp_mod.gd (emp_sub T) hT.gd.laws
    hT.gd.g1 (ord_wf _) isLowerSet_univ (fun _ _ h => hT.r1 h) (fun _ h => hT.r2 h) hQ (g := g)
    ⟨hg, Or.inl fun _ h => h⟩ (fun _ => mem_univ _) fun _ _ _ => mem_univ _
  exact ⟨h1, f, h2, h3⟩

theorem emp_sta {Q : Tm O} (hQ : Clo emp Q) : Sta emp Q :=
  ⟨hQ, fun h => (hQ.par _ (Or.inl ⟨_, h⟩)).elim, fun h => (hQ.par _ (Or.inl ⟨_, h⟩)).elim⟩

/-- **The generated order of a pattern Q** (no parameters), for a fair list of tasks: the laws hold
and all its relations reflect. No well-foundedness is assumed. -/
theorem gen_refl {Q : Tm O} (hQ : Clo emp Q) {e} (he : Fair emp e) : Laws (free emp Q e) ∧
    (∀ {a b}, (free emp Q e).R1 a b → Ref1 (free emp Q e) a b) ∧
    ∀ {a b}, (free emp Q e).R2 a b → Refl2 (free emp Q e) a b := by
  have hI := free_inv (e := e) emp_mod.gd (emp_sta hQ)
  have hio : ∀ x, io x ∉ (free emp Q e).E := fun x h => (hI.eo.1 h : x ∈ (∅ : Set O))
  refine ⟨hI.laws, fun {a b} h => ?_, fun {a b} h => ?_⟩
  · rcases io_or_iq a with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · exact absurd (hI.laws.s1 h).1 (hio x)
    · exact free_ref1 emp_mod.gd (emp_sta hQ) he h
  · have h2 := hI.laws.s2 h
    rcases io_or_iq a with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · exact absurd h2.1 (hio x)
    · rcases io_or_iq b with ⟨x, rfl⟩ | ⟨r, rfl⟩
      · exact absurd h2.2.1 (hio x)
      · exact ⟨free_ref2 emp_mod.gd (emp_sta hQ) he h, free_up emp_mod.gd (emp_sta hQ) he h⟩

/-- **Main theorem, from the hypothesis.** For every k, the order generated by C_k is
well-founded, for every list of tasks. -/
theorem ck_wf (hR : Refl) (k : ℕ) (e : ℕ → Tri O) :
    (free emp (Ck k) e).E.WellFoundedOn (· < ·) := by
  obtain ⟨T, X, β, h, hk⟩ := exists_chn hR k
  obtain ⟨g, hg, -⟩ := h.rea hk
  exact (legal_emp h.mod (ck_clo _ k) hg e).1.wf

/-- a pattern (without parameters) has a covering in some model iff it is legal over the empty
model -/
theorem leg_emp_iff {Q : Tm O} (hQ : Clo emp Q) :
    Leg emp Q ↔ ∃ T β g, Mod T β ∧ Rea T Q id g := by
  constructor
  · intro h
    obtain ⟨S, γ, g, h1, -, h2, -⟩ := emp_mod.extend h
    exact ⟨S, γ, g, h1, h2.1⟩
  · rintro ⟨T, β, g, h1, h2⟩ e -
    exact (legal_emp h1 hQ h2 e).1

/-- **In ZFC, without hypotheses**: there is a model with a chain of k good points, and the order
generated by C_k is well-founded. -/
theorem chains (k : ℕ) : (∃ T β g, Mod T β ∧ Rea T (Ck k) id g ∧ ∀ i, g i ∈ T.G) ∧
    ∀ e, (free emp (Ck k) e).E.WellFoundedOn (· < ·) := by
  refine ⟨?_, ck_wf refl_holds k⟩
  obtain ⟨T, X, β, h, hk⟩ := exists_chn refl_holds k
  obtain ⟨g, hg⟩ := h.rea hk
  exact ⟨T, β, g, h.mod, hg⟩

end LogicUnity.CrossRepo.RoadFree
