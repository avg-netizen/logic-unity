-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreTwoPlainProof; 244 of 317 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCoreGenCore
import LogicUnity.CrossRepo.RoadCoreTwoPlainRec
import LogicUnity.CrossRepo.RoadStrengthPlainProof

/-! # RoadCoreTwoPlainProof

24 of the 24 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CoreTwo:
`coreTwo`.
-/

namespace LogicUnity.CoreTwo

open OriginalProblems.Patterns hiding Ord

open Set Ordinal LogicUnity.OrderThree LogicUnity.Strength Proofs.N27 Proofs.N61 LogicUnity.CrossRepo.RoadCoreGen

open LogicUnity.CrossRepo.RoadFree hiding Refl O

set_option autoImplicit false

/-! ## The free extension as a sequence of insertions -/

section run

variable (k : ℕ) (e : ℕ → Tri O)

/-- The stages of the free extension. -/
noncomputable def vs (n : ℕ) : Sg (O ⊕ₗ ℚ) := ⟨(run emp (Ck k) e n).K, {M | ∃ m ∈ (run emp (Ck k) e n).hist, M = iq '' (m : Set ℚ)}⟩

theorem r_ok (n) : Ok emp (run emp (Ck k) e n) := run_ok emp_mod.gd (emp_sta (ck_clo _ k)) e n

variable {k e}

theorem st_E {s : Stg O} (hs : Ok emp s) : s.K.E = iq '' (s.Z : Set ℚ) := by
  ext x
  rcases io_or_iq x with ⟨y, rfl⟩ | ⟨q, rfl⟩
  · exact ⟨fun h => ((hs.inv.eo.1 h : y ∈ (∅ : Set O))).elim, fun ⟨q, _, h⟩ => absurd h.symm (io_ne_iq)⟩
  · exact ⟨fun h => ⟨q, hs.inv.eq.1 h, rfl⟩, fun ⟨q', h, h'⟩ => hs.inv.eq.2 (iq_inj.1 h' ▸ h)⟩

theorem move_mv {s : Stg O} (hs : Ok emp s) {d P μ} (h : Move emp s d P μ) : Mv (⟨s.K, {M | ∃ m ∈ s.hist, M = iq '' (m : Set ℚ)}⟩ : Sg (O ⊕ₗ ℚ)) (iq d) P μ := by
  have hle : ∀ {a b : ℚ}, a ≤ b → (iq a : O ⊕ₗ ℚ) ≤ iq b := fun h => h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (iq_lt.2 h).le
  cases h with
  | d1 _ b n g T F hab hg hgb hT hF => exact Mv.d1 _ b n _ T F hab (fun i j h => iq_lt.2 (hg h)) (fun i => ⟨(hgb i).1, hle (hgb i).2.1, (hgb i).2.2⟩) hT hF
  | d2 _ b n g T F hab hg hgb hF hB =>
    exact Mv.d2 _ (iq b) n _ T F hab (fun i j h => iq_lt.2 (hg h)) (fun i => ⟨(hgb i).1, hle (hgb i).2.1, iq_lt.2 (hgb i).2.2⟩) hF hB
  | u M a _ n g T F hM ha hab hg hgb hF =>
    refine Mv.u (iq '' (M : Set ℚ)) (iq a) _ n _ T F ⟨M, hM, rfl⟩ ⟨a, ha, rfl⟩ hab (fun i j h => iq_lt.2 (hg h))
      (fun i => ⟨(hgb i).1, iq_lt.2 (hgb i).2.1, ?_⟩) fun x hx => ⟨?_, (hF x hx).2.1⟩
    · rintro _ ⟨z, hz, rfl⟩ h; exact iq_lt.2 ((hgb i).2.2 z hz (iq_lt.1 h))
    · have := (hF x hx).1
      rw [st_E hs] at this
      obtain ⟨z, -, rfl⟩ := this
      exact ⟨z, (hF _ hx).2.2 z rfl, rfl⟩
  | v c _ P hc hcb hP hPc hco => exact (hc : c ∈ (∅ : Set O)).elim

variable (k e)

theorem vs_sq : Sq (vs k e) := by
  classical
  have h0 := r_ok k e 0
  refine ⟨h0.inv.laws, ?_, ?_, fun n => ?_⟩
  · show (run emp (Ck k) e 0).K.E.Finite
    rw [st_E h0]; exact (Finset.finite_toSet _).image _
  · show {M | ∃ m ∈ (run emp (Ck k) e 0).hist, M = iq '' (m : Set ℚ)} = {(run emp (Ck k) e 0).K.E}
    rw [st_E h0]
    ext M
    exact ⟨fun ⟨m, hm, h⟩ => by rw [h, Finset.mem_singleton.1 hm]; rfl, fun h => ⟨_, Finset.mem_singleton_self _, h⟩⟩
  · have hs := r_ok k e n
    have hs' := r_ok k e (n + 1)
    by_cases h : Move emp (run emp (Ck k) e n) (e n).1 (e n).2.1 (e n).2.2
    · right
      have ha : run emp (Ck k) e (n + 1) = { K := ins (run emp (Ck k) e n).K (iq (e n).1) (e n).2.1 (e n).2.2 (wp (run emp (Ck k) e n).Z (e n).1 (e n).2.1.n)
                                             Z := (run emp (Ck k) e n).Z ∪ Finset.univ.image (pos (run emp (Ck k) e n).Z (e n).1 (e n).2.1.n)
                                             hist := insert ((run emp (Ck k) e n).Z ∪ Finset.univ.image (pos (run emp (Ck k) e n).Z (e n).1 (e n).2.1.n))
                                               (run emp (Ck k) e n).hist } := by
        show act emp (run emp (Ck k) e n) (e n) = _
        unfold act; rw [if_pos h]
      refine ⟨_, _, _, _, move_mv hs h, hs.inv.pos _ _, congrArg Stg.K ha, ?_⟩
      show {M | ∃ m ∈ (run emp (Ck k) e (n + 1)).hist, M = iq '' (m : Set ℚ)} = insert (run emp (Ck k) e (n + 1)).K.E {M | ∃ m ∈ (run emp (Ck k) e n).hist, M = iq '' (m : Set ℚ)}
      rw [st_E hs', ha]
      ext M
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr ⟨m, hm, rfl⟩
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨_, Finset.mem_insert_self _ _, rfl⟩
        · exact ⟨m, Finset.mem_insert_of_mem hm, rfl⟩
    · left
      have ha : run emp (Ck k) e (n + 1) = run emp (Ck k) e n := by
        show act emp (run emp (Ck k) e n) (e n) = _
        unfold act; rw [if_neg h]
      show (⟨(run emp (Ck k) e (n + 1)).K, _⟩ : Sg (O ⊕ₗ ℚ)) = _
      rw [ha]; rfl

variable {e}

theorem vs_rfl (he : Fair emp e) : Rfl (un (vs k e)) := by
  obtain ⟨h1, h2, h3⟩ := gen_refl (ck_clo emp k) he
  have e0 : un (vs k e) = free emp (Ck k) e := str_ext rfl (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (Set.image_empty _).symm
  rw [e0]; exact ⟨h1, h2, h3⟩

end run

/-! ## Maps in both directions -/

section maps

variable {k : ℕ} {s : ℕ → Stage} {e : ℕ → Tri O}

theorem cov_st0 (hg : Generation k s) (e) : ∃ f, Cov (un (vs k e)) (U s) f := by
  let u : O ⊕ₗ ℚ → ℚ := fun y => Sum.elim (fun _ => 0) id (ofLex y)
  have key : ∀ i : Fin k, u (w0 i) = ((i : ℕ) : ℚ) := fun _ => rfl
  have pt : ∀ i : Fin k, ((i : ℕ) : ℚ) ∈ (start k).pts := fun i => ⟨i, i.2, rfl⟩
  have hE : ∀ {x}, x ∈ (vs k e 0).K.E → ∃ i : Fin k, x = w0 i := by
    rintro x (⟨y, hy, -⟩ | ⟨i, rfl⟩)
    · exact (hy : y ∈ (∅ : Set O)).elim
    · exact ⟨i, rfl⟩
  have mono : ∀ x ∈ (vs k e 0).K.E, ∀ y ∈ (vs k e 0).K.E, x < y → u x < u y := by
    intro x hx y hy h
    obtain ⟨i, rfl⟩ := hE hx
    obtain ⟨j, rfl⟩ := hE hy
    exact iq_lt.1 h
  have mem : ∀ x ∈ (vs k e 0).K.E, u x ∈ (start k).pts := fun x hx => by
    obtain ⟨i, rfl⟩ := hE hx; exact pt i
  have c0 : Cov (vs k e 0).K (U s) u := by
    refine ⟨mono, fun x hx => ⟨0, by show u x ∈ (s 0).pts; rw [hg.start]; exact mem x hx⟩, ?_, ?_⟩
    · rintro x l ⟨hl, hx, ⟨x', -, h | ⟨_, -, h⟩⟩ | ⟨i, t, rfl, ht, hlt⟩⟩
      · exact (h : x' ∈ (∅ : Set O)).elim
      · exact h.elim
      · obtain ⟨j, hij, rfl⟩ := mem_ck1.1 ht
        refine ⟨0, ?_⟩
        show (s 0).r1 _ _
        rw [hg.start]
        have hi : w0 i ∈ (vs k e 0).K.E := Or.inr ⟨i, rfl⟩
        have hj : w0 j ∈ (vs k e 0).K.E := Or.inr ⟨j, rfl⟩
        exact ⟨Pt.map (E := (vs k e 0).K.E) hl mono mem, map_lt_on (l := [w0 i]) mono (fun y hy => by rw [List.mem_singleton.1 hy]; exact hi) hl.1 hx,
          i, j, hij, j.2, rfl, map_le_on (l' := [w0 j]) mono hl.1 (fun y hy => by rw [List.mem_singleton.1 hy]; exact hj) hlt⟩
    · rintro x y (⟨x', y', -, -, h⟩ | ⟨x', i, -, -, y', h, h'⟩ | ⟨i, j, rfl, rfl, h⟩)
      · exact h.elim
      · exact (ck_x h').elim
      · exact ⟨0, by show (s 0).r2 _ _; rw [hg.start]; exact ⟨i, j, mem_ck2.1 h, j.2, rfl, rfl⟩⟩
  obtain ⟨f, hf, -⟩ := sq_cov (gen_rfl hg) (vs_sq k e) c0
  exact ⟨f, hf⟩

theorem cov_gen (hg : Generation k s) (he : Fair emp e) : ∃ f, Cov (U s) (un (vs k e)) f := by
  have mono : ∀ x ∈ (start k).pts, ∀ y ∈ (start k).pts, x < y → (iq x : O ⊕ₗ ℚ) < iq y := fun _ _ _ _ h => iq_lt.2 h
  have mem : ∀ x ∈ (start k).pts, (iq x : O ⊕ₗ ℚ) ∈ (vs k e 0).K.E := by rintro x ⟨i, hi, rfl⟩; exact Or.inr ⟨⟨i, hi⟩, rfl⟩
  have c0 : Cov (toSg (s 0)).K (un (vs k e)) iq := by
    rw [hg.start]
    refine ⟨mono, fun x hx => ⟨0, mem x hx⟩, ?_, ?_⟩
    · rintro x l ⟨h1, h2, i, j, ij, jk, rfl, h3⟩
      refine ⟨0, Pt.map (E := (start k).pts) h1 mono mem, map_lt_on (l := [(i : ℚ)]) (s := (start k).pts) mono (fun y hy => by
        rw [List.mem_singleton.1 hy]; exact ⟨i, ij.trans jk, rfl⟩) h1.1 h2, Or.inr ⟨⟨i, ij.trans jk⟩, [ir ⟨j, jk⟩], rfl, mem_ck1.2 ⟨⟨j, jk⟩, ij, rfl⟩, ?_⟩⟩
      exact map_le_on (l' := [(j : ℚ)]) (s := (start k).pts) mono h1.1 (fun y hy => by rw [List.mem_singleton.1 hy]; exact ⟨j, jk, rfl⟩) h3
    · rintro x y ⟨i, j, ij, jk, rfl, rfl⟩
      exact ⟨0, Or.inr (Or.inr ⟨⟨i, ij.trans jk⟩, ⟨j, jk⟩, rfl, rfl, mem_ck2.2 ij⟩)⟩
  obtain ⟨f, hf, -⟩ := sq_cov (vs_rfl k he) (gen_sq hg) c0
  exact ⟨f, hf⟩

/-- A smaller chain embeds in a larger one. -/
theorem cov_succ {s' : ℕ → Stage} (hg : Generation k s) (hg' : Generation (k + 1) s') : ∃ f, Cov (U s) (U s') f := by
  have sub : (start k).pts ⊆ (start (k + 1)).pts := by rintro x ⟨i, hi, rfl⟩; exact ⟨i, hi.trans k.lt_succ_self, rfl⟩
  have c0 : Cov (toSg (s 0)).K (U s') id := by
    rw [hg.start]
    refine ⟨fun _ _ _ _ h => h, fun x hx => ⟨0, by show x ∈ (s' 0).pts; rw [hg'.start]; exact sub hx⟩, ?_, ?_⟩
    · rintro x l ⟨h1, h2, i, j, ij, jk, rfl, h3⟩
      rw [List.map_id]
      exact ⟨0, by show (s' 0).r1 _ _; rw [hg'.start]; exact ⟨⟨fun y hy => sub (h1.1 y hy), h1.2⟩, h2, i, j, ij, jk.trans k.lt_succ_self, rfl, h3⟩⟩
    · rintro x y ⟨i, j, ij, jk, rfl, rfl⟩
      exact ⟨0, by show (s' 0).r2 _ _; rw [hg'.start]; exact ⟨i, j, ij, jk.trans k.lt_succ_self, rfl, rfl⟩⟩
  obtain ⟨f, hf, -⟩ := sq_cov (gen_rfl hg') (gen_sq hg) c0
  exact ⟨f, hf⟩

/-- A covering of the points gives an increasing map of the sums. -/
theorem sums_map {X Y : Set ℚ} {f : ℚ → ℚ} (h1 : ∀ x ∈ X, ∀ y ∈ X, x < y → f x < f y) (h2 : ∀ x ∈ X, f x ∈ Y) :
    ∃ g : {l // IsSum X l} → {l // IsSum Y l}, ∀ l l', l.1 < l'.1 → (g l).1 < (g l').1 :=
  ⟨fun l => ⟨l.1.map f, Pt.map (E := X) (E' := Y) l.2 h1 h2⟩, fun l l' h => map_lt_on h1 l.2.1 l'.2.1 h⟩

theorem to_run (hg : Generation k s) (he : Fair emp e) : ∃ g : Sums s → Cx k e, ∀ l l', Lt s l l' → g l < g l' := by
  obtain ⟨f, hf⟩ := cov_gen hg he
  have hq : ∀ x ∈ ⋃ n, (s n).pts, ∃ q, f x = iq q := fun x hx => by
    obtain ⟨n, h⟩ := hf.mem x (u_E (s := s) ▸ hx)
    rw [show (vs k e n).K.E = _ from st_E (r_ok k e n)] at h
    obtain ⟨q, -, h⟩ := h
    exact ⟨q, h.symm⟩
  let u : O ⊕ₗ ℚ → ℚ := fun y => Sum.elim (fun _ => 0) id (ofLex y)
  have hu : ∀ x ∈ ⋃ n, (s n).pts, iq (u (f x)) = f x := fun x hx => by obtain ⟨q, h⟩ := hq x hx; rw [h]; rfl
  exact sums_map (Y := Zk k e) (f := fun x => u (f x)) (fun x hx y hy h => by
    rw [← iq_lt (A := O), hu x hx, hu y hy]; exact hf.mono x (u_E (s := s) ▸ hx) y (u_E (s := s) ▸ hy) h) fun x hx => by
    show iq (u (f x)) ∈ (free emp (Ck k) e).E
    rw [hu x hx]; exact hf.mem x (u_E (s := s) ▸ hx)

theorem of_run (hg : Generation k s) (e) : ∃ g : Cx k e → Sums s, ∀ l l', l < l' → Lt s (g l) (g l') := by
  obtain ⟨f, hf⟩ := cov_st0 hg e
  exact sums_map (X := Zk k e) (Y := ⋃ n, (s n).pts) (f := fun q => f (iq q)) (fun x hx y hy h => hf.mono _ hx _ hy (iq_lt.2 h)) fun x hx => u_E (s := s) ▸ hf.mem _ hx

theorem lt_wo (hg : Generation k s) : IsWellOrder (Sums s) (Lt s) := by
  obtain ⟨e, he⟩ := fair_ex
  obtain ⟨g, h⟩ := to_run hg he
  haveI := cx_wo k e
  haveI : Std.Trichotomous (Lt s) := inferInstanceAs (Std.Trichotomous ((· < ·) : {l // IsSum (⋃ n, (s n).pts) l} → _ → Prop))
  haveI : Std.Asymm ((· < ·) : Cx k e → Cx k e → Prop) := inferInstance
  exact (RelEmbedding.ofMonotone (r := Lt s) (s := ((· < ·) : Cx k e → Cx k e → Prop)) g h).isWellOrder

/-- **Each generation gives the order of the free extension.** -/
theorem iso_run (hg : Generation k s) (he : Fair emp e) : Nonempty (Lt s ≃r ((· < ·) : Cx k e → Cx k e → Prop)) := by
  haveI := lt_wo hg
  haveI := cx_wo k e
  obtain ⟨g, h⟩ := to_run hg he
  obtain ⟨g', h'⟩ := of_run hg e
  obtain ⟨a⟩ := hasType_type (Lt s)
  obtain ⟨b⟩ := hasType_type ((· < ·) : Cx k e → Cx k e → Prop)
  have t : type (Lt s) = type ((· < ·) : Cx k e → Cx k e → Prop) := le_antisymm (hasType_le ⟨a⟩ ⟨b⟩ g h) (hasType_le ⟨b⟩ ⟨a⟩ g' h')
  rw [t] at a
  exact ⟨a.trans b.symm⟩

end maps

/-! ## The statements -/

theorem gen_ex (k : ℕ) : ∃ s, Generation k s := let ⟨e, he⟩ := list_ex; ⟨_, prog_gen k e he⟩

theorem wellOrdered : WellOrdered := by
  intro k
  obtain ⟨e, he⟩ := fair_ex
  haveI := cx_wo k e
  obtain ⟨b⟩ := hasType_type ((· < ·) : Cx k e → Cx k e → Prop)
  refine ⟨type ((· < ·) : Cx k e → Cx k e → Prop), fun s hg => ?_, fun θ h => ?_⟩
  · obtain ⟨E⟩ := iso_run hg he
    exact ⟨E.trans b⟩
  · obtain ⟨s, hg⟩ := gen_ex k
    obtain ⟨E⟩ := iso_run hg he
    exact hasType_unique (h s hg) ⟨E.trans b⟩

section core

variable {k : ℕ} {s : ℕ → Stage}

/-- An isomorphism onto an initial segment lies below every increasing map. -/
theorem le_of_initial (hg : Generation k s) {f h : Sums s → Ord} (hf : IsInitial s f) (h1 : ∀ l l', Lt s l l' → h l < h l') (h2 : ∀ l, h l ∈ Core 2 true) (l) : f l ≤ h l := by
  haveI := lt_wo hg
  induction l using (IsWellFounded.wf (r := Lt s)).induction with | _ l ih =>
  by_contra hc
  obtain ⟨l', e⟩ := hf.initial l _ (h2 l) (not_le.1 hc)
  rcases trichotomous_of (Lt s) l' l with a | a | a
  · exact absurd (h1 _ _ a) (not_lt.2 (e ▸ ih l' a))
  · subst a; exact hc e.le
  · exact absurd (hf.mono _ _ a) (not_lt.2 (e ▸ (not_le.1 hc).le))

theorem initial_unique (hg : Generation k s) {f h : Sums s → Ord} (hf : IsInitial s f) (hh : IsInitial s h) : f = h :=
  funext fun l => le_antisymm (le_of_initial hg hf hh.mono hh.mem l) (le_of_initial hg hh hf.mono hf.mem l)

/-- The map into the core. -/
theorem initial_ex {e : ℕ → Tri O} (hg : Generation k s) (he : Fair emp e) :
    ∃ E : Lt s ≃r ((· < ·) : Cx k e → Cx k e → Prop), IsInitial s fun l => val (canon (· ≤ 2) true) k e (E l).1 := by
  have hS := presents_canon (· ≤ 2) true
  obtain ⟨g1, g2, g3, g4⟩ := core_generated hS he
  have hc : Core 2 true = sourceCore 2 true (canon (· ≤ 2) true) := core_eq 2
  obtain ⟨E⟩ := iso_run hg he
  refine ⟨E, fun l l' h => g1 k _ (E l).2 _ (E l').2 (E.map_rel_iff.2 h), fun l => hc ▸ g2 k _ (E l).2, fun l x hx h => ?_⟩
  obtain ⟨m, hm, h'⟩ := g3 k _ (E l).2 x (hc ▸ hx) h
  exact ⟨E.symm ⟨m, hm⟩, by simpa using h'⟩

end core

theorem initialSegments : InitialSegments := by
  intro k s hg
  obtain ⟨e, he⟩ := fair_ex
  obtain ⟨E, h⟩ := initial_ex hg he
  exact ⟨_, h, fun f hf => initial_unique hg hf h⟩

theorem union : Union := by
  refine ⟨fun k s s' f f' hg hg' hf hf' => ?_, fun x hx => ?_⟩
  · obtain ⟨g, hG⟩ := cov_succ hg hg'
    obtain ⟨u, hu⟩ := sums_map (X := ⋃ n, (s n).pts) (Y := ⋃ n, (s' n).pts) (f := g) (fun x hx y hy h => hG.mono x (u_E (s := s) ▸ hx) y (u_E (s := s) ▸ hy) h)
      fun x hx => u_E (s := s') ▸ hG.mem x (u_E (s := s) ▸ hx)
    rintro _ ⟨l, rfl⟩
    have h := le_of_initial hg hf (h := fun l => f' (u l)) (fun l l' h => hf'.mono _ _ (hu l l' h)) (fun l => hf'.mem _) l
    rcases h.eq_or_lt with h | h
    · exact ⟨_, h.symm⟩
    · exact hf'.initial _ _ (hf.mem l) h
  · obtain ⟨e, he⟩ := fair_ex
    have hc : Core 2 true = sourceCore 2 true (canon (· ≤ 2) true) := core_eq 2
    obtain ⟨-, -, -, g4⟩ := core_generated (presents_canon (· ≤ 2) true) he
    obtain ⟨k, m, hm, h⟩ := (g4 x).1 (hc ▸ hx)
    refine ⟨k, fun s f hg hf => ?_⟩
    obtain ⟨E, hE⟩ := initial_ex hg he
    rw [initial_unique hg hf hE]
    exact ⟨E.symm ⟨m, hm⟩, by simpa using h⟩

theorem typeIsSup : TypeIsSup := by
  intro s θ κ hg hθ hκ
  obtain ⟨e, he⟩ := fair_ex
  haveI := fun k => cx_wo k e
  obtain rfl : κ = canonicalCoreType 2 true := hasType_unique hκ (Strength.core_type 2)
  have h : ∀ k, θ k = type ((· < ·) : Cx k e → Cx k e → Prop) := fun k => by
    obtain ⟨E⟩ := iso_run (hg k) he
    obtain ⟨b⟩ := hasType_type ((· < ·) : Cx k e → Cx k e → Prop)
    exact hasType_unique (hθ k) ⟨E.trans b⟩
  rw [LogicUnity.CrossRepo.RoadCoreGen.core_type he, funext h]
  exact isLUB_ciSup Ordinal.bddAbove_of_small

theorem recursive : Recursive := by
  refine ⟨Rk, rkP.computablePred, fun k x y h => ⟨⟨h.1, h.1, le_rfl⟩, h.2.1, h.2.1, le_rfl⟩, fun k s hg => ?_⟩
  obtain ⟨e, he⟩ := fair_ex
  obtain ⟨E⟩ := iso_run hg he
  obtain ⟨E'⟩ := iso_run (prog_gen k tl tl_often) he
  obtain ⟨c, hc⟩ := rk_iso k
  let F := E.trans E'.symm
  refine ⟨F.toEquiv.trans c, fun l l' => Iff.trans ?_ (hc (F l) (F l'))⟩
  have h : (F l').1 < (F l).1 ↔ l'.1 < l.1 := F.map_rel_iff (a := l') (b := l)
  rw [← not_lt, ← not_lt, h]

/-- **All statements of `RoadCoreTwoPlain`.** -/
theorem coreTwo : Results := ⟨programGenerates, wellOrdered, initialSegments, union, typeIsSup, recursive⟩

end LogicUnity.CoreTwo
