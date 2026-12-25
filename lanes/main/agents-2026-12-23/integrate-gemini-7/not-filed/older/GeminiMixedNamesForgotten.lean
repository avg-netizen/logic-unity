import LogicUnity.CrossRepo.RoadCrossRootMainBenchForgetDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOccFront
import LogicUnity.CrossRepo.RealizeCompletionRecoverFront
import LogicUnity.CrossRepo.RealizeCompletionRaise

/-!
# NAMES FORGOTTEN for Mixed tapes (rows 1 and 11 of BLOCKED-OPUS56.md)

This module resolves the Mixed case of `NAMES FORGOTTEN` (`ROADMAP.md`, touching
rows 1 and 11 of `lanes/main/BLOCKED-OPUS56.md`) over the benchmark interface
`RoadCrossRootMainBench{Def,ForgetDef,ForgetIff,Mixed,OccFront}` and the settled-label
completion machinery `RealizeCompletion.{Labels,Raise}`.

Main results (all Lean-checked, zero `sorry`, zero `native_decide`, standard axioms only):

1. **Independent `Leveled`-free named level (`pinnedCharts`)**:
   `pinnedCharts K` pairs each tape `P` with a concrete admitted chart `xs`.
   For every `ComputablePred K` (in particular `InLanguage epsStep` and `Valid`),
   `(pinnedCharts K).Passes` holds **unconditionally** (no `Leveled` hypothesis,
   no call to `front`).

2. **Minimality-free `Refines.search` refinement (`searchRef`)**:
   Under `H : Leveled`, `searchRef H dK` refines `charts K E` into `pinnedCharts K`
   via `Level.Refines.search` by enumerating all charts in the box `[0, budget H P]`
   and filtering by `K` and `chk`, without ever testing minimality or invoking `front`.
   (Honest scope: the box bound `budget H P` still depends on `H : Leveled`.)

3. **Exact singleton-refinement equivalence for `MixedLeast` (Row 11 / MIXED-MINIMA)**:
   - `least_of_refines_singleton`: ANY refinement `Refines F w () φ` of `charts K E`
     from a level `N` with `N.Least w` having `(F P).length ≤ 1` for all `P` with `K P`
     forces `(charts K E).Least ()` (even without computability of `F`).
   - `charts_least_iff_singleton_refines` / `mixedLeast_iff_singleton_refines`:
     Under `H : Leveled`, `MixedLeast` holds iff `charts (InLanguage epsStep) E` admits
     a computable `Refines` from a `Passes` level with `(F P).length ≤ 1` everywhere.
   - `valid_no_singleton_refines`: Under `H : Leveled`, NO level `N` with `N.Least w`
     can refine `charts Valid E` with `(F Counter.tape).length ≤ 1`.

4. **Exactness and recovery obstructions on Mixed**:
   - `charts_carries_act` & `admitted_infinite`: Under `H : Leveled`, every `(initial H).act h`
     carries copies of `charts K E`, and every valid tape `P` (in particular every Mixed tape)
     has infinitely many admitted charts.
   - `charts_not_exact_finite_copies`: No finite list of named references whose patterns
     each have finitely many copies (e.g. `pinnedCharts` or `listed`) can cover all
     admitted charts of any valid tape `P` (including every Mixed tape).
   - `pinnedCharts_not_carries_root`: `(initial H).act (root H)` carries `charts (InLanguage epsStep) E`
     but does not carry `pinnedCharts (InLanguage epsStep)`.

5. **Completion-compatible refinement (`labelRef`) — first instance of `Refines.completes`**:
   Expressing `RealizeCompletion.projectAll P ks` as an explicit coordinate projection
   `Proj (RelEmbedding.refl _) (projIdx P ks)`, the settled-label list `Labels.labels H P`
   gives a `Refines` of `charts Valid E` (and `charts (InLanguage epsStep) E`) into
   `pinnedCharts Valid` to which `Level.Refines.completes` applies for every allowed
   completion history `ks` (`labelRef_completes`, `labelRef_completes_mixed`).
-/

namespace LogicUnity.CrossRepo.GeminiMixedNamesForgotten

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.RealizeTapeRecognition
open LogicUnity.CrossRepo.RealizeTapePointwise
open LogicUnity.CrossRepo.RoadmapFront
open LogicUnity.CrossRepo.RealizeCompletion
open LogicUnity.CrossRepo.RealizeCompletion.Labels
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open AppDyadicCritical (Leveled initial root)
open LogicUnity.CrossRepo.PointerCover.Stack (Mixed)
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse (InLanguage decode decode_spec)
open BOPath.Above.Product (epsStep epsilon_jump)

set_option autoImplicit false

/-! ## 1. Independent `Leveled`-free named level `pinnedCharts` -/

/-- A named level whose patterns are tapes paired with an explicit admitted chart `(P, xs)`.
Defined without `Leveled` and without `front`. -/
def pinnedCharts (K : Pat → Prop) : Level.{0, 0} where
  Pat := Pat × List ℕ
  size q := q.1.length + 2
  size_comp := Computable.succ.comp (Computable.succ.comp (Computable.list_length.comp .fst))
  World := Unit
  Pt _ := ℕ
  Copy q _ c := K q.1 ∧ Admitted q.1 (List.ofFn c) ∧ List.ofFn c = q.2
  Emb _ _ g :=
    ∀ q (c : Fin (q.1.length + 2) → ℕ),
      (K q.1 ∧ Admitted q.1 (List.ofFn c) ∧ List.ofFn c = q.2) →
      K q.1 ∧ Admitted q.1 (List.ofFn (g ∘ c)) ∧ List.ofFn (g ∘ c) = q.2

section PinnedCharts
variable (K : Pat → Prop)

theorem pinnedCharts_occurs (q : Pat × List ℕ) :
    (pinnedCharts K).Occurs q () ↔ K q.1 ∧ Admitted q.1 q.2 := by
  constructor
  · rintro ⟨c, hk, ha, he⟩
    exact ⟨hk, he ▸ ha⟩
  · rintro ⟨hk, ha⟩
    obtain ⟨c, he⟩ := exists_tuple ha
    exact ⟨c, hk, he ▸ ha, he.symm⟩

theorem pinnedCharts_leastCopy {q : Pat × List ℕ} {c : Fin (q.1.length + 2) → ℕ}
    (hc : (pinnedCharts K).Copy q () c) : (pinnedCharts K).LeastCopy q () c := by
  refine ⟨hc, fun d hd => ?_⟩
  have heq : c = d := List.ofFn_injective (hc.2.2.trans hd.2.2.symm)
  exact heq.le

theorem pinnedCharts_occ (hK : ComputablePred K) : (pinnedCharts K).Occ () := by
  obtain ⟨_, k⟩ := hK
  refine computablePred_of
    (Primrec.and.to_comp.comp (k.comp .fst) (c_chk.comp (.pair .fst .snd)))
    fun q => ?_
  rw [Bool.and_eq_true, decide_eq_true_iff, chk_eq, check_iff]
  exact (pinnedCharts_occurs K q).symm

/-- Point-value comparison for `pinnedCharts K`: compare `q₁.2[i]` and `q₂.2[j]` directly. -/
def pinnedCmp (x : ((Pat × List ℕ) × ℕ) × ((Pat × List ℕ) × ℕ)) : Bool :=
  decide (at0 x.1.1.2 x.1.2 ≤ at0 x.2.1.2 x.2.2)

theorem pinnedCmp_computable : Computable pinnedCmp := by
  have a : Computable fun x : ((Pat × List ℕ) × ℕ) × ((Pat × List ℕ) × ℕ) => at0 x.1.1.2 x.1.2 :=
    c_at0.comp ((Computable.snd.comp (Computable.fst.comp .fst)).pair (Computable.snd.comp .fst))
  have b : Computable fun x : ((Pat × List ℕ) × ℕ) × ((Pat × List ℕ) × ℕ) => at0 x.2.1.2 x.2.2 :=
    c_at0.comp ((Computable.snd.comp (Computable.fst.comp .snd)).pair (Computable.snd.comp .snd))
  exact Primrec.nat_le.decide.to_comp.comp a b

theorem pinnedCharts_uniform : (pinnedCharts K).Uniform := by
  refine ⟨pinnedCmp, pinnedCmp_computable, fun _ p q ⟨c, hc⟩ ⟨d, hd⟩ => ?_⟩
  refine ⟨c, d, pinnedCharts_leastCopy K hc, pinnedCharts_leastCopy K hd, fun i j => ?_⟩
  simp only [pinnedCmp, decide_eq_true_eq, at0_eq]
  have hi : read p.2 i.1 = c i := by
    rw [← hc.2.2, read_pos (by simp), List.getElem_ofFn]
  have hj : read q.2 j.1 = d j := by
    rw [← hd.2.2, read_pos (by simp), List.getElem_ofFn]
  rw [hi, hj]

/-- **Unconditional `Level.Passes` for `pinnedCharts K`** (no `Leveled` hypothesis). -/
theorem pinnedCharts_passes (hK : ComputablePred K) : (pinnedCharts K).Passes :=
  Level.passes_of (fun _ => pinnedCharts_occ K hK) (pinnedCharts_uniform K) fun _ _ _ => Iff.rfl

/-- Unconditional `Passes` for pinned Mixed charts. -/
theorem pinnedMixed_passes : (pinnedCharts (InLanguage epsStep)).Passes :=
  pinnedCharts_passes (InLanguage epsStep) mixedOcc

/-- Unconditional `Passes` for pinned Valid charts. -/
theorem pinnedValid_passes : (pinnedCharts Valid).Passes :=
  pinnedCharts_passes Valid RoadCrossRoot.Comp.valid_computable

end PinnedCharts

/-! ## 2. Minimality-free `Refines.search` refinement for `charts K E` -/

section SearchRef

/-- Candidate pinned references for `P` from the bounding box `[0, budget H P (P.length + 2)]`.
No minimality filter (`front`) is called. -/
def searchCand (H : Leveled) (P : Pat) : List ((Pat × List ℕ) × List ℕ) :=
  (subs (List.range (budget H P (P.length + 2) + 1)) (P.length + 2)).map fun xs =>
    ((P, xs), List.range (P.length + 2))

theorem searchCand_computable (H : Leveled) : Computable (searchCand H) := by
  have len : Computable fun P : Pat => P.length + 2 :=
    Computable.succ.comp (Computable.succ.comp Computable.list_length)
  have bnd : Computable fun P : Pat => budget H P (P.length + 2) + 1 :=
    Computable.succ.comp ((budget_computable H).comp (.pair .id len))
  have lst : Computable fun P : Pat => subs (List.range (budget H P (P.length + 2) + 1)) (P.length + 2) :=
    c_subs.comp (.pair (Primrec.list_range.to_comp.comp bnd) len)
  refine map_comp (g := fun (P : Pat) (xs : List ℕ) => ((P, xs), List.range (P.length + 2))) lst ?_
  exact Computable.pair (.pair .fst .snd) (Primrec.list_range.to_comp.comp (len.comp .fst))

/-- Decidable soundness predicate for a candidate reference: `K P ∧ Admitted P xs`. -/
def searchSound (dK : Pat → Bool) (P : Pat) (q : (Pat × List ℕ) × List ℕ) : Bool :=
  dK P && chk P q.1.2

theorem searchSound_computable {dK : Pat → Bool} (hdK : Computable dK) :
    Computable fun x : Pat × ((Pat × List ℕ) × List ℕ) => searchSound dK x.1 x.2 :=
  Primrec.and.to_comp.comp (hdK.comp .fst) (c_chk.comp (.pair .fst (Computable.snd.comp (Computable.fst.comp .snd))))

/-- The minimality-free refinement computed by `Level.Refines.search`. -/
def searchRef (H : Leveled) (dK : Pat → Bool) (P : Pat) : List ((Pat × List ℕ) × List ℕ) :=
  (searchCand H P).filter (searchSound dK P)

private theorem proj_range_iff {m : ℕ} (c d : Fin m → ℕ) :
    Proj (RelEmbedding.refl (α := ℕ) (· ≤ ·)) (List.range m) c d ↔ c = d := by
  constructor
  · intro h
    funext i
    obtain ⟨j, e, k⟩ := h.2 i
    rw [List.getElem?_range i.2] at e
    obtain rfl : i = j := Fin.ext (Option.some.inj e)
    exact k
  · rintro rfl
    exact ⟨List.length_range, fun i => ⟨i, List.getElem?_range i.2, rfl⟩⟩

/-- **Minimality-free `Refines.search` theorem for `charts K E`**:
computes a finite list of `pinnedCharts K` references without invoking `front` or testing
minimality, leaving minimality to `pinnedCharts K`'s own comparison. -/
theorem searchRef_spec (H : Leveled) {K : Pat → Prop} (E : (ℕ → ℕ) → Prop)
    {dK : Pat → Bool} (hdK : Computable dK) (hspec : ∀ P, dK P = true ↔ K P) :
    Computable (searchRef H dK) ∧
    Level.Refines (N := pinnedCharts K) (R := charts K E)
      (searchRef H dK) () () (RelEmbedding.refl _) := by
  refine ⟨sift_comp (searchCand_computable H) (searchSound_computable hdK), ?_, ?_, ?_⟩
  · intro P q hq
    obtain ⟨xs, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    exact ⟨List.length_range, fun i hi => List.mem_range.mp hi⟩
  · intro P q hq c d hc hp
    obtain ⟨xs, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    obtain rfl := (proj_range_iff c d).mp hp
    exact ⟨hc.1, hc.2.1⟩
  · intro P d hd
    obtain ⟨c₀, hle, hmin⟩ := (charts_front K E H hd.1).2 d hd
    have hmem : List.ofFn c₀ ∈ front H P := (charts_front K E H hd.1).1 c₀ |>.mp hmin
    have hpool : List.ofFn c₀ ∈ pool P (budget H P (P.length + 2)) :=
      (List.mem_filter.mp hmem).1
    rw [pool_eq, poolC, List.mem_filter] at hpool
    have hsub : List.ofFn c₀ ∈ subs (List.range (budget H P (P.length + 2) + 1)) (P.length + 2) :=
      hpool.1
    refine ⟨((P, List.ofFn c₀), List.range (P.length + 2)),
      List.mem_filter.mpr ⟨List.mem_map_of_mem hsub, ?_⟩, c₀, c₀, ⟨hd.1, hmin.prop.2, rfl⟩,
      (proj_range_iff c₀ c₀).mpr rfl, hle⟩
    simp only [searchSound, Bool.and_eq_true, hspec, chk_eq, check_iff]
    exact ⟨hd.1, hmin.prop.2⟩

/-- Specialization of `searchRef_spec` to Mixed tapes (`InLanguage epsStep`). -/
theorem mixed_searchRef_spec (H : Leveled) (E : (ℕ → ℕ) → Prop) :
    ∃ F : Pat → List ((Pat × List ℕ) × List ℕ),
      Computable F ∧
      Level.Refines (N := pinnedCharts (InLanguage epsStep))
        (R := charts (InLanguage epsStep) E) F () () (RelEmbedding.refl _) := by
  obtain ⟨_, hdK⟩ := mixedOcc
  exact ⟨searchRef H (fun P => decide (InLanguage epsStep P)),
    searchRef_spec H E hdK (fun P => decide_eq_true_iff)⟩

/-- Specialization of `searchRef_spec` to all Valid tapes (`Valid`). -/
theorem valid_searchRef_spec (H : Leveled) (E : (ℕ → ℕ) → Prop) :
    ∃ F : Pat → List ((Pat × List ℕ) × List ℕ),
      Computable F ∧
      Level.Refines (N := pinnedCharts Valid) (R := charts Valid E)
        F () () (RelEmbedding.refl _) := by
  obtain ⟨_, hdK⟩ := RoadCrossRoot.Comp.valid_computable
  exact ⟨searchRef H (fun P => decide (Valid P)),
    searchRef_spec H E hdK (fun P => decide_eq_true_iff)⟩

end SearchRef

/-! ## 3. Exact singleton-refinement characterization of `MixedLeast` (Row 11) -/

section SingletonRefines

/-- **Core bridge**: If ANY level `N` with `N.Least w` refines `charts K E` with at most one
reference per `P` (not even assuming computability of `F`), then `charts K E` has unique
pointwise-least copies (`Least ()`). -/
theorem least_of_refines_singleton {K : Pat → Prop} {E : (ℕ → ℕ) → Prop}
    {N : Level.{0, 0}} {w : N.World} {φ : N.Pt w ↪o ℕ}
    {F : Pat → List (N.Pat × List ℕ)}
    (hR : Level.Refines (N := N) (R := charts K E) F w () φ)
    (hL : N.Least w)
    (h1 : ∀ P, K P → (F P).length ≤ 1) :
    (charts K E).Least () := by
  intro P ⟨d, hd⟩
  obtain ⟨q, hq, c, d₀, hc, hp, _⟩ := hR.exhaust P d hd
  obtain ⟨c₀, hc₀⟩ := hL q.1 ⟨c, hc⟩
  obtain ⟨e₀, he₀⟩ := (hR.fits P q hq).proj (φ := φ) c₀
  refine ⟨e₀, hR.sound P q hq c₀ e₀ hc₀.1 he₀, fun d' hd' => ?_⟩
  obtain ⟨q', hq', c', d'', hc', hp', hle'⟩ := hR.exhaust P d' hd'
  have hlen : (F P).length ≤ 1 := h1 P hd.1
  have hqq' : q = q' := by
    rcases hF : F P with _ | ⟨a, l⟩
    · rw [hF] at hq; exact absurd hq List.not_mem_nil
    · have hl : l = [] := by
        rw [hF, List.length_cons] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hl
      rw [hF] at hq hq'
      exact (List.mem_singleton.mp hq).trans (List.mem_singleton.mp hq').symm
  subst hqq'
  have hle_c : c₀ ≤ c' := hc₀.2 c' hc'
  exact (he₀.mono φ.monotone hp' hle_c).trans hle'

/-- Under `H : Leveled`, `(charts K E).Least ()` is equivalent to the existence of a computable
singleton-list `Refines` from a `Passes` level. -/
theorem charts_least_iff_singleton_refines (H : Leveled) {K : Pat → Prop}
    (E : (ℕ → ℕ) → Prop) (hK : ComputablePred K) :
    (charts K E).Least () ↔
      ∃ (N : Level.{0, 0}) (w : N.World) (φ : N.Pt w ↪o ℕ)
        (F : Pat → List (N.Pat × List ℕ)),
        N.Passes ∧ Computable F ∧
        Level.Refines (N := N) (R := charts K E) F w () φ ∧
        ∀ P, (F P).length ≤ 1 := by
  constructor
  · intro hL
    obtain ⟨_, hdK⟩ := hK
    let F : Pat → List ((Pat × List ℕ) × List ℕ) := fun P =>
      if decide (K P) = true then
        (front H P).map fun xs => ((P, xs), List.range (P.length + 2))
      else []
    have hF_comp : Computable F := by
      have len : Computable fun P : Pat => P.length + 2 :=
        Computable.succ.comp (Computable.succ.comp Computable.list_length)
      have m : Computable fun P : Pat =>
          (front H P).map fun xs => ((P, xs), List.range (P.length + 2)) :=
        map_comp (g := fun (P : Pat) (xs : List ℕ) => ((P, xs), List.range (P.length + 2)))
          (front_computable H)
          (Computable.pair (.pair .fst .snd) (Primrec.list_range.to_comp.comp (len.comp .fst)))
      exact Computable.cond hdK m (.const [])
    refine ⟨pinnedCharts K, (), RelEmbedding.refl _, F,
      pinnedCharts_passes K hK, hF_comp, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro P q hq
        by_cases hP : K P
        · simp only [F, decide_eq_true hP, ↓reduceIte, List.mem_map] at hq
          obtain ⟨xs, -, rfl⟩ := hq
          exact ⟨List.length_range, fun i hi => List.mem_range.mp hi⟩
        · simp only [F, decide_eq_false hP, Bool.false_eq_true, ↓reduceIte] at hq
          exact absurd hq List.not_mem_nil
      · intro P q hq c d hc hp
        by_cases hP : K P
        · simp only [F, decide_eq_true hP, ↓reduceIte, List.mem_map] at hq
          obtain ⟨xs, -, rfl⟩ := hq
          obtain rfl := (proj_range_iff c d).mp hp
          exact ⟨hc.1, hc.2.1⟩
        · simp only [F, decide_eq_false hP, Bool.false_eq_true, ↓reduceIte] at hq
          exact absurd hq List.not_mem_nil
      · intro P d hd
        obtain ⟨c₀, hle, hmin⟩ := (charts_front K E H hd.1).2 d hd
        have hmem : List.ofFn c₀ ∈ front H P := (charts_front K E H hd.1).1 c₀ |>.mp hmin
        refine ⟨((P, List.ofFn c₀), List.range (P.length + 2)), ?_, c₀, c₀,
          ⟨hd.1, hmin.prop.2, rfl⟩, (proj_range_iff c₀ c₀).mpr rfl, hle⟩
        simp only [F, decide_eq_true hd.1, ↓reduceIte]
        exact List.mem_map_of_mem hmem
    · intro P
      by_cases hP : K P
      · simp only [F, decide_eq_true hP, ↓reduceIte, List.length_map]
        by_cases hocc : (charts K E).Occurs P ()
        · obtain ⟨c₀, hc₀⟩ := hL P hocc
          have hsub : ∀ xs ∈ front H P, xs = List.ofFn c₀ := by
            intro xs hxs
            have hmin : MinimalChart P xs := (exact_front H).mp hxs
            obtain ⟨c, rfl⟩ := exists_tuple hmin.1
            have hmc : Minimal ((charts K E).Copy P ()) c :=
              (charts_front K E H hP).1 c |>.mpr hxs
            have hle : c₀ ≤ c := hc₀.2 c hmc.prop
            exact congrArg List.ofFn (le_antisymm (hmc.le_of_le hc₀.1 hle) hle)
          rcases hf : front H P with _ | ⟨a, l⟩
          · exact Nat.zero_le 1
          · rcases l with _ | ⟨b, l'⟩
            · exact le_rfl
            · have ha : a = List.ofFn c₀ := hsub a (by rw [hf]; exact List.mem_cons_self ..)
              have hb : b = List.ofFn c₀ := hsub b (by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hnd : (front H P).Nodup := by
                unfold front
                exact (List.nodup_sublistsLen _ List.nodup_range |>.filter _).filter _
              rw [hf, List.nodup_cons] at hnd
              exact absurd (ha.trans hb.symm ▸ List.mem_cons_self ..) hnd.1
        · have hempty : front H P = [] := by
            by_contra hne
            obtain ⟨xs, hxs⟩ := List.exists_mem_of_ne_nil _ hne
            have ha := ((exact_front H).mp hxs).1
            obtain ⟨c, rfl⟩ := exists_tuple ha
            exact hocc ⟨c, hP, ha⟩
          rw [hempty]; exact Nat.zero_le 1
      · simp only [F, decide_eq_false hP, Bool.false_eq_true, ↓reduceIte, List.length_nil]
        exact Nat.zero_le 1
  · rintro ⟨N, w, φ, F, hP, -, hR, h1⟩
    exact least_of_refines_singleton hR (hP.least w) (fun P _ => h1 P)

/-- **Exact link between `NAMES FORGOTTEN` and `MIXED-MINIMA` (`MixedLeast`)**:
`MixedLeast` holds iff, under `Leveled`, `charts (InLanguage epsStep) _` admits a computable
singleton-list `Refines` from a `Passes` level. -/
theorem mixedLeast_iff_singleton_refines :
    MixedLeast ↔
      ∀ (H : Leveled),
        ∃ (N : Level.{0, 0}) (w : N.World) (φ : N.Pt w ↪o ℕ)
          (F : Pat → List (N.Pat × List ℕ)),
          N.Passes ∧ Computable F ∧
          Level.Refines (N := N) (R := charts (InLanguage epsStep) fun _ => True)
            F w () φ ∧
          ∀ P, (F P).length ≤ 1 :=
  forall_congr' fun H => charts_least_iff_singleton_refines H (fun _ => True) mixedOcc

/-- **Impossibility of singleton refinement for all valid tapes (`Valid`)**:
Under `H : Leveled`, NO level `N` with `N.Least w` (even non-computably) can refine
`charts Valid E` with at most one reference on `Counter.tape`. -/
theorem valid_no_singleton_refines (H : Leveled) (E : (ℕ → ℕ) → Prop)
    (N : Level.{0, 0}) (w : N.World) (φ : N.Pt w ↪o ℕ)
    (F : Pat → List (N.Pat × List ℕ))
    (hR : Level.Refines (N := N) (R := charts Valid E) F w () φ)
    (hL : N.Least w) :
    ¬ (F Counter.tape).length ≤ 1 := by
  intro h1
  have hocc : (charts Valid E).Occurs Counter.tape () :=
    (charts_occurs Valid E H Counter.tape).mpr ⟨Counter.valid, Counter.valid⟩
  obtain ⟨d, hd⟩ := hocc
  obtain ⟨q, hq, c, -, hc, -, -⟩ := hR.exhaust Counter.tape d hd
  obtain ⟨c₀, hc₀⟩ := hL q.1 ⟨c, hc⟩
  obtain ⟨e₀, he₀⟩ := (hR.fits Counter.tape q hq).proj (φ := φ) c₀
  have hleast : (charts Valid E).LeastCopy Counter.tape () e₀ := by
    refine ⟨hR.sound Counter.tape q hq c₀ e₀ hc₀.1 he₀, fun d' hd' => ?_⟩
    obtain ⟨q', hq', c', d'', hc', hp', hle'⟩ := hR.exhaust Counter.tape d' hd'
    have hqq' : q = q' := by
      rcases hF : F Counter.tape with _ | ⟨a, l⟩
      · rw [hF] at hq; exact absurd hq List.not_mem_nil
      · have hl : l = [] := by
          rw [hF, List.length_cons] at h1
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hl
        rw [hF] at hq hq'
        exact (List.mem_singleton.mp hq).trans (List.mem_singleton.mp hq').symm
    subst hqq'
    exact (he₀.mono φ.monotone hp' (hc₀.2 c' hc')).trans hle'
  exact Counter.no_least H ⟨_, (least_chart Valid E e₀ Counter.valid).mp hleast⟩

end SingletonRefines

/-! ## 4. Exactness and recovery obstructions on Mixed -/

section Obstructions

/-- Every element `h` of the canonical algebra `initial H` carries copies of `charts K E`. -/
theorem charts_carries_act (H : Leveled) (K : Pat → Prop) (E : (ℕ → ℕ) → Prop)
    (h : (initial H).A) :
    (charts K E).Carries () () ((initial H).act h) := by
  intro P c hc
  refine ⟨hc.1, ?_⟩
  have heq : List.ofFn ((initial H).act h ∘ c) = (List.ofFn c).map ((initial H).act h) := by
    rw [List.map_ofFn]
  rw [heq]
  exact map_admitted hc.2 h

private theorem root_act_zero_pos (H : Leveled) : 0 < (initial H).act (root H) 0 := by
  have hcrit : (initial H).crit (root H) = 0 := by
    have := RealizeTapeRecognition.initial_gamma H 0
    simpa [OmegaLinedSeeds.gamma] using this
  have hlt := (initial H).crit_lt (root H)
  rwa [hcrit] at hlt

private theorem iter_root_act_strictMono (H : Leveled) :
    StrictMono fun n : ℕ => ((initial H).act (root H))^[n] 0 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero => exact root_act_zero_pos H
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using (initial H).act_strictMono (root H) ih

private theorem iter_root_act_gt_self (H : Leveled) (x : ℕ) :
    x < (initial H).act (root H) x := by
  induction x with
  | zero => exact root_act_zero_pos H
  | succ x ih =>
    have hm := (initial H).act_strictMono (root H) (Nat.lt_succ_self x)
    omega

/-- Under `H : Leveled`, every valid tape `P` has infinitely many admitted charts. -/
theorem admitted_infinite (H : Leveled) {P : Pat} (v : Valid P) :
    {xs : List ℕ | Admitted P xs}.Infinite := by
  obtain ⟨xs₀, h₀⟩ := RealizeTapeSupply.of_F (AppReverseF.leveled_iff_ftotal.mp H) P v
  let f : ℕ → List ℕ := fun n => xs₀.map (((initial H).act (root H))^[n])
  have hf_mem : ∀ n, Admitted P (f n) := by
    intro n
    induction n with
    | zero => simpa [f] using h₀
    | succ n ih =>
      have : f (n + 1) = (f n).map ((initial H).act (root H)) := by
        simp only [f, List.map_map]
        apply List.map_congr_left
        intro x _
        exact Function.iterate_succ_apply' ((initial H).act (root H)) n x
      rw [this]
      exact map_admitted ih (root H)
  have hf_head_strict : StrictMono fun n => (f n).getD 0 0 := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hpos : 0 < xs₀.length := by rw [h₀.length]; omega
    have h1 : (f n).getD 0 0 = ((initial H).act (root H))^[n] (xs₀[0]'hpos) := by
      simp [f, List.getD_eq_getElem _ _ (by simp [hpos])]
    have h2 : (f (n + 1)).getD 0 0 = ((initial H).act (root H)) (((initial H).act (root H))^[n] (xs₀[0]'hpos)) := by
      simp [f, List.getD_eq_getElem _ _ (by simp [hpos]), Function.iterate_succ_apply']
    rw [h1, h2]
    exact iter_root_act_gt_self H _
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ hf_mem
  intro a b hab
  exact hf_head_strict.injective (congrArg (fun l => l.getD 0 0) hab)

/-- **Exactness obstruction**: Under `H : Leveled`, for any valid tape `P` with `K P`
(in particular every Mixed tape), no finite list of named references whose patterns each have
finitely many copies can cover all raw copies of `P`. -/
theorem charts_not_exact_finite_copies (H : Leveled) {K : Pat → Prop} (E : (ℕ → ℕ) → Prop)
    {P : Pat} (hK : K P) (v : Valid P)
    (N : Level.{0, 0}) (w : N.World) (φ : N.Pt w → ℕ)
    (L : List (N.Pat × List ℕ))
    (hfin : ∀ q ∈ L, {c : Fin (N.size q.1) → N.Pt w | N.Copy q.1 w c}.Finite) :
    ¬ ∀ d : Fin (P.length + 2) → ℕ, (charts K E).Copy P () d →
        ∃ q ∈ L, ∃ c, N.Copy q.1 w c ∧ Proj φ q.2 c d := by
  intro hall
  have hcopy_inf : {d : Fin (P.length + 2) → ℕ | (charts K E).Copy P () d}.Infinite := by
    refine (admitted_infinite H v).image (f := fun xs => xs) ?_ |>.mono ?_ |> fun _ => ?_
    · exact Set.injOn_id _
    · exact Set.Subset.rfl
    · intro hfin_d
      have hsub : {xs : List ℕ | Admitted P xs} ⊆
          List.ofFn '' {d : Fin (P.length + 2) → ℕ | (charts K E).Copy P () d} := by
        intro xs hxs
        obtain ⟨d, rfl⟩ := exists_tuple hxs
        exact ⟨d, ⟨hK, hxs⟩, rfl⟩
      exact admitted_infinite H v ((hfin_d.image List.ofFn).subset hsub)
  have hcov : {d : Fin (P.length + 2) → ℕ | (charts K E).Copy P () d} ⊆
      ⋃ q ∈ (L.toFinset : Set (N.Pat × List ℕ)),
        {d | ∃ c, N.Copy q.1 w c ∧ Proj φ q.2 c d} := by
    intro d hd
    obtain ⟨q, hq, c, hc, hp⟩ := hall d hd
    exact Set.mem_biUnion (List.mem_toFinset.mpr hq) ⟨c, hc, hp⟩
  have hcov_fin : (⋃ q ∈ (L.toFinset : Set (N.Pat × List ℕ)),
      {d : Fin (P.length + 2) → ℕ | ∃ c, N.Copy q.1 w c ∧ Proj φ q.2 c d}).Finite := by
    refine (L.toFinset.finite_toSet).biUnion fun q hq => ?_
    have hqL : q ∈ L := List.mem_toFinset.mp hq
    classical
    have hsub : {d : Fin (P.length + 2) → ℕ | ∃ c, N.Copy q.1 w c ∧ Proj φ q.2 c d} ⊆
        ⋃ c ∈ {c | N.Copy q.1 w c}, {d | Proj φ q.2 c d} := by
      rintro d ⟨c, hc, hp⟩
      exact Set.mem_biUnion hc hp
    refine ((hfin q hqL).biUnion fun c _ => Set.Subsingleton.finite ?_).subset hsub
    intro d₁ h₁ d₂ h₂
    exact h₁.unique h₂
  exact hcopy_inf (hcov_fin.subset hcov)

/-- **Recovery separation**: `(initial H).act (root H)` carries copies of `charts K E`
but fails to carry copies of `pinnedCharts K` whenever `K` contains at least one valid tape `P`. -/
theorem pinnedCharts_not_carries_root (H : Leveled) {K : Pat → Prop} (E : (ℕ → ℕ) → Prop)
    {P : Pat} (hK : K P) (v : Valid P) :
    (charts K E).Carries () () ((initial H).act (root H)) ∧
    ¬ (pinnedCharts K).Carries () () ((initial H).act (root H)) := by
  refine ⟨charts_carries_act H K E (root H), fun hcar => ?_⟩
  obtain ⟨xs, hxs⟩ := RealizeTapeSupply.of_F (AppReverseF.leveled_iff_ftotal.mp H) P v
  obtain ⟨c, rfl⟩ := exists_tuple hxs
  have hc : (pinnedCharts K).Copy (P, List.ofFn c) () c := ⟨hK, hxs, rfl⟩
  have hc' := hcar (P, List.ofFn c) c hc
  have h0 : (initial H).act (root H) (c ⟨0, by omega⟩) = c ⟨0, by omega⟩ := by
    have := congrArg (fun l => l.getD 0 0) hc'.2.2
    simpa [List.getD_eq_getElem] using this
  exact (iter_root_act_gt_self H (c ⟨0, by omega⟩)).ne' h0

/-- A concrete Mixed tape exists (`Mixed.zero.tape epsStep` is in `InLanguage epsStep` and `Valid`). -/
theorem exists_mixed_tape : ∃ P, InLanguage epsStep P ∧ Valid P := by
  refine ⟨(Mixed.zero).tape epsStep, ⟨Mixed.zero, by simp [Mixed.legal], rfl⟩, ?_⟩
  have h := (Mixed.literal epsilon_jump Mixed.zero (by simp [Mixed.legal])).2
  exact h.valid

end Obstructions

/-! ## 5. Completion-compatible refinement via `Labels` (`Refines.completes` instance) -/

section LabelCompletion

/-- Explicit coordinate index map for `projectAll P ks`:
entry `i` of `projectAll P ks ys` is entry `shiftAll P ks i` of `ys`. -/
def shiftAll : Pat → List ℕ → ℕ → ℕ
  | _, [], i => i
  | P, k :: ks, i =>
    shiftAll (target P k) ks (if requests P k = [] then i else shift P k i)

/-- The list of coordinate indices extracted by `projectAll P ks`. -/
def projIdx (P : Pat) (ks : List ℕ) : List ℕ :=
  (List.range (P.length + 2)).map (shiftAll P ks)

theorem shiftAll_lt : ∀ (ks : List ℕ) {P : Pat} {i : ℕ},
    Valid P → allowed P ks → i < P.length + 2 →
    shiftAll P ks i < (endTape P ks).length + 2
  | [], P, i, _, _, hi => hi
  | k :: ks, P, i, v, l, hi => by
    rw [allowed] at l
    obtain ⟨⟨b, q⟩, l'⟩ := l
    have v' : Valid (target P k) := by
      by_cases u : requests P k = []
      · obtain ⟨d, _⟩ := empty_step b u
        rwa [d]
      · exact (Step.mk v b q u).valid
    unfold shiftAll endTape
    by_cases u : requests P k = []
    · rw [if_pos u]
      obtain ⟨d, _⟩ := empty_step b u
      have hi' : i < (target P k).length + 2 := by rwa [d]
      exact shiftAll_lt ks v' l' hi'
    · rw [if_neg u]
      exact shiftAll_lt ks v' l' ((Step.mk v b q u).shift_lt hi)

theorem projIdx_fits {P : Pat} {ks : List ℕ} (v : Valid P) (l : allowed P ks) :
    Fits (projIdx P ks) ((endTape P ks).length + 2) (P.length + 2) := by
  refine ⟨by simp [projIdx], fun j hj => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
  exact shiftAll_lt ks v l (List.mem_range.mp hi)

theorem read_projectAll : ∀ (ks : List ℕ) {P : Pat} {ys : List ℕ} {i : ℕ},
    Valid P → allowed P ks → ys.length = (endTape P ks).length + 2 → i < P.length + 2 →
    read (projectAll P ks ys) i = read ys (shiftAll P ks i)
  | [], P, ys, i, _, _, _, _ => rfl
  | k :: ks, P, ys, i, v, l, hlen, hi => by
    rw [allowed] at l
    obtain ⟨⟨b, q⟩, l'⟩ := l
    have v' : Valid (target P k) := by
      by_cases u : requests P k = []
      · obtain ⟨d, _⟩ := empty_step b u; rwa [d]
      · exact (Step.mk v b q u).valid
    unfold projectAll shiftAll
    by_cases u : requests P k = []
    · rw [if_pos u, if_pos u]
      obtain ⟨d, _⟩ := empty_step b u
      have hi' : i < (target P k).length + 2 := by rwa [d]
      exact read_projectAll ks v' l' hlen hi'
    · rw [if_neg u, if_neg u]
      have s := Step.mk v b q u
      rw [read_project hi]
      exact read_projectAll ks v' l' hlen (s.shift_lt hi)

theorem len_projectAll : ∀ (ks : List ℕ) {P : Pat} {ys : List ℕ},
    Valid P → allowed P ks → ys.length = (endTape P ks).length + 2 →
    (projectAll P ks ys).length = P.length + 2
  | [], P, ys, _, _, hlen => hlen
  | k :: ks, P, ys, v, l, hlen => by
    rw [allowed] at l
    obtain ⟨⟨b, q⟩, l'⟩ := l
    unfold projectAll
    by_cases u : requests P k = []
    · rw [if_pos u]
      obtain ⟨d, _⟩ := empty_step b u
      have v' : Valid (target P k) := by rwa [d]
      have := len_projectAll ks v' l' hlen
      rwa [d] at this
    · rw [if_neg u]
      exact len_project

theorem proj_projIdx_iff {P : Pat} {ks : List ℕ} (v : Valid P) (l : allowed P ks)
    (c : Fin ((endTape P ks).length + 2) → ℕ) (d : Fin (P.length + 2) → ℕ) :
    Proj (RelEmbedding.refl (α := ℕ) (· ≤ ·)) (projIdx P ks) c d ↔
      List.ofFn d = projectAll P ks (List.ofFn c) := by
  have hlen_c : (List.ofFn c).length = (endTape P ks).length + 2 := List.length_ofFn
  have hlen_p : (projectAll P ks (List.ofFn c)).length = P.length + 2 :=
    len_projectAll ks v l hlen_c
  constructor
  · intro hp
    refine List.ext_getElem (by simp [hlen_p]) fun a ha _ => ?_
    have ha' : a < P.length + 2 := by simpa using ha
    obtain ⟨i, hi_get, hi_eq⟩ := hp.2 ⟨a, ha'⟩
    have hget : (projIdx P ks)[a]? = some (shiftAll P ks a) := by
      simp [projIdx, List.getElem?_range ha']
    have hi_val : i.1 = shiftAll P ks a := Option.some.inj (hi_get.symm.trans hget)
    rw [List.getElem_ofFn, ← hi_eq]
    change c i = (projectAll P ks (List.ofFn c))[a]'(by omega)
    rw [← read_pos (by omega), read_projectAll ks v l hlen_c ha',
      read_pos (by rw [hlen_c]; exact shiftAll_lt ks v l ha'), List.getElem_ofFn]
    exact congrArg c (Fin.ext hi_val)
  · intro heq
    refine ⟨by simp [projIdx], fun a => ?_⟩
    refine ⟨⟨shiftAll P ks a.1, shiftAll_lt ks v l a.2⟩, ?_, ?_⟩
    · simp [projIdx, List.getElem?_range a.2]
    · change c ⟨shiftAll P ks a.1, shiftAll_lt ks v l a.2⟩ = d a
      have h1 : (List.ofFn d)[a.1]'(by simp [a.2]) = d a := List.getElem_ofFn
      rw [← h1]
      have h2 := congrArg (fun xs => read xs a.1) heq
      rw [read_pos (by simp [a.2]), read_projectAll ks v l hlen_c a.2,
        read_pos (by rw [hlen_c]; exact shiftAll_lt ks v l a.2), List.getElem_ofFn] at h2
      exact h2.symm

/-- Settled-label refinement: each valid tape `P` is refined by the charts of `canonical P`
in `Labels.labels H P`, projected via `projIdx P (schedule P)`. -/
def labelRef (H : Leveled) (P : Pat) : List ((Pat × List ℕ) × List ℕ) :=
  if Valid P then
    (labels H P).map fun ys => ((RawCompletionConfluence.canonical P, ys), projIdx P (schedule P))
  else []

/-- **Completion-compatible `Refines` for `charts Valid E` via settled labels `Labels.labels H P`**. -/
theorem labelRef_refines (H : Leveled) (E : (ℕ → ℕ) → Prop) :
    Level.Refines (N := pinnedCharts Valid) (R := charts Valid E)
      (labelRef H) () () (RelEmbedding.refl _) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P q hq
    by_cases v : Valid P
    · simp only [labelRef, if_pos v, List.mem_map] at hq
      obtain ⟨ys, -, rfl⟩ := hq
      exact projIdx_fits v (schedule_allowed v)
    · simp only [labelRef, if_neg v] at hq
      exact absurd hq List.not_mem_nil
  · intro P q hq c d hc hp
    by_cases v : Valid P
    · simp only [labelRef, if_pos v, List.mem_map] at hq
      obtain ⟨ys, hys, rfl⟩ := hq
      have hview : List.ofFn d = view P ys := by
        rw [view, ← hc.2.2]
        exact (proj_projIdx_iff v (schedule_allowed v) c d).mp hp
      exact ⟨v, hview ▸ view_valid v hys⟩
    · simp only [labelRef, if_neg v] at hq
      exact absurd hq List.not_mem_nil
  · intro P d hd
    obtain ⟨c₀, hle, hmin⟩ := (charts_front Valid E H hd.1).2 d hd
    have hmem : List.ofFn c₀ ∈ front H P := (charts_front Valid E H hd.1).1 c₀ |>.mp hmin
    obtain ⟨ys, hys, hview⟩ := covers hmem
    have hadm : Admitted (RawCompletionConfluence.canonical P) ys := valid_label hys
    obtain ⟨c, hc_eq⟩ := exists_tuple hadm
    refine ⟨((RawCompletionConfluence.canonical P, ys), projIdx P (schedule P)), ?_,
      c, c₀, ⟨hadm.valid, hc_eq ▸ hadm, hc_eq.symm⟩, ?_, hle⟩
    · simp only [labelRef, if_pos hd.1]
      exact List.mem_map_of_mem hys
    · exact (proj_projIdx_iff hd.1 (schedule_allowed hd.1) c c₀).mpr (by rw [← hc_eq]; exact hview.symm)

/-- Local copy of `Level.Completes` from `RoadCrossRootMainBenchForgetIff`
(inlined to avoid the `MainBench.two` name clash between `BenchForgetIff` and `BenchOccTab`). -/
def LevelCompletes (L : Level.{0, 0}) (z : L.World) (p p' : L.Pat) (l : List ℕ) : Prop :=
  ∀ d, L.Copy p z d → ∃ d', L.Copy p' z d' ∧ Proj id l d' d

/-- Completion transfer along a `Refines` (same statement as `Level.Refines.completes`). -/
theorem refines_completes {N R : Level.{0, 0}} {F : R.Pat → List (N.Pat × List ℕ)}
    {w : N.World} {w' : R.World} {φ : N.Pt w ↪o R.Pt w'}
    (H : Level.Refines F w w' φ) {p p' : R.Pat} {l : List ℕ}
    (C : ∀ q ∈ F p, ∃ q' m, LevelCompletes N w q.1 q' m ∧
      ∀ c' (c : Fin (N.size q.1) → N.Pt w) (d : Fin (R.size p) → R.Pt w'),
        N.Copy q' w c' → Proj id m c' c → Proj φ q.2 c d →
        ∃ d', R.Copy p' w' d' ∧ Proj id l d' d)
    {d} (hd : R.Copy p w' d) :
    ∃ d₀ ≤ d, R.Copy p w' d₀ ∧ ∃ d', R.Copy p' w' d' ∧ Proj id l d' d₀ := by
  obtain ⟨q, hq, c, d₀, hc, k, le⟩ := H.exhaust p d hd
  obtain ⟨q', m, h1, h2⟩ := C q hq
  obtain ⟨c', hc', k'⟩ := h1 c hc
  exact ⟨d₀, le, H.sound p q hq c d₀ hc k, h2 c' c d₀ hc' k' k⟩

/-- **First Lean-checked instance of `Level.Refines.completes` on valid tapes**:
for any valid tape `P`, any allowed completion history `ks`, and any admitted chart `d` of `P`,
`refines_completes` produces `d₀ ≤ d` admitted for `P` extending to an admitted chart `d'`
of `endTape P ks` along `projIdx P ks`. -/
theorem labelRef_completes (H : Leveled) (E : (ℕ → ℕ) → Prop)
    {P : Pat} (v : Valid P) {ks : List ℕ} (l : allowed P ks)
    {d : Fin (P.length + 2) → ℕ} (hd : (charts Valid E).Copy P () d) :
    ∃ d₀ ≤ d, (charts Valid E).Copy P () d₀ ∧
      ∃ d', (charts Valid E).Copy (endTape P ks) () d' ∧
        Proj id (projIdx P ks) d' d₀ := by
  refine refines_completes (labelRef_refines H E) (p := P) (p' := endTape P ks) (l := projIdx P ks) ?_ hd
  intro q hq
  simp only [labelRef, if_pos v, List.mem_map] at hq
  obtain ⟨ys, hys, rfl⟩ := hq
  refine ⟨(RawCompletionConfluence.canonical P, ys),
    List.range ((RawCompletionConfluence.canonical P).length + 2), ?_, ?_⟩
  · intro c hc
    exact ⟨c, hc, (proj_range_iff c c).mpr rfl⟩
  · intro c' c d₀ hc' hcc' hcd
    obtain rfl := (proj_range_iff c' c).mp hcc'
    have hcanon : RawCompletionConfluence.canonical P =
        RawCompletionConfluence.canonical (endTape P ks) := stable v l
    have hys_adm : Admitted (RawCompletionConfluence.canonical P) ys := valid_label hys
    have hys_Q : ys ∈ labels H (endTape P ks) := by rwa [← invariant H v l]
    have vQ : Valid (endTape P ks) := allowed_valid v l
    have hviewQ : Admitted (endTape P ks) (view (endTape P ks) ys) := view_valid vQ hys_Q
    obtain ⟨d', hd'_eq⟩ := exists_tuple hviewQ
    refine ⟨d', ⟨vQ, hd'_eq ▸ hviewQ⟩, ?_⟩
    have hd0_eq : List.ofFn d₀ = view P ys := by
      rw [view, ← hc'.2.2]
      exact (proj_projIdx_iff v (schedule_allowed v) c d₀).mp hcd
    have hrestr : projectAll P ks (List.ofFn d') = List.ofFn d₀ := by
      rw [← hd'_eq, hd0_eq]
      exact restrict_view H v l hys_adm
    exact (proj_projIdx_iff v l d' d₀).mpr hrestr.symm

/-- Specialization of `labelRef_completes` to Mixed tapes (`InLanguage epsStep`). -/
theorem labelRef_completes_mixed (H : Leveled) (E : (ℕ → ℕ) → Prop)
    {P : Pat} (hM : InLanguage epsStep P) {ks : List ℕ} (l : allowed P ks)
    {d : Fin (P.length + 2) → ℕ} (hd : (charts (InLanguage epsStep) E).Copy P () d) :
    ∃ d₀ ≤ d, (charts (InLanguage epsStep) E).Copy P () d₀ ∧
      ∃ d', (charts Valid E).Copy (endTape P ks) () d' ∧
        Proj id (projIdx P ks) d' d₀ := by
  have v : Valid P := hd.2.valid
  obtain ⟨d₀, hle, hd₀, d', hd', hproj⟩ := labelRef_completes H E v l ⟨v, hd.2⟩
  exact ⟨d₀, hle, ⟨hM, hd₀.2⟩, d', hd', hproj⟩

end LabelCompletion

end LogicUnity.CrossRepo.GeminiMixedNamesForgotten

#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.pinnedCharts_passes
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.pinnedMixed_passes
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.pinnedValid_passes
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.searchRef_spec
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.mixed_searchRef_spec
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.valid_searchRef_spec
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.least_of_refines_singleton
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.charts_least_iff_singleton_refines
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.mixedLeast_iff_singleton_refines
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.valid_no_singleton_refines
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.charts_carries_act
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.admitted_infinite
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.charts_not_exact_finite_copies
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.pinnedCharts_not_carries_root
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.exists_mixed_tape
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.labelRef_refines
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.labelRef_completes
#print axioms LogicUnity.CrossRepo.GeminiMixedNamesForgotten.labelRef_completes_mixed
