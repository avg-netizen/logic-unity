import LogicUnity.CrossRepo.RoadCrossRootMainBenchDef
import LogicUnity.CrossRepo.RealizeTapeFront
import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RealizeTapeSupply
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.PointerCoverParseCompare

/-!
# Mixed tapes: the parts of the test that are proved

The level `charts K E`: patterns are the valid tapes with K; the only world is ℕ; the copies of a tape are its admitted
dyadic charts. Which embeddings are intended is itself open, so E is a parameter and nothing is said about `Recover`.

* `charts_occ`: under total F every valid tape has a chart, so occurrence is decidable if K is.
* `valid_not_least`: under total F the level of all valid tapes fails the first score (`Counter.no_least`).
* `charts_front`: under total F the finite list `front H P` contains exactly the minimal charts, and one of them lies below
  each chart. That `front` is `Computable` in the sense of mathlib is proved later, in `BenchOccFront` (`front_computable`), and
  with it `Front` for this level (`charts_front_level`).
* `stem_least_copy`: the least chart of the stem, with no hypothesis.
* `mixed_compare`: the ranks of Mixed tapes with base ε have a computable comparison. Here the value of a name is the rank
  of the tape, not a point of a least chart.
* `mixed_agree`: the order of the ranks of two legal terms does not depend on the family of base steps.

Open, as a statement: `MixedLeast` (least charts of Mixed tapes, under total F). `MixedOcc` (the language as a `ComputablePred`)
is stated here and proved in `BenchOcc` (`mixedOcc`).
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open LogicUnity.CrossRepo.RealizeTapePointwise LogicUnity.CrossRepo.RoadmapFront
open AppDyadicCritical (Leveled)
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open BOPath.Above BOPath.Above.Product

set_option autoImplicit false

/-- **The charts of the valid tapes with K.** -/
def charts (K : Pat → Prop) (E : (ℕ → ℕ) → Prop) : Level.{0, 0} where
  Pat := Pat
  size P := P.length + 2
  size_comp := Computable.succ.comp (Computable.succ.comp Computable.list_length)
  World := Unit
  Pt _ := ℕ
  Copy P _ c := K P ∧ Admitted P (List.ofFn c)
  Emb _ _ g := E g

section
variable (K : Pat → Prop) (E : (ℕ → ℕ) → Prop)

theorem exists_tuple {P : Pat} {xs : List ℕ} (h : Admitted P xs) : ∃ c : Fin (P.length + 2) → ℕ, xs = List.ofFn c := by
  have := h.length
  generalize P.length + 2 = n at this
  subst this
  exact ⟨fun i => xs[i], (List.ofFn_getElem).symm⟩

/-- Under total F every valid tape occurs. -/
theorem charts_occurs (H : Leveled) (P : Pat) : (charts K E).Occurs P () ↔ K P ∧ Valid P := by
  constructor
  · rintro ⟨c, k, h⟩
    exact ⟨k, h.valid⟩
  · rintro ⟨k, v⟩
    obtain ⟨xs, h⟩ := RealizeTapeSupply.of_F (AppReverseF.leveled_iff_ftotal.mp H) P v
    obtain ⟨c, rfl⟩ := exists_tuple h
    exact ⟨c, k, h⟩

theorem charts_occ (H : Leveled) (hK : ComputablePred K) : (charts K E).Occ () := by
  obtain ⟨_, k⟩ := hK
  obtain ⟨_, v⟩ := RoadCrossRoot.Comp.valid_computable
  refine computablePred_of (Primrec.and.to_comp.comp k v) fun P => ?_
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  exact (charts_occurs K E H P).symm

theorem forall₂_ofFn {n : ℕ} (c d : Fin n → ℕ) : List.Forall₂ (· ≤ ·) (List.ofFn c) (List.ofFn d) ↔ c ≤ d := by
  rw [List.forall₂_iff_get]
  simp only [List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn, true_and]
  exact ⟨fun h i => h i i.2 i.2, fun h i h1 _ => h ⟨i, h1⟩⟩

theorem least_chart {P : Pat} (c : Fin (P.length + 2) → ℕ) (k : K P) :
    (charts K E).LeastCopy P () c ↔ RealizeTapePointwise.Least P (List.ofFn c) := by
  constructor
  · rintro ⟨h, l⟩
    refine ⟨h.2, fun ys a => ?_⟩
    obtain ⟨d, rfl⟩ := exists_tuple a
    exact (forall₂_ofFn c d).mpr (l d ⟨k, a⟩)
  · rintro ⟨h, l⟩
    exact ⟨⟨k, h⟩, fun d a => (forall₂_ofFn c d).mp (l _ a.2)⟩

/-- **All valid tapes: the first score fails under total F.** -/
theorem valid_not_least (H : Leveled) : ¬ (charts Valid E).Least () := by
  intro h
  obtain ⟨c, hc⟩ := h Counter.tape ((charts_occurs _ E H _).mpr ⟨Counter.valid, Counter.valid⟩)
  exact Counter.no_least H ⟨_, (least_chart _ E c Counter.valid).mp hc⟩

/-- So the comparison and the agreement of names of least charts fail as well. -/
theorem valid_not_compare (H : Leveled) : ¬ (charts Valid E).Compare () ∧ ¬ (charts Valid E).Agree () () :=
  ⟨fun h => valid_not_least E H h.least, fun h => valid_not_least E H ((Level.agree_self _).mp h)⟩

/-- **Total F: the list `front H P` contains exactly the minimal charts**, and every chart is above one of them. -/
theorem charts_front (H : Leveled) {P : Pat} (k : K P) :
    (∀ c : Fin (P.length + 2) → ℕ, Minimal ((charts K E).Copy P ()) c ↔ List.ofFn c ∈ front H P) ∧
    ∀ d : Fin (P.length + 2) → ℕ, (charts K E).Copy P () d → ∃ c ≤ d, Minimal ((charts K E).Copy P ()) c := by
  refine ⟨fun c => Iff.trans ?_ (exact_front H).symm, fun d hd => ?_⟩
  · constructor
    · intro m
      refine ⟨m.prop.2, fun ys a l => ?_⟩
      obtain ⟨d, rfl⟩ := exists_tuple a
      have l := (forall₂_ofFn d c).mp l
      exact congrArg List.ofFn (le_antisymm l (m.le_of_le (y := d) ⟨k, a⟩ l))
    · rintro ⟨h, l⟩
      refine ⟨⟨k, h⟩, fun d a le => ?_⟩
      exact (List.ofFn_injective (l _ a.2 ((forall₂_ofFn d c).mpr le))).ge
  · exact exists_minimal_le_of_wellFoundedLT (α := Fin (P.length + 2) → ℕ) _ d hd

end

/-- The least chart of the stem. No hypothesis; this is one tape. -/
theorem stem_least_copy (E : (ℕ → ℕ) → Prop) :
    ∃ c : Fin (stem.length + 2) → ℕ, (charts Valid E).LeastCopy stem () c ∧ List.ofFn c = [0, 1, 2, 4, 256] := by
  have h := RoadStem256.stem_least
  obtain ⟨c, e⟩ := exists_tuple h.1
  exact ⟨c, (least_chart _ E c h.1.valid).mpr (e ▸ h), e.symm⟩

/-- A tape of the language lies in the class `TreeIn`, and has a rank. -/
theorem mixed_class {P : Pat} (h : InLanguage epsStep P) :
    ∃ U x, P = stem ++ U ∧ RoadCrossRoot.Calc.Gen.TreeBase U ∧ HasRankRaw P x := by
  have r : RoadCrossRoot.Calc.recognized epsStep P = true := by
    rw [RoadCrossRoot.Calc.recognized, Mixed.Normal.describe, Option.isSome_map]
    exact (decode_spec epsilon_jump.toSegment P).mpr h
  obtain ⟨U, e, t⟩ := RoadCrossRoot.Calc.Gen.mixed_tree r
  obtain ⟨p, l, rfl⟩ := h
  exact ⟨U, _, e, t, (Mixed.literal epsilon_jump p l).2⟩

/-- The comparison of two tapes by the program `cmpT`: the answer is not "greater". -/
def rankTest (n : Pat × Pat) : Bool :=
  !decide (RoadCrossRoot.Calc.Gen.cmpT (n.1.drop 3) (n.2.drop 3) = some .gt)

theorem rankTest_computable : Computable rankTest := by
  have d : Computable fun P : Pat => P.drop 3 :=
    (Primrec.list_tail.comp (Primrec.list_tail.comp Primrec.list_tail)).to_comp.of_eq fun P => by
      rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rfl
  have c : Computable fun n : Pat × Pat => RoadCrossRoot.Calc.Gen.cmpT (n.1.drop 3) (n.2.drop 3) :=
    RoadCrossRoot.Comp.compare_computable.comp (d.comp Computable.fst) (d.comp Computable.snd)
  have e : Primrec fun o : Option Ordering => !decide (o = some .gt) :=
    Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const _)).decide
  exact e.to_comp.comp c

/-- **The ranks of Mixed tapes (base ε) have a computable comparison**: the total program `cmpT`, on the larger class
`TreeIn`. Every tape of the language has a rank. -/
theorem mixed_compare : CompareBy (InLanguage epsStep) HasRankRaw := by
  refine ⟨rankTest, rankTest_computable, fun P Q hP hQ => ?_⟩
  obtain ⟨U, x, rfl, t, r⟩ := mixed_class hP
  obtain ⟨V, y, rfl, t', r'⟩ := mixed_class hQ
  obtain ⟨o, e, c⟩ := RoadCrossRoot.Calc.Gen.cmpT_spec t t' r r'
  refine ⟨x, y, r, r', ?_⟩
  have e : RoadCrossRoot.Calc.Gen.cmpT ((stem ++ U).drop 3) ((stem ++ V).drop 3) = some o := e
  rw [rankTest, e, Bool.not_eq_true', decide_eq_false_iff_not, Option.some_inj]
  exact c.ne_gt

/-- **The base steps do not matter for the order of ranks.** For two families T, S of base steps, with functions F, G,
the tapes of two legal terms have ranks in the same order. -/
theorem mixed_agree {T S : ℕ → Pat} {F G : K → K} (g : Jumps T F) (k : Jumps S G) {p q : Mixed} (hp : p.legal)
    (hq : q.legal) : ∃ x y x' y', HasRankRaw (p.tape T) x ∧ HasRankRaw (q.tape T) y ∧ HasRankRaw (p.tape S) x' ∧
      HasRankRaw (q.tape S) y' ∧ (x ≤ y ↔ x' ≤ y') := by
  refine ⟨_, _, _, _, (Mixed.literal g p hp).2, (Mixed.literal g q hq).2, (Mixed.literal k p hp).2,
    (Mixed.literal k q hq).2, ?_⟩
  exact (Mixed.cmp_spec g p q).ne_gt.symm.trans (Mixed.cmp_spec k p q).ne_gt

/-- **Open.** Under total F every Mixed tape with base ε has a pointwise least chart. -/
def MixedLeast : Prop := Leveled → (charts (InLanguage epsStep) fun _ => True).Least ()

/-- The language is a `ComputablePred`. Proved in `BenchOcc` (`mixedOcc`). -/
def MixedOcc : Prop := ComputablePred (InLanguage epsStep)

/-- `MixedLeast` for one tape at a time. -/
theorem mixedLeast_iff : MixedLeast ↔ Leveled → ∀ P, InLanguage epsStep P → Valid P →
    ∃ xs, RealizeTapePointwise.Least P xs := by
  refine imp_congr_right fun H => forall_congr' fun P => ?_
  rw [charts_occurs _ _ H, and_imp]
  refine imp_congr_right fun k => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (least_chart _ _ c k).mp hc⟩
  · rintro ⟨xs, h⟩
    obtain ⟨c, rfl⟩ := exists_tuple h.1
    exact ⟨c, (least_chart _ _ c k).mpr h⟩

end LogicUnity.CrossRepo.MainBench
