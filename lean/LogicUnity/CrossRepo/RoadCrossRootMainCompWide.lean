import LogicUnity.CrossRepo.RoadCrossRootMainCompWideProg
import LogicUnity.CrossRepo.RoadCrossRootPlainAnswers
/-!
# The test for `OrdA` and the comparisons are computable

What `RoadCrossRootMainComp` left out. `Computable`, `Partrec`, `ComputablePred` are those of mathlib.

* `leafA_computable`, **`ordA_test`**: one partial recursive test for `OrdA`; it halts on every valid tape with a rank, and its answer is never wrong, on any tape. `ordA_answers`: it answers yes and it answers no. The same for `OrdW` and `OrdP`.
* `wide_computable`, `blkA_computable`, `leafC_computable`: the blocks themselves are decided on every list of rows, by total computable tests.
* `cmpC_computable`, `cmpJ_computable`, **`compare_ranks`**: one partial recursive comparison of ranks. An answer is always right, and it says that both tapes have ranks. The domain is described exactly; `compare_pairs` lists the known classes in it. Not all pairs of `OrdC` or of `OrdA` are in the domain (`Open.CompareC` and `Open.CompareA` are refuted by `not_compareC`, `not_compareA` in `GeminiCrossRootCompareGap`, by Gemini, second reader N:check-compare-gap).

The theorems on ranks are those of `RoadCrossRootWqoYall`, `RoadCrossRootWqoXcls` and `RoadCrossRootOpsMeet`; new is only that the programs are computable. `RoadCrossRootMainCompWidePlain` has the equal forms without tables and without proofs in the terms, `RoadCrossRootMainCompWideType` the encodings.
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawLiteralReach
open RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Calc.Gen Open
private abbrev O := Ordinal.{0}
variable {P Q U : Pat} {x y : O}

/-! ## 1. Blocks -/

/-- The leaf test of `OrdA`. -/
theorem leafA_computable : Computable Wide.leafA := by
  have h : Computable fun P => Wide.leafA P := by comp
  exact h
/-- The leaf test of `OrdW`. -/
theorem leafW_computable : Computable Wide.leafWB := by
  have h : Computable fun P => Wide.leafWB P := by comp
  exact h
theorem leafPB_plain (P : Pat) : leafPB P = (lfP P).isSome := by rw [leafPB,← leafP_eq,Option.isSome_map]
/-- The leaf test of `OrdP`. -/
theorem leafP_computable : Computable leafPB := by
  have h : Computable fun P => (lfP P).isSome := by comp
  exact h.of_eq fun P => (leafPB_plain P).symm
/-- **It is decidable by a computable test whether a list of rows is a wide block.** -/
theorem wide_computable : ComputablePred Wide.WideT :=
  pred_of (f:=fun U => (rdP U).isSome) (by comp) fun U => by rw [← rdF_plain]; exact Wide.wideT_rdF
/-- The exponent of a wide block, read from its rows, is a computable function. -/
theorem exponent_computable : Computable Wide.rdF := by
  have h : Computable fun U => rdP U := by comp
  exact h.of_eq fun U => (rdF_plain U).symm
theorem leafC_computable : ComputablePred LeafC := pred_of (f:=fun U => leafCB U) (by comp) fun _ => leafCB_iff
theorem blkC_computable : ComputablePred BlkC := by
  have h : Computable fun U : Pat => blkCB (fun U => leafCB U) (U.length+1) U := by comp
  exact pred_of h fun U => blkQ_iff
/-- **The blocks of `OrdA`** are decided on every list of rows. -/
theorem blkA_computable : ComputablePred Wide.BlkA := by
  have h : Computable fun U : Pat => blkCB (fun U => leafCB U || (rdP U).isSome) (U.length+1) U := by comp
  refine pred_of h fun U => ?_
  rw [← Wide.blkA_iff,Wide.blkAQ,show Wide.leafAB = fun U => leafCB U || (rdP U).isSome from funext leafAB_plain]

/-! ## 2. The classes -/

/-- **One partial recursive test for `OrdA`**: it halts on every valid tape with a rank, and its answer is right on every tape. -/
theorem ordA_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ Wide.OrdA P :=
  class_test leafA_computable fun _ => Wide.clsA_iff
/-- The search `askB Wide.leafA` is such a test. It says yes at `Wide.newA`, a valid tape with 24 rows and the rank `Calc.zr εF 1` that is in neither of `OrdC`, `OrdW`; it says no at `Count.loose`, a valid tape with 5 rows. -/
theorem ordA_answers : Partrec (run (askB Wide.leafA)) ∧ (∀ P, ∀ b ∈ run (askB Wide.leafA) P, b = true ↔ Wide.OrdA P) ∧
    true ∈ run (askB Wide.leafA) Wide.newA ∧ false ∈ run (askB Wide.leafA) Count.loose := by
  have right : ∀ P, ∀ b ∈ run (askB Wide.leafA) P, b = true ↔ Wide.OrdA P := fun P b m => let ⟨_,h⟩ := Nat.rfindOpt_spec m; search_right h
  refine ⟨run_partrec (ask_computable leafA_computable),right,?_,?_⟩
  · obtain ⟨b,m,_⟩ := run_spec (askB_halts (lf:=Wide.leafA) (Wide.clsA_iff.mpr Wide.newA_in).valid ⟨_,Wide.newA_rank⟩)
    rwa [(right _ b m).mpr Wide.newA_in] at m
  · obtain ⟨b,m,_⟩ := run_spec (p:=askB Wide.leafA) (a:=Count.loose) ⟨12,by decide +kernel⟩
    cases b with
    | false => exact m
    | true => exact absurd ((right _ _ m).mp rfl) Count.loose_spec.1.2.1
/-- **One partial recursive test for `OrdW`**. -/
theorem ordW_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ Wide.OrdW P :=
  class_test leafW_computable fun _ => Wide.clsW_iff
/-- One partial recursive test for `OrdP`. -/
theorem ordP_test : ∃ f : Pat →. Bool, Partrec f ∧ (∀ P, Valid P → Ranked P → (f P).Dom) ∧ ∀ P, ∀ b ∈ f P, b = true ↔ OrdP P :=
  class_test leafP_computable fun _ => clsP_iff

/-! ## 3. The comparisons -/

/-- `cmpC` over any computable table, with the budget as an argument. -/
theorem cmpC_computable {A : ℕ → Pat} (h : Computable A) : Computable fun p : ℕ × Pat × Pat => cmpC A p.1 p.2.1 p.2.2 := by
  have k : RC (fun _ : Unit => ()) (fun _ : ℕ × Pat × Pat => True) (fun _ _ => True) fun p => cmpG' (fun n => A n) p.1 p.2.1 p.2.2 :=
    r_Comp_cmpG' (.of_computable (h.comp .snd)) (.of_computable .fst) (.of_computable (Computable.fst.comp .snd)) (.of_computable (Computable.snd.comp .snd))
  exact (RC.plain k).of_eq fun p => (cmpC_plain A _ _ _).symm
theorem cmpJ_computable {A : ℕ → Pat} (h : Computable A) : Computable fun p : ℕ × Pat × Pat => Wide.cmpJ A p.1 p.2.1 p.2.2 := by
  have a : Computable fun p : ℕ × Pat × Pat => (valG lfW p.1 p.2.1).bind fun s => (valG lfW p.1 p.2.2).map fun t => Wide.cmpT s t := by comp
  have b := RC.plain (RC.optOr (b:=fun (p : ℕ × Pat × Pat) (_ : Unit) => cmpC A p.1 p.2.1 p.2.2) (.of_computable a) (.of_computable (cmpC_computable h)))
  exact b.of_eq fun p => by rw [cmpJ_plain,cmpC_plain]

theorem hasN_rank (h : HasN tabS P) : ∃ x, HasRankRaw P x := by
  obtain ⟨m,h⟩ := h
  obtain ⟨i,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,x,r,_⟩ := nameCl_sound tabS_ok h
  exact ⟨x,r⟩
theorem hasT_iff_ordP : HasT P ↔ OrdP P := ⟨fun ⟨m,h⟩ => let ⟨_,h⟩ := Option.isSome_iff_exists.mp h; Plain.valP_in m h,OrdP.hasT⟩
/-- Where the comparison answers: both tapes are in `OrdW`, or both have names, or one is in `OrdP`, the other has a name, and a tape with both has its rank between them. -/
def Comparable (P Q : Pat) : Prop := (Wide.OrdW P ∧ Wide.OrdW Q) ∨ (HasN tabS P ∧ HasN tabS Q) ∨ MidT tabS P Q ∨ MidT tabS Q P
theorem cmpJ_where : (∃ k, (Wide.cmpJ tabS k P Q).isSome = true) ↔ Comparable P Q := by
  rw [Wide.cmpJ_iff,cmpC_iff tabS_ok,Comparable]
  have h : HasT P ∧ HasT Q → Wide.OrdW P ∧ Wide.OrdW Q := fun h => ⟨Wide.ordP_ordW (hasT_iff_ordP.mp h.1),Wide.ordP_ordW (hasT_iff_ordP.mp h.2)⟩
  tauto
theorem Comparable.ranks (h : Comparable P Q) : ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y := by
  have w : ∀ {P}, Wide.OrdW P → ∃ x, HasRankRaw P x := fun p => ⟨_,(Wide.termW_spec p).rank⟩
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨_,_,_,_,_,x,y,_,p,q,_⟩|⟨_,_,_,_,_,x,y,_,q,p,_⟩
  · obtain ⟨x,p⟩ := w p; obtain ⟨y,q⟩ := w q; exact ⟨x,y,p,q⟩
  · obtain ⟨x,p⟩ := hasN_rank p; obtain ⟨y,q⟩ := hasN_rank q; exact ⟨x,y,p,q⟩
  · exact ⟨x,y,p,q⟩
  · exact ⟨y,x,p,q⟩
/-- **One partial recursive comparison of ranks.** It answers exactly on the pairs with `Comparable`; every answer is right, and says that both tapes have ranks. -/
theorem compare_ranks : ∃ f : Pat × Pat →. Ordering, Partrec f ∧ (∀ P Q, (f (P,Q)).Dom ↔ Comparable P Q) ∧
    ∀ P Q, ∀ o ∈ f (P,Q), ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ o.Compares x y := by
  have d : ∀ P Q, (run (fun k (p : Pat × Pat) => Wide.cmpJ tabS k p.1 p.2) (P,Q)).Dom ↔ Comparable P Q := fun P Q => by
    rw [← cmpJ_where]
    refine Nat.rfindOpt_dom.trans ⟨fun ⟨k,o,h⟩ => ⟨k,Option.isSome_iff_exists.mpr ⟨o,h⟩⟩,fun ⟨k,h⟩ => ?_⟩
    obtain ⟨o,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨k,o,h⟩
  refine ⟨run fun k p => Wide.cmpJ tabS k p.1 p.2,run_partrec (cmpJ_computable tab_computable),d,fun P Q o m => ?_⟩
  obtain ⟨x,y,p,q⟩ := ((d P Q).mp (Part.dom_iff_mem.mpr ⟨o,m⟩)).ranks
  obtain ⟨k,h⟩ := Nat.rfindOpt_spec m
  exact ⟨x,y,p,q,Wide.cmpJ_spec tabS_ok h p q⟩
/-- **Known pairs**: two tapes of `OrdW`; two tapes of `NamedC tabS`, so two tapes of `OrdK`; a tape of `OrdP` and one of `NamedC tabS`, if a rank of `OrdZ` lies between theirs. -/
theorem compare_pairs (h : (Wide.OrdW P ∧ Wide.OrdW Q) ∨ (NamedC tabS P ∧ NamedC tabS Q) ∨ (OrdK P ∧ OrdK Q) ∨
    (OrdP P ∧ NamedC tabS Q ∧ ∃ R x y z, OrdZ R ∧ HasRankRaw P x ∧ HasRankRaw Q y ∧ HasRankRaw R z ∧ ((x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)))) : Comparable P Q := by
  rcases h with h|h|h|h
  · exact .inl h
  · exact .inr (.inl ⟨h.1.hasN tabS_ok,h.2.hasN tabS_ok⟩)
  · exact .inr (.inl ⟨h.1.named.hasN tabS_ok,h.2.named.hasN tabS_ok⟩)
  · rw [← cmpJ_where,Wide.cmpJ_iff]
    exact .inr (cmpC_halts tabS_ok (.inr (.inr h)))
/-- Every two ordinals below the height are the ranks of a pair in the domain, already with tapes of `OrdK`. -/
theorem compare_full (hx : x < PointerCover.Stack.height fun a : O => ε_ a) (hy : y < PointerCover.Stack.height fun a : O => ε_ a) : ∃ P Q, HasRankRaw P x ∧ HasRankRaw Q y ∧ Comparable P Q := by
  obtain ⟨P,p,r⟩ := ordK_ranks.mpr hx
  obtain ⟨Q,q,s⟩ := ordK_ranks.mpr hy
  exact ⟨P,Q,r,s,compare_pairs (.inr (.inr (.inl ⟨p,q⟩)))⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
