import LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
import LogicUnity.CrossRepo.RoadCrossRootNamesMoreMain
import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.RoadWeakBaseKtcSen
import LogicUnity.CrossRepo.RoadCrossRootWqoXout
import LogicUnity.CrossRepo.PointerCoverExactCompare
/-!
# Weak base: the covering of tapes on the larger class `OrdA`, against the one for recognized tapes

`covA` (`GeminiCrossRootRowOrderMonotone`) compares trees with 7 symbols and at most 2 places, by plain embedding, with labels at the leaves:
terms of ranks, gap terms, and the tapes of the chain cones. All statements are about ℕ and ordinals; no sentence of second-order arithmetic is written here.

* `tree_cone`, **`covA_cone`**: a tape of a chain cone is one leaf, and between two of them `covA` is the linear order of the calls.
* **`long_chain`**: a chain in `covA` whose type is the height; `svo_lt`: the height is above ϑ(Ω^ω).
* **`bad_iff`**: on the chain cones, no covered pair i < j means that the sequence descends in the order of the calls.
* **`no_descent`**: every relation on tapes that is monotone for the rank and has a covered pair in every sequence excludes sequences with descending ranks.
* **`no_exact_map`**: no map to the terms over the finite signature of `KTm` carries `covA` exactly.
* `parse_rec`, `parse_cone`, **`fuel_matters`**: `covA` (tree for the least fuel) and `covAF k` differ on a pair of tapes for all k from 2 on.
* **`not_finer`**: with fuel from 2 on, the relation on recognized tapes is not finer than the covering of their sources.
-/
namespace LogicUnity.CrossRepo.RoadWeakBaseOrdACov
open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
open GeminiCrossRootRowOrderMonotone
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.WeakBase.Uni (KTm)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {P Q : Pat} {x y : O}

/-- **The tree of a tape of a chain cone is one leaf, the tape itself.** (With the least fuel the search for `OrdW` has not begun.) -/
theorem tree_cone (c : InCh P) (p : OrdA P) : treeA P p = .leaf (.cone P) := by
  obtain ⟨n,r⟩ := id c
  have v : Valid P := (show OrdK P from .path r).valid
  have a : parseA 1 P = some (.leaf (.cone P)) := by
    have e : parseALeaf 0 P = some (.leaf (.cone P)) := by
      unfold parseALeaf
      rw [show valWF 0 P = none from rfl,if_pos (pathK.mpr c)]; rfl
    unfold parseA
    rw [if_pos (valid_iff_syntax.mp v),e]; rfl
  have m : ∀ {k t}, k ≤ 1 → parseA k P = some t → t = .leaf (.cone P) := fun {k t} l h => by
    interval_cases k
    · cases h
    · rw [a] at h; exact (Option.some.inj h).symm
  exact m (Nat.find_min' _ (by rw [a]; rfl)) (Option.some_get _).symm

/-- **On the chain cones the relation is the linear order of the calls.** -/
theorem covA_cone (cP : InCh P) (cQ : InCh Q) (p : OrdA P) (q : OrdA Q) : covA P Q p q = true ↔ ¬ Dl Q P := by
  unfold covA
  rw [tree_cone cP,tree_cone cQ]
  exact decide_eq_true_iff

/-- **A chain whose type is the height.** For each x below the height there is a tape of the chain cones with rank x; on these tapes the relation is ≤. -/
theorem long_chain : ∃ (T : Set.Iio (height εF) → Pat) (a : ∀ x, OrdA (T x)),
    (∀ x, InCh (T x) ∧ HasRankRaw (T x) x.1) ∧ ∀ x y, covA (T x) (T y) (a x) (a y) = true ↔ x ≤ y := by
  have ex (x : Set.Iio (height εF)) : ∃ Q, InCh Q ∧ HasRankRaw Q x.1 := by
    obtain ⟨i,n⟩ := CtoA.ex_name x.2
    obtain ⟨Q,_,c,_,r⟩ := More.tapeOf_spec n
    exact ⟨Q,c,r⟩
  choose T c r using ex
  refine ⟨T,fun x => .path (c x).choose_spec,fun x => ⟨c x,r x⟩,fun x y => ?_⟩
  rw [covA_cone (c x) (c y)]
  constructor
  · intro h
    by_contra! k
    exact h (rank_dl (c x) (c y) (r x) (r y) k)
  · intro h k
    obtain rfl : x = y := le_antisymm h (dl_rank (c x) (c y) (r x) (r y) k)
    exact k.asymm (c x) (c x) k

/-- The type of the chain is above the small Veblen ordinal ϑ(Ω^ω). -/
theorem svo_lt : Wilken2021.theta Wilken2021.stdΩ 2 0 (Wilken2021.stdΩ 1 ^ (ω:O)) < height εF :=
  HeightThetaSvo.theta_std_two_zero_opow_omega_le_coreBound.trans_lt CtoA.core_low

/-- **On the chain cones a sequence without a covered pair is the same as a sequence that descends in the order of the calls.** -/
theorem bad_iff (f : ℕ → Pat) (c : ∀ i, InCh (f i)) (a : ∀ i, OrdA (f i)) :
    (¬ ∃ i j, i < j ∧ covA (f i) (f j) (a i) (a j) = true) ↔ ∀ i j, i < j → Dl (f j) (f i) := by
  simp only [covA_cone (c _) (c _)]
  push Not
  rfl

/-- **Any covering monotone for the rank excludes descending ranks**, whatever trees it uses. -/
theorem no_descent {C : Pat → Prop} {R : Pat → Pat → Prop} (m : ∀ P Q x y, C P → C Q → R P Q → HasRankRaw P x → HasRankRaw Q y → x ≤ y)
    (w : ∀ f : ℕ → Pat, (∀ i, C (f i)) → ∃ i j, i < j ∧ R (f i) (f j)) :
    ¬ ∃ (f : ℕ → Pat) (r : ℕ → O), (∀ i, C (f i) ∧ HasRankRaw (f i) (r i)) ∧ ∀ i j, i < j → r j < r i := by
  rintro ⟨f,r,h,d⟩
  obtain ⟨i,j,l,c⟩ := w f fun i => (h i).1
  exact (m _ _ _ _ (h i).1 (h j).1 c (h i).2 (h j).2).not_gt (d i j l)

/-! ## Against finite trees with finitely many symbols -/
theorem low_finite (t : KTm) : {s | KTm.Le s t}.Finite := by
  induction t with
  | c => exact (Set.finite_singleton KTm.c).subset fun s h => by cases h; rfl
  | g x a =>
    refine (a.union (a.image KTm.g)).subset fun s h => ?_
    cases h with
    | g h => exact .inr ⟨_,h,rfl⟩
    | g1 h => exact .inl h
  | h x y a b =>
    refine ((a.union b).union (a.image2 KTm.h b)).subset fun s h => ?_
    cases h with
    | h h k => exact .inr ⟨_,h,_,k,rfl⟩
    | h1 h => exact .inl (.inl h)
    | h2 h => exact .inl (.inr h)
  | k x y a b =>
    refine ((a.union b).union (a.image2 KTm.k b)).subset fun s h => ?_
    cases h with
    | k h k => exact .inr ⟨_,h,_,k,rfl⟩
    | k1 h => exact .inl (.inl h)
    | k2 h => exact .inl (.inr h)
  | f x y z a b c =>
    refine (((a.union b).union c).union (a.image2 (fun x (p : KTm × KTm) => KTm.f x p.1 p.2) (b.prod c))).subset fun s h => ?_
    cases h with
    | f h k l => exact .inr ⟨_,h,(_,_),⟨k,l⟩,rfl⟩
    | f1 h => exact .inl (.inl (.inl h))
    | f2 h => exact .inl (.inl (.inr h))
    | f3 h => exact .inl (.inr h)

/-- **No map to the terms of `nt_std` carries the relation exactly**: below a term there are only finitely many. -/
theorem no_exact_map : ¬ ∃ F : Pat → KTm, ∀ P Q (p : OrdA P) (q : OrdA Q), covA P Q p q = true ↔ KTm.Le (F P) (F Q) := by
  rintro ⟨F,h⟩
  obtain ⟨T,a,-,c⟩ := long_chain
  have wz : (ω:O) < height εF := CtoA.om_low
  let x (n : ℕ) : Set.Iio (height εF) := ⟨n,(natCast_lt_omega0 n).trans wz⟩
  refine Set.infinite_range_of_injective (f:=fun n => F (T (x n))) (fun m n e => ?_) ((low_finite (F (T ⟨ω,wz⟩))).subset ?_)
  · have r (t : KTm) : KTm.Le t t := by
      induction t with
      | c => exact .c
      | g _ a => exact .g a
      | h _ _ a b => exact .h a b
      | k _ _ a b => exact .k a b
      | f _ _ _ a b c => exact .f a b c
    have e : F (T (x m)) = F (T (x n)) := e
    have u := (c (x m) (x n)).mp ((h _ _ _ _).mpr (e ▸ r _))
    have v := (c (x n) (x m)).mp ((h _ _ _ _).mpr (e ▸ r _))
    have : ((m:ℕ):O) = n := congrArg Subtype.val (le_antisymm u v)
    exact_mod_cast this
  · rintro _ ⟨n,rfl⟩
    exact (h _ _ _ _).mp ((c _ _).mpr (natCast_lt_omega0 n).le)


/-! ## Recognized tapes, and the budget -/
/-- From fuel 2 on the tree of a recognized tape is one leaf, the term of its rank. -/
theorem parse_rec (r : recognized epsStep P = true) (p : OrdW P) (k : ℕ) : parseA (k+2) P = some (.leaf (.wide (back (termW P p)))) := by
  obtain ⟨U,rfl,ht⟩ := mixed_tree r
  have w : WideT U := blkM_wide (.tree ht)
  obtain ⟨t,e⟩ := Option.isSome_iff_exists.mp (leafW_iff.mpr (.inr ⟨U,rfl,w⟩))
  have v := (leafW_sound e).valid
  have e1 : valWF (k+1) (stem++U) = some t := by
    rw [valWF,if_pos (valid_iff_syntax.mp v),leafWF_eq,e]; rfl
  have e2 : t = termW _ p := (leafW_sound e).unique (termW_spec p)
  have e3 : parseALeaf (k+1) (stem++U) = some (.leaf (.wide (back (termW _ p)))) := by
    unfold parseALeaf
    rw [e1,e2]; rfl
  rw [parseA,if_pos (valid_iff_syntax.mp v),e3]; rfl

/-- A tape of a chain cone outside `OrdW` is one leaf for every fuel. -/
theorem parse_cone (c : InCh P) (n : ¬ OrdW P) (k : ℕ) : parseA (k+1) P = some (.leaf (.cone P)) := by
  obtain ⟨m,r⟩ := id c
  have v : Valid P := (show OrdK P from .path r).valid
  have e : valWF k P = none := by
    cases e : valWF k P with
    | none => rfl
    | some t => rw [valWF_eq] at e; exact absurd (valW_in k e) n
  have a : parseALeaf k P = some (.leaf (.cone P)) := by
    unfold parseALeaf
    rw [e,if_pos (pathK.mpr c)]; rfl
  rw [parseA,if_pos (valid_iff_syntax.mp v),a]; rfl

/-- Recognized tapes are in `OrdW`. -/
theorem rec_in (r : recognized epsStep P = true) : OrdW P := by
  obtain ⟨U,rfl,ht⟩ := mixed_tree r
  exact ordP_ordW (.block (.tree ht))

def sd : Pat := Mixed.seed.tape epsStep
theorem sd_rec : recognized epsStep sd = true := by decide +kernel
theorem sd_cone : InCh sd := pathK.mp (by decide +kernel)
/-- The recognized tape of rank C with 8 rows. -/
theorem sd_rank : HasRankRaw sd coreBound := by
  exact (Mixed.literal epsilon_jump .seed trivial).2
/-- **The relation depends on the budget**: `covA` takes the tree for the least fuel, `covAF` the one for the given fuel. For these two tapes `covA` holds and `covAF k` answers no for all k from 2 on. -/
theorem fuel_matters : ∃ P Q, ∃ (p : OrdA P) (q : OrdA Q), covA P Q p q = true ∧ ∀ k, covAF (k+2) P Q = some false := by
  have c : InCh (selfT 0) := ⟨0,self_reach 0⟩
  refine ⟨sd,selfT 0,.mixed sd_rec,.path (self_reach 0),(covA_cone sd_cone c _ _).mpr fun d => ?_,fun k => ?_⟩
  · exact (dl_rank sd_cone c sd_rank self_rank d).not_gt core_lt_zr
  · unfold covAF
    rw [parse_rec sd_rec (rec_in sd_rec),parse_cone c selfT_outW.2]
    rfl
def eq1 : Pat := Mixed.g2raise.tape epsStep
def eq2 : Pat := Mixed.g2eq.tape epsStep
theorem eq_rec : recognized epsStep eq1 = true ∧ recognized epsStep eq2 = true := by decide +kernel
theorem eq_src : Mixed.Parse.covers (epsStep 5) (epsStep 5) eq2 eq1 = false := by decide +kernel
/-- **On recognized tapes the relation is not finer than the covering of sources**: two recognized tapes with 46 and 30 rows and the same rank; from fuel 2 on
`covAF` answers yes (it compares terms of ranks), and the tree of the source of the first does not embed in that of the second. -/
theorem not_finer : ∃ P Q, recognized epsStep P = true ∧ recognized epsStep Q = true ∧ (∃ x, HasRankRaw P x ∧ HasRankRaw Q x) ∧
    Mixed.Parse.covers (epsStep 5) (epsStep 5) P Q = false ∧ ∀ k, covAF (k+2) P Q = some true := by
  have r1 := (Mixed.literal epsilon_jump Mixed.g2raise ((Mixed.ok_iff _).mp (by decide))).2
  have r2 := (Mixed.literal epsilon_jump Mixed.g2eq ((Mixed.ok_iff _).mp (by decide))).2
  rw [← (Mixed.example_g2_ranks epsilon_jump).1] at r2
  refine ⟨eq2,eq1,eq_rec.2,eq_rec.1,⟨_,r2,r1⟩,eq_src,fun k => ?_⟩
  unfold covAF
  rw [parse_rec eq_rec.2 (rec_in eq_rec.2),parse_rec eq_rec.1 (rec_in eq_rec.1),termW_same (rec_in eq_rec.2) (rec_in eq_rec.1) r2 r1]
  exact congrArg some (ATree.le_refl (t:=.leaf (.wide _)) trivial)
end LogicUnity.CrossRepo.RoadWeakBaseOrdACov
#print axioms LogicUnity.CrossRepo.RoadWeakBaseOrdACov.covA_cone
#print axioms LogicUnity.CrossRepo.RoadWeakBaseOrdACov.long_chain
#print axioms LogicUnity.CrossRepo.RoadWeakBaseOrdACov.svo_lt
#print axioms LogicUnity.CrossRepo.RoadWeakBaseOrdACov.bad_iff
#print axioms LogicUnity.CrossRepo.RoadWeakBaseOrdACov.no_descent
#print axioms LogicUnity.CrossRepo.RoadWeakBaseOrdACov.no_exact_map
#print axioms LogicUnity.CrossRepo.RoadWeakBaseOrdACov.fuel_matters
#print axioms LogicUnity.CrossRepo.RoadWeakBaseOrdACov.not_finer
