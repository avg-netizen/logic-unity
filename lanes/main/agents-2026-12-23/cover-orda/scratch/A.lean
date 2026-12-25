import LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
import LogicUnity.CrossRepo.RoadCrossRootWqoXout
import LogicUnity.CrossRepo.RoadCrossRootNamesMoreMain
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal
import LogicUnity.CrossRepo.HeightThetaSvo
import LogicUnity.CrossRepo.RoadWeakBaseKtcSen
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

end LogicUnity.CrossRepo.RoadWeakBaseOrdACov
