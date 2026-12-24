import LogicUnity.CrossRepo.RoadMixedSetBeg
/-! Second reader's controls for `RoadMixedSet*`. -/
namespace LogicUnity.CrossRepo.MainBench.AudSet
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RealizeTapeRecognition LogicUnity.CrossRepo.MainBench.Dse RawBLPWellFormed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open BOPath.Above.Product (epsStep)

/-- The sentence of the page: a Mixed tape over ε is valid, so the tape beside it is valid too, without a hypothesis. -/
theorem outside_eps {U : Pat} (h : InLanguage epsStep U) : Valid U ∧ ∃ V : Pat, V.length = U.length ∧ Valid V ∧ (∀ S, ¬ InLanguage S V) ∧ ∀ xs, Admitted U xs → Admitted V xs := by
  have v := mixed_valid h
  obtain ⟨V, a, b, c, d⟩ := outside h
  exact ⟨v, V, a, c v, b, d⟩
/-- "The first has the larger rank", for every rank that the tapes have. -/
theorem fit_all {x y : Ordinal.{0}} (hx : HasRankRaw (M [0, 1, 1]) x) (hy : HasRankRaw (M [0, 1, 2]) y) : x < y := by
  obtain ⟨-, -, -, -, x', y', a, b, c⟩ := fit_rank
  rwa [hasRankRaw_unique hx a, hasRankRaw_unique hy b]
/-- The last rows of the page, and that the two tapes agree before them. -/
theorem tables : (M [0, 1, 2]).drop 46 = [([0, 1, 2, 46, 47, 48], 3)] ∧ (M [0, 1, 1]).drop 46 = [([0, 1, 2, 25, 47, 48], 3)] ∧ (M [0, 1, 2]).take 46 = (M [0, 1, 1]).take 46 ∧
    (M [0, 1, 2]).take 5 = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1)] := by decide +kernel
/-- What `no_local` does not exclude: a list is one of its own beginnings, and a condition on that one alone describes the Mixed sets. -/
theorem last_one (xs : List ℕ) : MixedSet xs ↔ MixedSet (xs.take xs.length) := by rw [List.take_length]
/-- A list with two tapes of different rank, if F is total. -/
theorem two (H : AppDyadicCritical.Leveled) : ∃ xs, Admitted (M [0, 1, 2]) xs ∧ Admitted (M [0, 1, 1]) xs := by
  obtain ⟨xs, h⟩ := fit_chart H; exact ⟨xs, h, fit_sub h⟩
/-- What `no_local` says about a class S of lists: a common property Q of all beginnings (with at least four points) describes S exactly if S is closed under these beginnings. So `no_local` is `beginning` in other words. -/
theorem local_iff (S : List ℕ → Prop) :
    (∃ Q : List ℕ → Prop, ∀ xs, S xs ↔ 4 ≤ xs.length ∧ ∀ m, 4 ≤ m → m ≤ xs.length → Q (xs.take m)) ↔ ∀ xs, S xs → 4 ≤ xs.length ∧ ∀ m, 4 ≤ m → S (xs.take m) := by
  constructor
  · rintro ⟨Q, h⟩ xs s
    obtain ⟨l, q⟩ := (h xs).mp s
    refine ⟨l, fun m m4 => (h _).mpr ⟨by simp; omega, fun k a b => ?_⟩⟩
    have b' : k ≤ m ∧ k ≤ xs.length := by simpa using b
    rw [List.take_take, min_eq_left b'.1]; exact q k a b'.2
  · intro h
    exact ⟨S, fun xs => ⟨fun s => ⟨(h xs s).1, fun m a _ => (h xs s).2 m a⟩, fun s => by simpa using s.2 _ s.1 le_rfl⟩⟩
/-- `mixedSet_same` holds for every class C of tapes; nothing in it is special to Mixed. -/
theorem any_same (C : Pat → Prop) {xs ys : List ℕ} (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·)) (r : SameRows xs ys) :
    (∃ U, C U ∧ Admitted U xs) ↔ ∃ U, C U ∧ Admitted U ys :=
  ⟨fun ⟨U, l, h⟩ => ⟨U, l, admitted_same h sy r⟩, fun ⟨U, l, h⟩ => ⟨U, l, admitted_same h sx r.symm⟩⟩
#print axioms local_iff
#print axioms any_same
#print axioms last_one
#print axioms outside_eps
#print axioms fit_all
#print axioms tables
#print axioms two
#print axioms link
#print axioms no_local
#print axioms mixedSetB_iff
end LogicUnity.CrossRepo.MainBench.AudSet
