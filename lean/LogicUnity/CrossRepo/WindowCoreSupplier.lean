import LogicUnity.CrossRepo.WindowSuppliedSearch
import LogicUnity.CrossRepo.WindowPartner

/-! An exhaustive enumeration of an effective presentation of the
additive order-one core suffices. It need not compute any signed
minimal sample. Every target search eventually succeeds. -/
namespace LogicUnity.CrossRepo.Window.Enumerated

open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
private abbrev O := Ordinal.{0}
variable {α : Type*} [LinearOrder α]

namespace Atlas
variable (A : Atlas α)
variable {val : α ↪o O} {R : Rows}

/-- Coverage asks only for a code to become available at some width. -/
def CoversCore (A : Atlas α) (val : α ↪o O) : Prop :=
  ∀ b < epsilonIntersectionMin, ∃ n, b ∈ Set.range (val ∘ A.read n)

theorem pool_eventually (hR : presents (· ≤ 1) true R)
    (full : A.CoversCore val) (w : ℕ) :
    ∃ n, ∀ m ≥ n, (pool R w : Set O) ⊆ Set.range (val ∘ A.read m) := by
  have ev (a : O) (h : a ∈ pool R w) : ∃ n, a ∈ Set.range (val ∘ A.read n) :=
    full a ((pool_cover hR _).mp ⟨w,h⟩)
  have supply (s : Finset O)
      (sup : ∀ a ∈ s, ∃ n, a ∈ Set.range (val ∘ A.read n)) :
      ∃ n, (s : Set O) ⊆ Set.range (val ∘ A.read n) := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨n,hn⟩ := sup a (Finset.mem_insert_self _ _)
      obtain ⟨m,hm⟩ := ih (fun b hb => sup b (Finset.mem_insert_of_mem hb))
      refine ⟨max n m,?_⟩
      rw [Finset.coe_insert,Set.insert_subset_iff]
      exact ⟨A.read_range_mono val (le_max_left _ _) hn,
        hm.trans (A.read_range_mono val (le_max_right _ _))⟩
  obtain ⟨n,hn⟩ := supply (pool R w) ev
  exact ⟨n,fun m h => hn.trans (A.read_range_mono val h)⟩

/-- For any long or Howard target, all sufficiently large supplied
windows find the exact cut. The bound is existential, not a
computation of the first successful width. -/
theorem eventual_query_rank {B : Atoms α}
    (bits : Faithful B val R) (hR : presents (· ≤ 1) true R)
    (full : A.CoversCore val) (q : Query) :
    ∃ n, ∀ m ≥ n, ∃ i : Fin (A.size m),
      A.run B q m = some (.cut m i) ∧ val (A.read m i) = q.target ∧
        A.machine.Rank (.cut m i) q.target := by
  obtain ⟨n,hn⟩ := A.pool_eventually hR full q.width
  refine ⟨n,fun m hm => ?_⟩
  have sub := hn m hm
  have lt : q.target < epsilonIntersectionMin :=
    (pool_cover hR _).mp ⟨q.width,(runAt_eq hR q (Nat.le_refl _)).2⟩
  cases q with
  | long k =>
    obtain ⟨l,le,d,f,h,_,hy,hc,hk⟩ := longMinimum_signedSample hR k
    have inc : Set.range f ⊆ (pool R ((Query.long k).width) : Set O) := by
      rw [← range_read]
      exact include_sample h le
    exact A.long_rank bits hR m k
      (fun r _ hr => sub (inc (hk r hr))) (sub (inc hy)) (sub (inc hc))
      (fun b hb => full b (hb.trans lt))
  | howard =>
    have inc : Set.range (howardFour : Fin 4 → O) ⊆ (pool R Query.howard.width : Set O) := by
      rw [← range_read]
      exact include_sample (howard_four_minimal hR le_rfl) le_rfl
    exact A.howard_rank bits hR m (sub (inc ⟨1,rfl⟩)) (sub (inc ⟨2,rfl⟩))
      (sub (inc ⟨3,rfl⟩)) (fun b hb => full b (hb.trans lt))

/-- The full presentation ranks every supplied code exactly when all
supplied codes lie in the covered initial segment. -/
theorem rank_inside_core (full : A.CoversCore val)
    (n : ℕ) (i : Fin (A.size n))
    (inside : val (A.read n i) < epsilonIntersectionMin) :
    A.machine.Rank (.cut n i) (val (A.read n i)) := by
  apply A.rank_of_cover
  intro b hb
  obtain ⟨w,j,e⟩ := full b (hb.trans inside)
  exact ⟨w,j,e⟩

/-- A known target code prevents a search from stopping at an early,
larger witness. The check is executable equality on ordered codes. -/
def runConfirmed (B : Atoms α) (q : Query) (a : α) (n : ℕ) : Option State :=
  (search q (A.table B n)).bind fun i =>
    if A.read n i = a then some (.cut n i) else none

theorem confirmed_rank {B : Atoms α} {a : α} {q : Query} {n : ℕ} {s : State}
    (full : A.CoversCore val) (ha : val a < epsilonIntersectionMin)
    (hit : A.runConfirmed B q a n = some s) :
    A.machine.Rank s (val a) := by
  unfold runConfirmed at hit
  obtain ⟨i,_,eq⟩ := Option.bind_eq_some_iff.1 hit
  split at eq
  next h =>
    obtain rfl := Option.some.inj eq
    rw [← h]
    exact A.rank_inside_core full n i (h.symm ▸ ha)
  next => contradiction

theorem eventual_confirmation {B : Atoms α}
    (bits : Faithful B val R) (hR : presents (· ≤ 1) true R)
    (full : A.CoversCore val) (q : Query) (a : α) (ha : val a = q.target) :
    ∃ n, ∀ m ≥ n, ∃ s, A.runConfirmed B q a m = some s := by
  obtain ⟨n,hn⟩ := A.eventual_query_rank bits hR full q
  refine ⟨n,fun m hm => ?_⟩
  obtain ⟨i,hit,eq,_⟩ := hn m hm
  unfold run at hit
  obtain ⟨j,e,h⟩ := Option.map_eq_some_iff.1 hit
  have hs : j = i := by
    have inj := congrArg (fun s => match s with | .cut _ i => i | _ => 0) h
    exact Fin.ext (show (j : ℕ) = i from inj)
  subst j
  have k : A.read m i = a := val.injective (eq.trans ha.symm)
  exact ⟨.cut m i,by simp [runConfirmed,e,k]⟩

theorem enumeration_coversCore (seed : Finset α) (next : ℕ → α)
    (onto : ∀ b < epsilonIntersectionMin, ∃ a, val a = b)
    (enumerates : Function.Surjective next) :
    (ofEnumeration seed next).CoversCore val := by
  intro b hb
  obtain ⟨a,eq⟩ := onto b hb
  obtain ⟨n,hn⟩ := (mem_ever seed next a).2 (Or.inr (enumerates a))
  exact ⟨n,(ofEnumeration seed next).slot n hn,by simpa using eq⟩

end Atlas
end LogicUnity.CrossRepo.Window.Enumerated
