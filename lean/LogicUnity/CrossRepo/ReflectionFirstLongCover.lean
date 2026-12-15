import LogicUnity.CrossRepo.ReflectionFirstLongExact
import LogicUnity.CrossRepo.ReflectionExactTerminalCover

/-! A verified compiler from endpoint tests to the signed finite language
of an actual canonical chart through the first long roof. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCover

open Ordinal FirstLongWave FirstLongExact ExactTerminalCover
open TransfiniteWaveInduction (D H cutoff Formula)
abbrev O := Ordinal.{0}

def Gate (a c : O) : Prop :=
  (c<target ∧ ∃ j : O, c=D (j+1) ∧ a=H j) ∨ (c=target ∧ a=cutoff)

theorem by_endpoints {a c : O} (bound : c ≤ target)
    {xs : List O} (head : xs.head?=some a) (last : xs.getLast?=some c) (l : ℕ) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧ Gate a c := by
  rcases lt_or_eq_of_le bound with lt|rfl
  · rw [exact_strip c lt xs l last]
    simp [Formula,Gate,lt,ne_of_lt lt,head]
  · rw [exact_long_roof last]
    simp [Gate,head]

structure Chart (n : ℕ) where
  points : Fin n → O
  inc : StrictMono points
  bound : ∀ i, points i ≤ target

def middle {n : ℕ} (p : Pair n) : Bool :=
  (List.finRange n).any (fun i => decide (p.1 < i ∧ i < p.2))

theorem middle_iff {n : ℕ} (p : Pair n) :
    middle p=true ↔ ∃ i, p.1 < i ∧ i < p.2 := by
  simp [middle,List.any_eq_true,List.mem_finRange]

/-- The layout itself is computed from finite Boolean data. Pairs
without an available passive pin are immaterial to the induced
row language and are removed. -/
def compile {n : ℕ} (bits : Pair n → Bool) : Layout n where
  pairs := ((List.finRange n).flatMap fun a =>
    (List.finRange n).map fun c => (a,c)).filter (fun p => bits p && middle p)
  inside p hp := by
    have both := (List.mem_filter.mp hp).2
    apply (middle_iff p).mp
    cases h : middle p <;> simp_all

theorem mem_compile {n : ℕ} (bits : Pair n → Bool) (p : Pair n) :
    p ∈ (compile bits).pairs ↔ bits p=true ∧ ∃ i, p.1 < i ∧ i < p.2 := by
  rcases p with ⟨a,c⟩
  simp [compile,middle_iff,List.mem_finRange]

private theorem get_mid {n : ℕ} {xs : List (Fin n)} {a c : Fin n}
    (inc : xs.Pairwise (· < ·)) (len : 3≤xs.length)
    (head : xs.head?=some a) (last : xs.getLast?=some c) :
    ∃ i, a < i ∧ i < c := by
  have hh : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
  have hl : xs[xs.length-1]?=some c := by simpa only [←List.getLast?_eq_getElem?] using last
  have hx : xs[0]'(by omega)=a := (List.getElem?_eq_some_iff.mp hh).2
  have hy : xs[xs.length-1]'(by omega)=c := (List.getElem?_eq_some_iff.mp hl).2
  refine ⟨xs[1]'(by omega),?_,?_⟩
  · rw [←hx]
    exact List.pairwise_iff_getElem.mp inc 0 1 (by omega) (by omega) (by omega)
  · rw [←hy]
    exact List.pairwise_iff_getElem.mp inc 1 (xs.length-1) (by omega) (by omega) (by omega)

/-- The finite compiler preserves every literal row and nonrow,
not only the triples used to encode interval endpoints. -/
theorem compile_native {n : ℕ} (C : Chart n) (bits : Pair n → Bool)
    (checked : ∀ a c, bits (a,c)=true ↔ Gate (C.points a) (C.points c))
    (xs : List (Fin n)) (l : ℕ) :
    RowFact (compile bits) xs l ↔ Fact (xs.map C.points) l := by
  cases xs with
  | nil => simp [RowFact,Fact]
  | cons a as =>
    let xs : List (Fin n) := a::as
    have ha : xs.head?=some a := rfl
    obtain ⟨c,hc⟩ : ∃ c, xs.getLast?=some c :=
      Option.isSome_iff_exists.mp (by simp [xs])
    have last : (xs.map C.points).getLast?=some (C.points c) := by rw [List.getLast?_map,hc]; rfl
    have head : (xs.map C.points).head?=some (C.points a) := by rw [List.head?_map,ha]; rfl
    change RowFact (compile bits) xs l ↔ Fact (xs.map C.points) l
    rw [by_endpoints (C.bound c) head last]
    have inc : (xs.map C.points).Pairwise (· < ·) ↔ xs.Pairwise (· < ·) :=
      List.pairwise_map.trans ⟨fun h => h.imp C.inc.lt_iff_lt.mp,fun h => h.imp (fun ht => C.inc ht)⟩
    simp only [RowFact,inc,List.length_map,ha,hc,Option.some.injEq]
    apply and_congr_right
    intro pairwise
    apply and_congr_right
    intro len
    apply and_congr_right
    intro step
    have mid := get_mid pairwise (by omega) ha hc
    simp only [mem_compile,checked]
    constructor
    · rintro ⟨a',c',rfl,rfl,h,_⟩; exact h
    · exact fun h => ⟨a,c,rfl,rfl,h,mid⟩

/-- For two certified charts, the existing executable covering
algorithm decides induced covers in the full native diagram. -/
theorem cover_native {n m : ℕ} (A : Chart n) (B : Chart m)
    (p : Pair n → Bool) (q : Pair m → Bool)
    (checkA : ∀ a c, p (a,c)=true ↔ Gate (A.points a) (A.points c))
    (checkB : ∀ a c, q (a,c)=true ↔ Gate (B.points a) (B.points c)) :
    coverExact (compile p) (compile q)=true ↔
      ∃ f : Fin n → Fin m, StrictMono f ∧
        ∀ (xs : List (Fin n)) (l : ℕ), Fact (xs.map A.points) l ↔ Fact ((xs.map f).map B.points) l := by
  rw [coverExact_all_rows]
  constructor
  · rintro ⟨f,mono,cmp⟩
    exact ⟨f,mono,fun xs l => (compile_native A p checkA _ _).symm.trans
      ((cmp xs l).trans (compile_native B q checkB _ _))⟩
  · rintro ⟨f,mono,cmp⟩
    exact ⟨f,mono,fun xs l => (compile_native A p checkA _ _).trans
      ((cmp xs l).trans (compile_native B q checkB _ _).symm)⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCover

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCover.compile_native
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstLongCover.cover_native
