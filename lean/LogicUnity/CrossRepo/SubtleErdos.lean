import LogicUnity.CrossRepo.SubtleOmegaQi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Pairing

/-! The exact hypothesis behind `HomogOmega`: the partition property `Ω → (ω)^{<ω}_2`.

`ErdosOmega Ω`: every 2-colouring of the finite lists over the well-order `Ω` has a strictly
increasing ω-sequence on which the colour of an increasing list depends only on its length.
For `Ω` the ordinals below κ this is `κ → (ω)^{<ω}_2`, i.e. κ is at least the first ω-Erdős
cardinal.

`homogOmega_iff_erdosOmega`: `HomogOmega Ω ↔ ErdosOmega Ω`.  So the regressive, set-valued,
all-arity chart property of A-R1329 costs nothing beyond the plain partition property.

Proof of the main direction (Silver's minimal-first-element argument).  Fix an assignment `A`
and choose, for a list `s` of length `2n`, a parameter list below the head of `s` on which `A`
differs at the two halves of `s`.  Close the countably many colours this defines under
substitution of the coordinates of the chosen parameters, take a homogeneous sequence `X` with
least first element, and suppose a counterexample exists on `X`.  Each coordinate of the chosen
parameters is decreasing, increasing or constant along disjoint blocks.  Decreasing is
impossible in a well-order; increasing gives a homogeneous sequence with a smaller first
element; if all are constant, one parameter list separates each two of three blocks, and there
are only two truth values. -/

namespace LogicUnity.CrossRepo.SubtleOmega

universe u

variable {Ω : Type u} [LinearOrder Ω]

/-- `Ω → (ω)^{<ω}_2`. -/
def ErdosOmega (Ω : Type u) [LinearOrder Ω] : Prop :=
  ∀ F : List Ω → Prop, ∃ X : ℕ → Ω, StrictMono X ∧ ∀ I J : List ℕ,
    I.Pairwise (· < ·) → J.Pairwise (· < ·) → I.length = J.length →
      (F (I.map X) ↔ F (J.map X))

/-! ### Index lists -/

theorem exists_above (I : List ℕ) : ∃ b, ∀ i ∈ I, i < b := by
  induction I with
  | nil => exact ⟨0, by simp⟩
  | cons a I ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max (a + 1) b, fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (hb i hi) (le_max_right _ _)

theorem inc_append {I K : List ℕ} {b : ℕ} (pI : I.Pairwise (· < ·)) (pK : K.Pairwise (· < ·))
    (hI : ∀ i ∈ I, i < b) (hK : ∀ k ∈ K, b ≤ k) : (I ++ K).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨pI, pK, fun i hi k hk => lt_of_lt_of_le (hI i hi) (hK k hk)⟩

theorem inc_range (b n : ℕ) : (List.range' b n).Pairwise (· < ·) := List.pairwise_lt_range'

theorem range_ge {b n : ℕ} : ∀ k ∈ List.range' b n, b ≤ k := fun k hk => by
  rw [List.mem_range'_1] at hk; exact hk.1

theorem range_lt {b n : ℕ} : ∀ k ∈ List.range' b n, k < b + n := fun k hk => by
  rw [List.mem_range'_1] at hk; exact hk.2

/-- Countably many colourings at once. -/
theorem ErdosOmega.countable (E : ErdosOmega Ω) (F : ℕ → List Ω → Prop) :
    ∃ X : ℕ → Ω, StrictMono X ∧ ∀ e (I J : List ℕ), I.Pairwise (· < ·) → J.Pairwise (· < ·) →
      I.length = J.length → (F e (I.map X) ↔ F e (J.map X)) := by
  obtain ⟨X, hX, hom⟩ := E fun s =>
    F (Nat.unpair s.length).2 (s.take (Nat.unpair s.length).1)
  refine ⟨X, hX, fun e I J pI pJ len => ?_⟩
  have extend : ∀ I : List ℕ, I.Pairwise (· < ·) → ∃ I' : List ℕ, I'.Pairwise (· < ·) ∧
      I'.length = Nat.pair I.length e ∧ I'.take I.length = I := by
    intro I pI
    obtain ⟨b, hb⟩ := exists_above I
    refine ⟨I ++ List.range' b (Nat.pair I.length e - I.length),
      inc_append pI (inc_range _ _) hb range_ge, ?_, by simp⟩
    have := Nat.left_le_pair I.length e
    simp; omega
  obtain ⟨I', pI', lI', tI⟩ := extend I pI
  obtain ⟨J', pJ', lJ', tJ⟩ := extend J pJ
  have h := hom I' J' pI' pJ' (by rw [lI', lJ', len])
  simp only [List.length_map, lI', lJ', Nat.unpair_pair, ← List.map_take] at h
  rw [tI] at h
  rw [tJ] at h
  exact h

/-! ### The colours -/

section Colours

variable (A : List Ω → Set (List Ω × ℕ)) (d : Ω)

/-- `p` is a parameter list of length `l` below the head of `s` on which `A`, at tag `m`,
differs between the two halves of `s`. -/
def Differs (n m l : ℕ) (s p : List Ω) : Prop :=
  p.length = l ∧ (∀ x ∈ p, ∀ y ∈ s.head?, x < y) ∧
    ¬((p, m) ∈ A (s.take n) ↔ (p, m) ∈ A (s.drop n))

open Classical in
noncomputable def wit (n m l : ℕ) (s : List Ω) : List Ω :=
  if h : ∃ p, Differs A n m l s p then Classical.choose h else []

theorem wit_spec {n m l : ℕ} {s : List Ω} (h : ∃ p, Differs A n m l s p) :
    Differs A n m l s (wit A n m l s) := by
  unfold wit; rw [dif_pos h]; exact Classical.choose_spec h

/-- Coordinate functions: arity `2n`, tag, parameter length, coordinate. -/
abbrev Fn := ℕ × ℕ × ℕ × ℕ

noncomputable def val (g : Fn) (s : List Ω) : Ω := (wit A g.1 g.2.1 g.2.2.1 s).getD g.2.2.2 d

/-- Apply a function to consecutive blocks of length `r`. -/
def blk (r : ℕ) (f : List Ω → Ω) : ℕ → List Ω → List Ω
  | 0, _ => []
  | k + 1, s => f (s.take r) :: blk r f k (s.drop r)

inductive Base
  | ex (n m l : ℕ)
  | lt (g : Fn)
  | gt (g : Fn)

def Base.toNat : Base → ℕ × ℕ × ℕ × ℕ × ℕ
  | .ex n m l => (0, n, m, l, 0)
  | .lt g => (1, g)
  | .gt g => (2, g)

theorem Base.toNat_inj : Function.Injective Base.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [Base.toNat]

instance : Countable Base := Base.toNat_inj.countable

def Base.sem : Base → List Ω → Prop
  | .ex n m l, s => ∃ p, Differs A n m l s p
  | .lt g, s => val A d g (s.take (2 * g.1)) < val A d g (s.drop (2 * g.1))
  | .gt g, s => val A d g (s.drop (2 * g.1)) < val A d g (s.take (2 * g.1))

/-- A base colour after a chain of block substitutions. -/
def sem (b : Base) : List Fn → List Ω → Prop
  | [], s => b.sem A d s
  | g :: gs, s => sem b gs (blk (2 * g.1) (val A d g) (s.length / (2 * g.1)) s)

/-- `X` is homogeneous for every colour. -/
def Hom (X : ℕ → Ω) : Prop :=
  StrictMono X ∧ ∀ (b : Base) (gs : List Fn) (I J : List ℕ), I.Pairwise (· < ·) →
    J.Pairwise (· < ·) → I.length = J.length → (sem A d b gs (I.map X) ↔ sem A d b gs (J.map X))

end Colours

theorem ErdosOmega.exists_hom (E : ErdosOmega Ω) (A : List Ω → Set (List Ω × ℕ)) (d : Ω) :
    ∃ X, Hom A d X := by
  haveI : Nonempty (Base × List Fn) := ⟨(.ex 0 0 0, [])⟩
  obtain ⟨dec, hdec⟩ := exists_surjective_nat (Base × List Fn)
  obtain ⟨X, hX, hom⟩ := E.countable fun e s => sem A d (dec e).1 (dec e).2 s
  refine ⟨X, hX, fun b gs I J pI pJ len => ?_⟩
  obtain ⟨e, he⟩ := hdec (b, gs)
  simpa [he] using hom e I J pI pJ len

/-! ### Blocks of a chart -/

def spread (r : ℕ) (I : List ℕ) : List ℕ := I.flatMap fun i => List.range' (i * r) r

theorem spread_length (r : ℕ) (I : List ℕ) : (spread r I).length = I.length * r := by
  induction I with
  | nil => simp [spread]
  | cons a I ih =>
    simp only [spread, List.flatMap_cons, List.length_append, List.length_range',
      List.length_cons] at ih ⊢
    rw [ih]; ring

theorem spread_inc (r : ℕ) {I : List ℕ} (pI : I.Pairwise (· < ·)) :
    (spread r I).Pairwise (· < ·) := by
  induction I with
  | nil => simp [spread]
  | cons a I ih =>
    obtain ⟨ha, pI'⟩ := List.pairwise_cons.mp pI
    refine inc_append (b := (a + 1) * r) (inc_range _ _) (ih pI') ?_ ?_
    · intro i hi
      have := range_lt i hi
      rw [add_mul, one_mul]; exact this
    · intro k hk
      obtain ⟨i, hi, hk⟩ := List.mem_flatMap.mp hk
      exact (Nat.mul_le_mul_right r (ha i hi)).trans (range_ge k hk)

theorem blk_spread (r : ℕ) (f : List Ω → Ω) (X : ℕ → Ω) (I : List ℕ) :
    blk r f I.length ((spread r I).map X) =
      I.map fun i => f ((List.range' (i * r) r).map X) := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    have e : (spread r (a :: I)).map X =
        (List.range' (a * r) r).map X ++ (spread r I).map X := by
      simp [spread]
    rw [List.length_cons, e]
    simp only [blk, List.map_cons]
    rw [List.take_left' (by simp), List.drop_left' (by simp), ih]

/-- A coordinate that increases along blocks is again a homogeneous sequence. -/
theorem hom_blocks {A : List Ω → Set (List Ω × ℕ)} {d : Ω} {X : ℕ → Ω} (H : Hom A d X)
    (g : Fn) (pos : 0 < g.1)
    (inc : StrictMono fun i => val A d g ((List.range' (i * (2 * g.1)) (2 * g.1)).map X)) :
    Hom A d fun i => val A d g ((List.range' (i * (2 * g.1)) (2 * g.1)).map X) := by
  refine ⟨inc, fun b gs I J pI pJ len => ?_⟩
  have key : ∀ K : List ℕ, (sem A d b (g :: gs) ((spread (2 * g.1) K).map X) ↔
      sem A d b gs (K.map fun i => val A d g ((List.range' (i * (2 * g.1)) (2 * g.1)).map X))) := by
    intro K
    have : ((spread (2 * g.1) K).map X).length / (2 * g.1) = K.length := by
      rw [List.length_map, spread_length]; exact Nat.mul_div_cancel _ (by omega)
    simp only [sem]
    rw [this, blk_spread]
  rw [← key I, ← key J]
  exact H.2 b (g :: gs) _ _ (spread_inc _ pI) (spread_inc _ pJ) (by simp [spread_length, len])

/-! ### The main argument -/

/-- On a homogeneous sequence with least first element there is no separating parameter list. -/
theorem no_differs [WellFoundedLT Ω] {A : List Ω → Set (List Ω × ℕ)} {d : Ω} {X : ℕ → Ω}
    (H : Hom A d X) (least : ∀ Y, Hom A d Y → X 0 ≤ Y 0) {n m l : ℕ} (pos : 0 < n)
    {K : List ℕ} (pK : K.Pairwise (· < ·)) (lK : K.length = 2 * n) :
    ¬ ∃ p, Differs A n m l (K.map X) p := by
  intro ex
  have all : ∀ K : List ℕ, K.Pairwise (· < ·) → K.length = 2 * n →
      Differs A n m l (K.map X) (wit A n m l (K.map X)) := fun K' p' l' =>
    wit_spec A ((H.2 (.ex n m l) [] K K' pK p' (by rw [lK, l'])).mp ex)
  -- comparisons of one coordinate along disjoint blocks
  have eqc : ∀ c < l, ∀ K K' : List ℕ, (K ++ K').Pairwise (· < ·) → K.length = 2 * n →
      K'.length = 2 * n → val A d (n, m, l, c) (K.map X) = val A d (n, m, l, c) (K'.map X) := by
    intro c hc
    have tr : ∀ K K' L L' : List ℕ, (K ++ K').Pairwise (· < ·) → K.length = 2 * n →
        K'.length = 2 * n → (L ++ L').Pairwise (· < ·) → L.length = 2 * n → L'.length = 2 * n →
        ((val A d (n, m, l, c) (K.map X) < val A d (n, m, l, c) (K'.map X) →
          val A d (n, m, l, c) (L.map X) < val A d (n, m, l, c) (L'.map X)) ∧
        (val A d (n, m, l, c) (K'.map X) < val A d (n, m, l, c) (K.map X) →
          val A d (n, m, l, c) (L'.map X) < val A d (n, m, l, c) (L.map X))) := by
      intro K K' L L' p1 a1 b1 p2 a2 b2
      have h1 := H.2 (.lt (n, m, l, c)) [] (K ++ K') (L ++ L') p1 p2 (by simp [a1, b1, a2, b2])
      have h2 := H.2 (.gt (n, m, l, c)) [] (K ++ K') (L ++ L') p1 p2 (by simp [a1, b1, a2, b2])
      simp only [sem, Base.sem, List.map_append] at h1 h2
      rw [List.take_left' (by simp [a1]), List.drop_left' (by simp [a1]),
        List.take_left' (by simp [a2]), List.drop_left' (by simp [a2])] at h1 h2
      exact ⟨h1.mp, h2.mp⟩
    have blocks : ∀ i : ℕ, (List.range' (i * (2 * n)) (2 * n) ++
        List.range' ((i + 1) * (2 * n)) (2 * n)).Pairwise (· < ·) := fun i =>
      inc_append (b := (i + 1) * (2 * n)) (inc_range _ _) (inc_range _ _)
        (fun k hk => by have := range_lt k hk; rw [add_mul, one_mul]; exact this) range_ge
    intro K K' p1 a1 b1
    rcases lt_trichotomy (val A d (n, m, l, c) (K.map X)) (val A d (n, m, l, c) (K'.map X))
      with h | h | h
    · exfalso
      have inc : StrictMono fun i =>
          val A d (n, m, l, c) ((List.range' (i * (2 * n)) (2 * n)).map X) :=
        strictMono_nat_of_lt_succ fun i =>
          (tr K K' _ _ p1 a1 b1 (blocks i) (by simp) (by simp)).1 h
      have le := least _ (hom_blocks H (n, m, l, c) pos inc)
      have D := all (List.range' (0 * (2 * n)) (2 * n)) (inc_range _ _) (by simp)
      have hd : ((List.range' (0 * (2 * n)) (2 * n)).map X).head? = some (X 0) := by
        obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
        rw [hk]; simp [List.range'_succ]
      have lt : val A d (n, m, l, c) ((List.range' (0 * (2 * n)) (2 * n)).map X) < X 0 := by
        refine D.2.1 _ ?_ _ (by rw [hd]; rfl)
        have hl := D.1
        simp only [val]
        rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hc)]
        exact List.getElem_mem _
      exact absurd le (not_le.mpr lt)
    · exact h
    · exfalso
      have dec : StrictAnti fun i =>
          val A d (n, m, l, c) ((List.range' (i * (2 * n)) (2 * n)).map X) :=
        strictAnti_nat_of_succ_lt fun i =>
          (tr K K' _ _ p1 a1 b1 (blocks i) (by simp) (by simp)).2 h
      exact not_strictAnti_of_wellFoundedLT _ dec
  have eqw : ∀ K K' : List ℕ, (K ++ K').Pairwise (· < ·) → K.length = 2 * n →
      K'.length = 2 * n → wit A n m l (K.map X) = wit A n m l (K'.map X) := by
    intro K K' p1 a1 b1
    obtain ⟨p2, p3, -⟩ := List.pairwise_append.mp p1
    have l1 := (all K p2 a1).1
    have l2 := (all K' p3 b1).1
    refine List.ext_getElem (by rw [l1, l2]) fun c h1 h2 => ?_
    have := eqc c (by rw [l1] at h1; exact h1) K K' p1 a1 b1
    simp only [val] at this
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  -- three blocks, one parameter list
  have far : ∀ a b : ℕ, a + n ≤ b → b + n ≤ 3 * n →
      wit A n m l ((List.range' a n ++ List.range' b n).map X) =
        wit A n m l ((List.range' (3 * n) (2 * n)).map X) ∧
      ¬((wit A n m l ((List.range' (3 * n) (2 * n)).map X), m) ∈ A ((List.range' a n).map X) ↔
        (wit A n m l ((List.range' (3 * n) (2 * n)).map X), m) ∈ A ((List.range' b n).map X)) := by
    intro a b ab bn
    have p1 : (List.range' a n ++ List.range' b n).Pairwise (· < ·) :=
      inc_append (inc_range _ _) (inc_range _ _)
        (fun k hk => lt_of_lt_of_le (range_lt k hk) ab) range_ge
    have e := eqw (List.range' a n ++ List.range' b n) (List.range' (3 * n) (2 * n))
      (inc_append p1 (inc_range _ _) (fun k hk => by
        rcases List.mem_append.mp hk with hk | hk
        · have := range_lt k hk; omega
        · have := range_lt k hk; omega) range_ge) (by simp; omega) (by simp)
    refine ⟨e, ?_⟩
    have D := (all _ p1 (by simp; omega)).2.2
    rw [e, List.map_append, List.take_left' (by simp), List.drop_left' (by simp)] at D
    exact D
  have h1 := (far 0 n (by omega) (by omega)).2
  have h2 := (far n (2 * n) (by omega) (by omega)).2
  have h3 := (far 0 (2 * n) (by omega) (by omega)).2
  tauto

/-- **The partition property gives a regressively homogeneous chart for every assignment.** -/
theorem homogOmega_of_erdosOmega [WellFoundedLT Ω] (E : ErdosOmega Ω) : HomogOmega Ω := by
  intro A
  obtain ⟨X0, -, -⟩ := E fun _ => True
  let d := X0 0
  obtain ⟨X1, H1⟩ := E.exists_hom A d
  obtain ⟨_, ⟨X, H, rfl⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := Ω))
    {a | ∃ X, Hom A d X ∧ X 0 = a} ⟨_, X1, H1, rfl⟩
  have least : ∀ Y, Hom A d Y → X 0 ≤ Y 0 := fun Y hY => not_lt.mp (mn _ ⟨Y, hY, rfl⟩)
  refine ⟨X, H.1, fun I J pI pJ IJ i₀ hd p m lo mem => ?_⟩
  have len := IJ.length_eq
  obtain ⟨I', rfl⟩ : ∃ I', I = i₀ :: I' := by
    cases I with | nil => simp at hd | cons a I' => simp at hd; exact ⟨I', by rw [hd]⟩
  obtain ⟨j₀, J', rfl⟩ : ∃ j₀ J', J = j₀ :: J' := by
    cases J with | nil => simp at len | cons a J' => exact ⟨a, J', rfl⟩
  have ij : i₀ ≤ j₀ := (List.forall₂_cons.mp IJ).1
  obtain ⟨b1, h1⟩ := exists_above (i₀ :: I')
  obtain ⟨b2, h2⟩ := exists_above (j₀ :: J')
  let K := List.range' (max b1 b2) (i₀ :: I').length
  have cmp : ∀ (a : ℕ) (L : List ℕ), (a :: L).Pairwise (· < ·) →
      (a :: L).length = (i₀ :: I').length → (∀ i ∈ a :: L, i < max b1 b2) → i₀ ≤ a →
      ((p, m) ∈ A ((a :: L).map X) ↔ (p, m) ∈ A (K.map X)) := by
    intro a L pL lL bL ia
    by_contra h
    refine no_differs (n := (i₀ :: I').length) (m := m) (l := p.length) H least (by simp)
      (inc_append pL (inc_range (max b1 b2) (i₀ :: I').length) bL range_ge)
      (by simp only [List.length_append, List.length_range', lL]; omega) ⟨p, rfl, ?_, ?_⟩
    · intro x hx y hy
      simp at hy; subst hy
      exact lt_of_lt_of_le (lo x hx) (H.1.monotone ia)
    · rw [List.map_append, List.take_left' (by simpa using lL), List.drop_left' (by simpa using lL)]
      exact h
  exact (cmp i₀ I' pI rfl (fun i hi => lt_of_lt_of_le (h1 i hi) (le_max_left _ _)) le_rfl).mpr
    ((cmp j₀ J' pJ len.symm (fun i hi => lt_of_lt_of_le (h2 i hi) (le_max_right _ _)) ij).mp mem)

theorem erdosOmega_of_homogOmega (H : HomogOmega Ω) : ErdosOmega Ω := by
  intro F
  obtain ⟨X, hX, hom⟩ := H fun s => {q | (q.2 = 0 ∧ F s) ∨ (q.2 = 1 ∧ ¬ F s)}
  refine ⟨X, hX, ?_⟩
  -- lists above a given list have the same colour
  have up : ∀ I K : List ℕ, I.Pairwise (· < ·) → K.Pairwise (· < ·) → I.length = K.length →
      (∀ i ∈ I, ∀ k ∈ K, i ≤ k) → (F (I.map X) ↔ F (K.map X)) := by
    intro I K pI pK len le
    cases I with
    | nil => cases K with | nil => exact Iff.rfl | cons => simp at len
    | cons a I =>
      have f2 : List.Forall₂ (· ≤ ·) (a :: I) K :=
        List.forall₂_iff_get.mpr ⟨len, fun i h1 h2 => le _ (List.get_mem _ _) _ (List.get_mem _ _)⟩
      have h0 := hom (a :: I) K pI pK f2 a rfl [] 0 (by simp)
      have h1 := hom (a :: I) K pI pK f2 a rfl [] 1 (by simp)
      simp at h0 h1
      simp only [List.map_cons]
      exact ⟨fun h => by by_contra c; exact h1 c h, h0⟩
  intro I J pI pJ len
  obtain ⟨b1, h1⟩ := exists_above I
  obtain ⟨b2, h2⟩ := exists_above J
  rw [up I (List.range' (max b1 b2) I.length) pI (inc_range _ _) (by simp)
      fun i hi k hk => ((h1 i hi).le.trans (le_max_left _ _)).trans (range_ge k hk),
    up J (List.range' (max b1 b2) I.length) pJ (inc_range _ _) (by simp [len])
      fun i hi k hk => ((h2 i hi).le.trans (le_max_right _ _)).trans (range_ge k hk)]

/-- **`HomogOmega` is exactly `Ω → (ω)^{<ω}_2`.** -/
theorem homogOmega_iff_erdosOmega [WellFoundedLT Ω] : HomogOmega Ω ↔ ErdosOmega Ω :=
  ⟨erdosOmega_of_homogOmega, homogOmega_of_erdosOmega⟩

/-- The property passes to every longer well-order. -/
theorem ErdosOmega.mono {Ω' : Type*} [LinearOrder Ω'] (E : ErdosOmega Ω) (f : Ω ↪o Ω') :
    ErdosOmega Ω' := by
  intro F
  obtain ⟨X, hX, hom⟩ := E fun s => F (s.map f)
  refine ⟨f ∘ X, f.strictMono.comp hX, fun I J pI pJ len => ?_⟩
  simpa [List.map_map] using hom I J pI pJ len

open LogicUnity.TrackA LogicUnity.TrackA.Raw in
open RawBLPWellFormed RawMacroLeaves in
/-- **Rank existence from an ω-Erdős well-order.** -/
theorem ranked_of_erdosOmega [WellFoundedLT Ω] (E : ErdosOmega Ω) :
    ∀ P : Pat, Valid P → Ranked P :=
  ranked_of_homogOmega (homogOmega_of_erdosOmega E)

end LogicUnity.CrossRepo.SubtleOmega

#print axioms LogicUnity.CrossRepo.SubtleOmega.homogOmega_iff_erdosOmega
#print axioms LogicUnity.CrossRepo.SubtleOmega.ErdosOmega.mono
#print axioms LogicUnity.CrossRepo.SubtleOmega.ranked_of_erdosOmega
