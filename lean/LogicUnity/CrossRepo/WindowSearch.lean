import LogicUnity.CrossRepo.LongPartner
import LogicUnity.CrossRepo.HowardThreshold

/-! Finite searches for the first base of a long or doubled partner.
The input table supplies all arithmetic and reflection tests. The search does
not construct a table or decide the reflection relation on ordinals. -/

namespace LogicUnity.CrossRepo.Window

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {n : ℕ} {R : Rows} {f : Fin n → O}

inductive Query where
  | long (k : ℕ)
  | howard

/-- Start at the base and take `t` further additions of it. A missing
intermediate sum stops the computation. -/
def multiple (d : SignedDiagram 1 n) (i : Fin n) : ℕ → Option (Fin n)
  | 0 => some i
  | t+1 => (multiple d i t).bind fun p => Fin.find? (d.2.2 p i)

/-- The right summand of the endpoint is either a multiple of the base
or the partner itself. -/
def summand (q : Query) (d : SignedDiagram 1 n) (i j : Fin n) : Option (Fin n) :=
  match q with
  | .long k => multiple d i (k+1)
  | .howard => some j

def candidate (q : Query) (d : SignedDiagram 1 n) (i : Fin n) : Bool :=
  !d.2.1 i && decide (∃ j l, i < j ∧ d.1 1 i l ∧ d.1 1 j l ∧
    (summand q d i j).any (fun p => d.2.2 j p l))

/-- Least passing index, or `none` if the finite diagram has no witness. -/
def search (q : Query) (d : SignedDiagram 1 n) : Option (Fin n) :=
  Fin.find? (candidate q d)

theorem search_iff (q : Query) (d : SignedDiagram 1 n) (i : Fin n) :
    search q d = some i ↔ candidate q d i = true ∧ ∀ j < i, candidate q d j = false :=
  Fin.find?_eq_some_iff

theorem multiple_iff (hf : StrictMono f) (i : Fin n) (t : ℕ) (p : Fin n) :
    multiple (signedDiagram R 1 true f) i t = some p ↔
      f p = f i * ((t+1 : ℕ) : O) ∧
      ∀ r : ℕ, 0 < r → r ≤ t+1 → f i * (r : O) ∈ Set.range f := by
  induction t generalizing p with
  | zero =>
    simp only [multiple, Option.some.injEq, Nat.zero_add, Nat.cast_one, mul_one]
    constructor
    · rintro rfl
      refine ⟨rfl, fun r hr h => ?_⟩
      rw [show r = 1 by omega, Nat.cast_one, mul_one]
      exact ⟨i,rfl⟩
    · exact fun h => hf.injective h.1.symm
  | succ t ih =>
    have sum (u : Fin n) :
        Fin.find? ((signedDiagram R 1 true f).2.2 u i) = some p ↔
          f u + f i = f p := by
      rw [Fin.find?_eq_some_iff]
      simp only [signedDiagram, Bool.true_and, decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨And.left, fun h => ⟨h, fun j hj e => hj.ne (hf.injective (e.symm.trans h))⟩⟩
    rw [multiple, Option.bind_eq_some_iff]
    simp only [ih, sum]
    have step : f i * ((t.succ+1 : ℕ) : O) = f i * ((t+1 : ℕ) : O) + f i := by
      rw [Nat.cast_succ, mul_add_one]
    constructor
    · rintro ⟨u,⟨hu,hprev⟩,he⟩
      have hp := he.symm.trans ((congrArg (· + f i) hu).trans step.symm)
      refine ⟨hp, fun r hr h => ?_⟩
      by_cases e : r = t.succ+1
      · exact ⟨p,by rwa [e]⟩
      exact hprev r hr (by omega)
    · rintro ⟨hp,hall⟩
      obtain ⟨u,hu⟩ := hall (t+1) (by omega) (by omega)
      exact ⟨u,⟨hu,fun r hr h => hall r hr (by omega)⟩, by rw [hu,hp,step]⟩

private theorem candidate_iff (hf : StrictMono f) (q : Query) (i : Fin n) :
    candidate q (signedDiagram R 1 true f) i = true ↔
      0 < f i ∧ ∃ j l, f i < f j ∧ R 1 (f i) (f l) ∧ R 1 (f j) (f l) ∧
        ∃ p, summand q (signedDiagram R 1 true f) i j = some p ∧ f j + f p = f l := by
  simp [candidate, signedDiagram, Option.any_eq_true, pos_iff_ne_zero, hf.lt_iff_lt]

theorem candidate_long_iff (h : StrictMono f) (k : ℕ) (i : Fin n) :
    candidate (.long k) (signedDiagram R 1 true f) i = true ↔
      (∀ r : ℕ, 0 < r → r ≤ k+2 → f i * (r : O) ∈ Set.range f) ∧
      ∃ b ∈ Set.range f, LongPartner R k (f i) b ∧
        b + f i * ((k+2 : ℕ) : O) ∈ Set.range f := by
  rw [candidate_iff h]
  simp only [summand, multiple_iff h]
  constructor
  · rintro ⟨hi,j,l,hij,ri,rj,p,⟨hp,hm⟩,e⟩
    rw [hp] at e
    rw [←e] at ri rj
    exact ⟨hm,_,⟨j,rfl⟩,⟨hi,hij,ri,rj⟩,l,e.symm⟩
  · rintro ⟨hm,_,⟨j,rfl⟩,⟨hi,hij,ri,rj⟩,l,hl⟩
    obtain ⟨p,hp⟩ := hm (k+2) (by omega) le_rfl
    rw [←hl] at ri rj
    exact ⟨hi,j,l,hij,ri,rj,p,⟨hp,hm⟩,by rw [hp,hl]⟩

theorem candidate_howard_iff (h : StrictMono f) (i : Fin n) :
    candidate .howard (signedDiagram R 1 true f) i = true ↔
      0 < f i ∧ ∃ b ∈ Set.range f, f i < b ∧ R 1 (f i) (b+b) ∧
        R 1 b (b+b) ∧ b+b ∈ Set.range f := by
  rw [candidate_iff h]
  simp only [summand, Option.some.injEq]
  constructor
  · rintro ⟨hi,j,l,hij,ri,rj,_,rfl,e⟩
    rw [←e] at ri rj
    exact ⟨hi,_,⟨j,rfl⟩,hij,ri,rj,l,e.symm⟩
  · rintro ⟨hi,_,⟨j,rfl⟩,hij,ri,rj,l,hl⟩
    rw [←hl] at ri rj
    exact ⟨hi,j,l,hij,ri,rj,j,rfl,hl.symm⟩

private theorem search_at (hf : StrictMono f) {q : Query} {d : SignedDiagram 1 n}
    {i : Fin n} (hit : candidate q d i = true)
    (low : ∀ j, candidate q d j = true → f i ≤ f j) :
    search q d = some i := by
  refine (search_iff q d i).mpr ⟨hit, fun j hj => ?_⟩
  exact Bool.eq_false_iff.mpr fun h => (hf hj).not_ge (low j h)

/-- Once a window has the canonical partner, endpoint and partial sums,
its least passing coordinate realizes the global long minimum. -/
theorem search_long (hR : presents (· ≤ 1) true R) (hf : StrictMono f) (k : ℕ) :
    let x := longMinimum (k+1)
    let y := x ^ (x ^ ((k+1 : ℕ) : O))
    (∀ r : ℕ, 0 < r → r ≤ k+2 → x * (r : O) ∈ Set.range f) →
    y ∈ Set.range f → y + x * ((k+2 : ℕ) : O) ∈ Set.range f →
    ∃ i, search (.long k) (signedDiagram R 1 true f) = some i ∧ f i = x := by
  intro x y hm hy hc
  have hx := hm 1 Nat.one_pos (by omega)
  rw [Nat.cast_one,mul_one] at hx
  obtain ⟨i,hi⟩ := hx
  obtain ⟨real,_,lower⟩ := longMinimum_realization hR k
  refine ⟨i,search_at hf ?_ ?_,hi⟩
  · rw [candidate_long_iff hf,hi]
    exact ⟨hm,y,hy,real,hc⟩
  · intro j hj
    obtain ⟨_,b,_,h,_⟩ := (candidate_long_iff hf k j).mp hj
    rw [hi]
    exact (lower _ b h).1

/-- The doubled partner test needs just the three positive coordinates. -/
theorem search_howard (hR : presents (· ≤ 1) true R) (hf : StrictMono f)
    (ha : howardThreshold ∈ Set.range f) (hb : howardPartner ∈ Set.range f)
    (hc : howardPartner + howardPartner ∈ Set.range f) :
    ∃ i, search .howard (signedDiagram R 1 true f) = some i ∧ f i = howardThreshold := by
  obtain ⟨i,hi⟩ := ha
  have strict := (howard_four_least hR le_rfl).1.1
  have pos : 0 < howardThreshold := strict (show (0 : Fin 4) < 1 by decide)
  have lt : howardThreshold < howardPartner := strict (show (1 : Fin 4) < 2 by decide)
  obtain ⟨ca,cb⟩ := howard_exact_caps hR le_rfl
  refine ⟨i,search_at hf ?_ ?_,hi⟩
  · rw [candidate_howard_iff hf,hi]
    exact ⟨pos,howardPartner,hb,lt,(ca.2 _ ca.1).mpr le_rfl,(cb.2 _ cb.1).mpr le_rfl,hc⟩
  · intro j hj
    obtain ⟨_,b,_,ab,ra,rb,_⟩ := (candidate_howard_iff hf j).mp hj
    rw [hi]
    exact (howard_double_lower hR (Nat.zero_le _) le_rfl ab ra rb).1

end LogicUnity.CrossRepo.Window
