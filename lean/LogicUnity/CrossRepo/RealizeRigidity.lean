import LogicUnity.CrossRepo.RealizeAnswerIteration

/-!
# Uniqueness from well-founded iteration in the normalized slot model

Only two equations and the first two orbit steps are imposed. We do not
assume the four-slot Profile. The spacing of successive critical points
is the answer slot 7 from the specified chart.
-/
namespace LogicUnity.CrossRepo.RealizeRigidity

open RealizeSlotApplication RealizeSlotLimit RealizeQiCompletion RealizeAnswerIteration
open SubtleOmega TriplesMeasureSeeds

structure Normalized (f : Slot) : Prop where
  mono : StrictMono f
  zero : f 0 = 1
  one : f 1 = 2
  kr : Intertwines (K f) f 0
  jr : Intertwines f (R f) 0

theorem canonical : Normalized generator :=
  ⟨generator_profile.mono,rfl,rfl,generator_profile.intertwines.2.1,
    generator_profile.intertwines.2.2.2.2.1⟩

variable {f : Slot}

theorem Normalized.r_value (h : Normalized f) (i : ℕ) : R f i = max (f i) (i + 2) := by
  have e : K f = cut f 1 := by
    simpa [K,show cut f 0 = f from by funext n; simp [cut],h.zero] using
      (cut_app (a:=0) (b:=0) h.mono le_rfl)
  simp [R,app,e,cut,h.zero,h.one]

theorem Normalized.r_mono (h : Normalized f) : StrictMono (twice (R f)) := by
  apply twice_mono
  intro x y l
  rw [h.r_value,h.r_value]
  have := h.mono l
  omega

/-- Any excess of four in the undoubled generator persists forever. -/
theorem Normalized.excess (h : Normalized f) (ne : f ≠ generator) :
    ∃ a, ∀ i, a ≤ i → i + 8 ≤ twice (R f) i := by
  have low := least_generator h.mono h.zero h.one h.kr h.jr
  have large : ∃ m, m + 4 ≤ f m := by
    by_contra! upper
    have lo : 4 ≤ f 2 := low 2
    have hi : f 2 + (f 2 - 1) ≤ f (f 2) := by
      have e := h.jr 2
      have e0 : R f 0 = 2 := by rw [h.r_value,h.zero]; decide
      have e2 : R f 2 = f 2 := by rw [h.r_value]; omega
      rw [app,e0,e2,h.zero,if_neg (by omega)] at e
      exact e ▸ le_max_right _ _
    have two : f 2 = 4 := by have := upper (f 2); omega
    have three : f 3 = 5 := by
      have e := h.jr 1
      have e0 : R f 0 = 2 := by rw [h.r_value,h.zero]; decide
      have e1 : R f 1 = 3 := by rw [h.r_value,h.one]; decide
      rw [app,e0,e1,h.zero,h.one,two,if_neg (by decide),h.r_value,two] at e
      exact e.symm
    apply ne
    funext i
    by_cases l : i < 4
    · interval_cases i <;> first | exact h.zero | exact h.one | exact two | exact three
    · have lo' := low i
      simp [generator,l,show ¬ i < 2 by omega] at lo' ⊢
      have := upper i
      omega
  obtain ⟨m,hm⟩ := large
  have tail : ∀ i, m ≤ i → i + 4 ≤ f i := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact hm
    | succ i _ ih => have l : f i < f (i+1) := h.mono (Nat.lt_succ_self i); omega
  refine ⟨2*m,fun i hi => ?_⟩
  rw [twice,h.r_value]
  have := tail (i/2) (by omega)
  omega

universe u v
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)

def step (h : Normalized f) (n : ℕ) :=
  shift U (offset (7*n) (twice (R f))) (offset_mono h.r_mono _)

/-- This obstruction allows an arbitrary well-ordered target. It does
not require the proposed comparison maps to be shifts. -/
theorem rigid (h : Normalized f) {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
    (e : ℕ → IterUlt U → Y) (inc : ∀ n, StrictMono (e n))
    (compat : ∀ n x, e (n+1) (step U h n x) = e n x) : f = generator := by
  by_contra ne
  obtain ⟨a,tail⟩ := h.excess ne
  let w (n : ℕ) := e n (seed (M:=U) (7*n+a))
  have down (n : ℕ) : w (n+1) < w n := by
    dsimp only [w]
    rw [← compat n,step,shift_seed,offset_at]
    apply inc
    apply seed_strictMono
    have := tail a le_rfl
    omega
  obtain ⟨x,⟨m,rfl⟩,minimal⟩ := (wellFounded_lt (α:=Y)).has_min (Set.range w) ⟨w 0,0,rfl⟩
  exact minimal _ ⟨m+1,rfl⟩ (down m)

theorem canonical_step (n : ℕ) : step U canonical n = transition U n := by
  unfold step transition move
  have e := congrArg (offset (7*n)) r_eq.symm
  congr 1

variable [WellFoundedLT Ω]

def Admits (f : Slot) : Prop :=
  ∃ h : Normalized f, ∃ e : ℕ → IterUlt U → IterUlt U,
    (∀ n, StrictMono (e n)) ∧ ∀ n x, e (n+1) (step U h n x) = e n x

theorem admits_iff : Admits U f ↔ f = generator := by
  constructor
  · rintro ⟨h,e,l,c⟩
    exact rigid U h e l c
  · rintro rfl
    refine ⟨canonical,intoLimit U,intoLimit_mono U,?_⟩
    intro n x
    rw [canonical_step,square_limit]

/-- Arbitrarily late changes can preserve the application identities
and all earlier slots while destroying well-founded realizability. -/
theorem finite_ambiguity (N : ℕ) :
    ∃ g : Slot, Profile g ∧ Normalized g ∧ (∀ i < N, g i = generator i) ∧ ¬ Admits U g := by
  let g : Slot := fun i => generator i + if i < N+5 then 0 else 1
  have p : Profile g := by
    refine ⟨?_,?_,?_⟩
    · intro a b l
      have := generator_profile.mono l
      simp only [g]; split_ifs <;> omega
    · intro i l
      simp [g,show i < N+5 by omega,generator_profile.pre i l]
    · simp [g,show 4 < N+5 by omega]; exact generator_profile.room
  refine ⟨g,p,⟨p.mono,p.zero,p.one,p.intertwines.2.1,p.intertwines.2.2.2.2.1⟩,
    fun i l => by simp [g,show i < N+5 by omega],?_⟩
  rw [admits_iff]
  intro e
  have := congrFun e (N+5)
  simp [g] at this

end LogicUnity.CrossRepo.RealizeRigidity

#print axioms LogicUnity.CrossRepo.RealizeRigidity.rigid
#print axioms LogicUnity.CrossRepo.RealizeRigidity.admits_iff
#print axioms LogicUnity.CrossRepo.RealizeRigidity.finite_ambiguity
