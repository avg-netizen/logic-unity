import LogicUnity.CrossRepo.RealizeRestrictionTail

/-!
# Which total maps of the critical orbit can occur?

They are exactly the strictly increasing maps that eventually translate
by a positive amount. The elementary insertions already generate them.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : ComposeLaws E) (j : E.A) {a b : Code} {i k n m p : ℕ}

local notation "κ" => kappa E j

def skip (p i : ℕ) := if i < p then i else i+1

theorem rise {f : ℕ → ℕ} (h : StrictMono f) (d : p < f p) {k : ℕ} (l : p ≤ k) :
    k < f k := by
  induction k,l using Nat.le_induction with
  | base => exact d
  | succ k _ ih => exact (Nat.succ_le_of_lt ih).trans_lt (h (Nat.lt_succ_self k))

theorem peel {f : ℕ → ℕ} (h : StrictMono f) (t : ∀ i ≥ m, f i = i + (n+1)) :
    ∃ p g, StrictMono g ∧ (∀ i ≥ m, g i = i+n) ∧ f = skip p ∘ g := by
  have q : ∃ i, i < f i := ⟨m,by rw [t _ le_rfl];omega⟩
  let p := Nat.find q
  have l : p ≤ m := Nat.find_min' q (by rw [t _ le_rfl];omega)
  have b (i) (a : i < p) : f i = i :=
    le_antisymm (le_of_not_gt (Nat.find_min q a)) h.le_apply
  have u (i) (a : p ≤ i) : i < f i := rise h (Nat.find_spec q) a
  let g := fun i => if i < p then i else f i-1
  have low (i) : i ≤ g i := by unfold g;split <;> first | exact le_rfl | exact Nat.le_sub_one_of_lt (u i (by omega))
  refine ⟨p,g,?_,?_,?_⟩
  · intro i k z
    by_cases a : i < p
    · rw [show g i = i from if_pos a]
      exact z.trans_le (low k)
    have := u i (by omega)
    have d := h z
    simp only [g,if_neg a,if_neg (by omega : ¬k<p)]
    omega
  · intro i a
    rw [show g i = _ from if_neg (not_lt_of_ge (l.trans a)),t _ a]
    omega
  funext i
  by_cases a : i < p
  · simp only [Function.comp_apply,skip,g,if_pos a,b _ a]
  have d := u i (by omega)
  simp only [Function.comp_apply,skip,g,if_neg a,if_neg (by omega : ¬f i-1 < p)]
  omega

def TotalMap (f : ℕ → ℕ) :=
  StrictMono f ∧ ∃ n > 0, ∃ m, ∀ i ≥ m, f i = i+n

def Acts (w : Code) (f : ℕ → ℕ) := ∀ i, E.act (eval C j w) (κ i) = κ (f i)

theorem insert_action (p : ℕ) : Acts C j (orbitWord p) (skip p) := by
  intro i
  rw [eval_orbit]
  exact orbit_shift j p i

theorem eventual_id {g : ℕ → ℕ} (d : StrictMono g) (r : ∀ i ≥ m, g i = i+0) : g = id := by
  funext i
  have v := r (max m i) (le_max_left _ _)
  by_contra u
  have c := (show i ≤ g i from d.le_apply).lt_of_ne (Ne.symm u)
  exact (rise d c (le_max_right m i)).ne v.symm

theorem exists_word {f : ℕ → ℕ} (h : StrictMono f) (t : ∀ i ≥ m, f i = i+(n+1)) :
    ∃ w, Acts C j w f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨p,g,d,r,rfl⟩ := peel h t
    rw [eventual_id d r,Function.comp_id]
    exact ⟨_,insert_action C j p⟩
  | succ n ih =>
    obtain ⟨p,g,d,r,rfl⟩ := peel h t
    obtain ⟨w,u⟩ := ih d r
    refine ⟨.comp (orbitWord p) w,fun i => ?_⟩
    rw [eval,C.act_comp,u i]
    exact insert_action C j p _

theorem total_iff (f : ℕ → ℕ) : (∃ w, Acts C j w f) ↔ TotalMap f := by
  constructor
  · rintro ⟨w,r⟩
    refine ⟨fun i k e => (kappa_strictMono E j).lt_iff_lt.mp ?_,
      _,positive w,cutoff w,fun i e => ?_⟩
    · rw [←r,←r]
      exact E.act_strictMono _ (kappa_strictMono E j e)
    exact (kappa_strictMono E j).injective ((r i).symm.trans (exact_tail C j w e))
  rintro ⟨h,_|n,t,m,e⟩
  · contradiction
  exact exists_word C j h e

theorem tot_action {w : Code} (h : ∀ i, Hit E j (eval C j w) i) : ∃ f, Acts C j w f := by
  choose f e using h
  exact ⟨f,fun i => (e i).symm⟩

theorem unit_total {w : Code} (h : ∀ i, Hit E j (eval C j w) i) (one : weight w = 1) :
    ∃ p, Acts C j w (skip p) := by
  obtain ⟨f,r⟩ := tot_action C j h
  have m := ((total_iff C j _).mp ⟨_,r⟩).1
  have t (i) (l : cutoff w ≤ i) : f i = i+(0+1) :=
    (kappa_strictMono E j).injective ((r i).symm.trans (by rw [exact_tail C j w l,one]))
  obtain ⟨p,g,d,u,rfl⟩ := peel m t
  rw [eventual_id d u,Function.comp_id] at r
  exact ⟨_,r⟩

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.peel
#print axioms LogicUnity.CrossRepo.RealizeRestriction.insert_action
#print axioms LogicUnity.CrossRepo.RealizeRestriction.exists_word
#print axioms LogicUnity.CrossRepo.RealizeRestriction.total_iff
#print axioms LogicUnity.CrossRepo.RealizeRestriction.tot_action
#print axioms LogicUnity.CrossRepo.RealizeRestriction.unit_total
