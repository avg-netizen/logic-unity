import LogicUnity.CrossRepo.AppOrbitGluing
import LogicUnity.CrossRepo.AppDyadicOutputBound

/-! The moving-critical gluing has a second obstruction independent
of spacing. A genuine transported orbit becomes invisible to *every*
eventual finite Laver observation. -/
namespace LogicUnity.CrossRepo.AppMovingObserverBarrier

open LogicUnity.TrackA LaverFBridge AppSourceSupply AppRibbonCopy
open AppDyadicCritical AppDyadicOutputBound

variable (E : EmbeddingAlgebra ℕ) (g : E.A)

def transition (stage : ℕ) : E.A := uWord E g (stage+2)

def movingWord : ℕ → E.A
  | 0 => transition E g 0
  | n+1 => E.app (transition E g n) (movingWord n)

/-- The word is transported by actual application, not selected
again to realize each finite stage. Its entire critical orbit
sits at consecutive moving rail indices. -/
theorem movingWord_orbit (n j : ℕ) :
    E.act (movingWord E g n) (kappa E g (n+2+j)) = kappa E g (n+2+j+1) := by
  induction n with
  | zero =>
    unfold movingWord transition
    rw [orbit_shift,if_neg (by omega)]
  | succ n ih =>
    have one : n+1+2+j=n+2+j+1 := by omega
    have trans (a : ℕ) (h : n+2≤a) :
        E.act (transition E g n) (kappa E g a) = kappa E g (a+1) := by
      unfold transition
      rw [orbit_shift,if_neg (not_lt_of_ge h)]
    change E.act (E.app (transition E g n) (movingWord E g n)) (kappa E g (n+1+2+j)) = _
    rw [one,←trans (n+2+j) (by omega),E.act_app,ih,trans (n+2+j+1) (by omega)]

theorem movingWord_crit (n : ℕ) :
    E.crit (movingWord E g n) = kappa E g (n+2) := by
  induction n with
  | zero => exact crit_uWord E g _
  | succ n ih =>
    change E.crit (E.app (transition E g n) (movingWord E g n)) = _
    rw [E.crit_app,ih,transition,orbit_shift,if_neg (by omega)]

def selfOrbit {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (A : EmbeddingAlgebra α) (w : A.A) : ℕ → A.A
  | 0 => w
  | k+1 => A.app (selfOrbit A w k) (selfOrbit A w k)

theorem selfOrbit_act {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (A : EmbeddingAlgebra α) (w : A.A) (k : ℕ) :
    ∀ i, A.act (selfOrbit A w k) (kappa A w (k+i))=kappa A w (k+i+1) := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    have e : k+1+i=k+i+1 := by omega
    change A.act (A.app (selfOrbit A w k) (selfOrbit A w k)) (kappa A w (k+1+i)) = _
    rw [e,←ih i,A.act_app,ih i]
    convert ih (i+1) using 2 <;> congr 1

theorem selfOrbit_crit {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (A : EmbeddingAlgebra α) (w : A.A) (k : ℕ) :
    A.crit (selfOrbit A w k)=kappa A w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change A.crit (A.app (selfOrbit A w k) (selfOrbit A w k)) = _
    rw [A.crit_app,ih]
    exact selfOrbit_act A w k 0

def movingOrbit (n k : ℕ) : E.A := selfOrbit E (movingWord E g n) k

theorem movingOrbit_crit (n k : ℕ) :
    E.crit (movingOrbit E g n k)=kappa E g (n+2+k) := by
  rw [movingOrbit,selfOrbit_crit]
  induction k with
  | zero => exact movingWord_crit E g n
  | succ k ih =>
    rw [kappa,ih,movingWord_orbit]
    congr 1

theorem movingOrbit_transition (n k : ℕ) :
    movingOrbit E g (n+1) k = E.app (transition E g n) (movingOrbit E g n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change E.app (movingOrbit E g (n+1) k) (movingOrbit E g (n+1) k) =
      E.app (transition E g n) (E.app (movingOrbit E g n k) (movingOrbit E g n k))
    rw [ih,E.ld (transition E g n)]

theorem movingOrbit_distinct (n : ℕ) : Function.Injective (movingOrbit E g n) := by
  intro i j eq
  have h := congrArg E.crit eq
  rw [movingOrbit_crit,movingOrbit_crit] at h
  exact Nat.add_left_cancel ((kappa_strictMono E g).injective h)

private theorem zero_below_crit (H : Leveled) {w : Canonical} {level : ℕ}
    (le : level≤(canonicalAlgebra H).crit w) : laverLevels.val level (read w)=0 := by
  revert le
  refine Quotient.inductionOn w ?_
  intro a le
  change level≤sig H a at le
  change evalL level (read (Quotient.mk termSetoid a)) % 2^level=0
  rw [read_mk,(sig_zero H a level).mpr le,Nat.mod_self]

/-- In the moving gluing, every fixed table coordinate is eventually
top for each transported orbit word, despite distinct criticals. -/
theorem eventually_invisible (H : Leveled) (k level : ℕ) :
    ∀ n≥level, laverLevels.val level
      (read (movingOrbit (canonicalAlgebra H) generator n k))=0 := by
  intro n ge
  apply zero_below_crit
  rw [movingOrbit_crit]
  have aux (j : ℕ) : j≤kappa (canonicalAlgebra H) generator j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (kappa_lt_succ _ _ j))
  exact ge.trans ((show n≤n+2+k by omega).trans (aux _))

theorem no_eventual_coordinate_separation (H : Leveled) {i j : ℕ} (ne : i≠j) :
    (∀ n, movingOrbit (canonicalAlgebra H) generator n i ≠ movingOrbit (canonicalAlgebra H) generator n j)
    ∧ ∀ level, ∃ N, ∀ n≥N,
      laverLevels.val level (read (movingOrbit (canonicalAlgebra H) generator n i)) =
      laverLevels.val level (read (movingOrbit (canonicalAlgebra H) generator n j)) := by
  refine ⟨fun n eq => ne (movingOrbit_distinct _ _ n eq),fun level => ⟨level,?_⟩⟩
  intro n le
  rw [eventually_invisible H i level n le,eventually_invisible H j level n le]

/-- Keeping the eventual finite Laver coordinates of the direct
system cannot even separate two neighboring transported words. -/
theorem no_eventual_observer (H : Leveled) (k : ℕ) (obs : ℕ → ℕ)
    (eventual : ∀ level, ∃ N, ∀ n≥N, laverLevels.val level
      (read (movingOrbit (canonicalAlgebra H) generator n k))=obs level)
    (detects : ∃ level, obs level≠0) : False := by
  obtain ⟨level,nz⟩ := detects
  obtain ⟨N,h⟩ := eventual level
  exact nz ((h (max N level) (le_max_left ..)).symm.trans
    (eventually_invisible H k level _ (le_max_right ..)))

/-- Any ordinal-cap continuation admitting every equal-top left
application above this full transported orbit is ill-founded at that
cap. It needs a restricted edge relation or a different stratum, not
merely extra ordinal room between the pins. -/
theorem no_unrestricted_orbit_cap {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {A : EmbeddingAlgebra α} (g : A.A) (τ : α) (room : ∀ k, kappa A g k<τ) :
    ¬Acc (Capped.Below (E:=A)) ⟨τ,g,room 0⟩ := by
  let path (k : ℕ) : Capped A := ⟨τ,selfOrbit A g k,(selfOrbit_crit A g k).symm ▸ room k⟩
  have edge : ∀ k, Capped.Below (path (k+1)) (path k) :=
    fun k => Or.inr ⟨rfl,selfOrbit A g k,rfl⟩
  exact not_acc_iff_exists_descending_chain.mpr ⟨path,rfl,edge⟩

#print axioms movingWord_orbit
#print axioms movingOrbit_transition
#print axioms movingOrbit_distinct
#print axioms eventually_invisible
#print axioms no_eventual_coordinate_separation
#print axioms no_eventual_observer
#print axioms no_unrestricted_orbit_cap

end LogicUnity.CrossRepo.AppMovingObserverBarrier
