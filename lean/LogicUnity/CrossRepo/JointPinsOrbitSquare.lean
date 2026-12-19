import LogicUnity.CrossRepo.JointPinsFiniteTransport

/-!
# Fullness of a critical orbit is a finite application test

For a mover j with critical sequence X, the only extra finite
maps needed for fullness fix X₀ and shift X₁, X₂, ... forward
one step. Conversely, the full diagram provides such maps on
all finite tests in each bounded orbit segment.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}

open JointPinsSlidingDichotomy JointPinsParamClosureEquiv JointPinsStageOneParamThreshold
open JointPinsLaneTwoSidedPin


variable {X : ℕ → Ω} {j : Ω → Ω}

def later (X : ℕ → Ω) (i : ℕ) := X (i+1)
def advance (X : ℕ → Ω) (i : ℕ) := if i = 0 then X 0 else X (i+1)

def FiniteSquare (X : ℕ → Ω) :=
  ∀ n : ℕ, Transport (X 0) (n+1) X (advance X)

omit [WellFoundedLT Ω] in
theorem advance_shape (v : StrictMono X) (n : ℕ) : Shape n (advance X) (later X) := by
  constructor
  · intro i k d _
    unfold advance
    split_ifs <;> apply v <;> omega
  · exact fun _ _ h _ => v (Nat.succ_lt_succ h)
  intro i _
  unfold advance later
  split <;> apply v.monotone <;> omega

theorem full_head (h : Full X) (n : ℕ) : E n (advance X) (later X) := by
  let I (i : ℕ) := if i = 0 then 0 else i+1
  exact h.2 n I (· + 1) (by
    intro i k d _
    unfold I
    split_ifs <;> omega) (by omega) (by intro i _;unfold I;split <;> omega)
    |>.congr (fun i _ => by simp [I,advance,apply_ite X]) (fun _ _ => rfl)

theorem shifted_head (v : ∀ n, E n (advance X) (later X))
    (s : ∀ i, j (X i) = X (i+1)) (h : ∀ k A B, E k A B → E k (j ∘ A) (j ∘ B))
    (i n : ℕ) :
    E n (nextHead X i (fun r => i+1+r)) (fun r => X (i+1+r)) := by
  induction i with
  | zero =>
    refine (v n).congr ?_ ?_
    · intro i _
      simp [advance,nextHead,Nat.add_comm]
    intro i _
    simp [later,Nat.add_comm]
  | succ i ih =>
    refine (h _ _ _ ih).congr ?_ ?_
    · intro k _
      simp only [Function.comp_apply,nextHead]
      split
      · exact s i
      rw [s]
      congr 1
      omega
    intro k _
    rw [Function.comp_apply,s]
    congr 1
    omega

theorem full_of_head (m : StrictMono X) (v : ∀ n, E n (advance X) (later X))
    (s : ∀ i, j (X i) = X (i+1)) (h : ∀ k A B, E k A B → E k (j ∘ A) (j ∘ B)) :
    Full X := by
  have a (k : ℕ) : Adjacent k X :=
    ⟨fun _ _ t _ => m t,fun _ _ => shifted_head v s h _ _⟩
  exact ⟨m,fun n I K b e l => (a (K n)).row b e l le_rfl⟩

theorem orbit_row (h : Mover j p) (n : ℕ) : E n (orbit j p) (later (orbit j p)) := by
  exact (h.row (x:=orbit j p) (n:=n) (fun _ _ v _ => h.orbit_mono v) le_rfl).congr
    (fun _ _ => rfl) (fun _ _ => (orbit_succ _).symm)

theorem orbit_forward (h : Mover j p) (n : ℕ) :
    Transport p n (orbit j p) (later (orbit j p)) :=
  transport_of_map h.mono h.fix h.keep (fun _ _ => (orbit_succ _).symm)

theorem orbit_test (h : Mover j p) (n : ℕ) :
    E n (advance (orbit j p)) (later (orbit j p)) ↔
    Transport p n (orbit j p) (advance (orbit j p)) :=
  transport_test (orbit_row h n) (orbit_forward h n) rfl (advance_shape h.orbit_mono n)

theorem orbit_full_iff (h : Mover j p) :
    Full (orbit j p) ↔ FiniteSquare (orbit j p) := by
  refine ⟨fun l n => (orbit_test h _).mp (full_head l _),fun k => ?_⟩
  refine full_of_head h.orbit_mono ?_ (fun _ => (orbit_succ _).symm) h.keep
  intro n
  cases n with
  | zero => exact (orbit_row h 0).congr (by intro i z;interval_cases i;rfl) (fun _ _ => rfl)
  | succ n => exact (orbit_test h _).mpr (k n)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.advance_shape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.full_head
#print axioms LogicUnity.CrossRepo.JointPinsRoom.shifted_head
#print axioms LogicUnity.CrossRepo.JointPinsRoom.full_of_head
#print axioms LogicUnity.CrossRepo.JointPinsRoom.orbit_row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.orbit_forward
#print axioms LogicUnity.CrossRepo.JointPinsRoom.orbit_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.orbit_full_iff
