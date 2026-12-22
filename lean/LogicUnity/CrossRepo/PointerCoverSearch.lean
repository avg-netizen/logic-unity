import LogicUnity.CrossRepo.PointerCoverFinite

/-!
# An executable least length for controlled sequences of pure words
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
open EffectiveSelfIndexedEpsilon PaUseGentzenDescent
variable {c e : Code} {m n i j : ℕ}

namespace ProofWord

abbrev Packet (n : ℕ) := Fin (n+1) × (Fin n → Fin (n+3))

def unpack (t : Packet n) : Word := List.ofFn fun j : Fin t.1.val =>
  (t.2 ⟨j.val,j.isLt.trans_le (Nat.le_of_lt_succ t.1.isLt)⟩).val

theorem unpack_pack (w : Box n) : unpack (pack n w) = w.val := by
  apply List.ext_getElem
  · simp [unpack,pack]
  intro i _ _
  simp [unpack,pack]

def validWord (w : Word) : Bool :=
  decide (∀ i : Fin w.length, w[i.val] = 0 ∨ 3 ≤ w[i.val] ∧ w[i.val] < i.val+3)

theorem validWord_iff (w : Word) : validWord w = true ↔ Allowed w := by
  simp [validWord,Allowed,Fin.forall_iff]

def pass (B : ℕ → ℕ) (N : ℕ) : Bool :=
  decide (∀ f : (i : Fin N) → Packet (B i.val),
    (∀ i, validWord (unpack (f i)) = true) →
      ∃ i j, i < j ∧ test (unpack (f i)) (unpack (f j)) = true)

theorem pass_iff (B : ℕ → ℕ) (N : ℕ) : pass B N = true ↔ FiniteTest B N := by
  rw [pass,decide_eq_true_eq]
  constructor
  · intro h f k
    have t (i : Fin N) : unpack (pack (B i.val) ⟨f i,k i⟩) = f i := unpack_pack _
    obtain ⟨i,j,l,v⟩ := h (fun i => pack _ ⟨f i,k i⟩)
      (fun i => (validWord_iff _).mpr ((t i).symm ▸ (k i).1))
    exact ⟨i,j,l,by simpa only [t] using v⟩
  intro h f k
  apply h (fun i => unpack (f i))
  intro i
  exact ⟨(validWord_iff _).mp (k i),by rw [unpack,List.length_ofFn];exact Nat.le_of_lt_succ (f i).1.isLt⟩

theorem terminates (B : ℕ → ℕ) : ∃ N, pass B N = true := by
  obtain ⟨n,h⟩ := finite_test B
  exact ⟨_,(pass_iff _ _).mpr h⟩

def threshold (B : ℕ → ℕ) := Nat.find (terminates B)

theorem least (B : ℕ → ℕ) : IsLeast {n | FiniteTest B n} (threshold B) :=
  ⟨(pass_iff _ _).mp (Nat.find_spec (terminates B)),
    fun _ h => Nat.find_min' (terminates B) ((pass_iff _ _).mpr h)⟩

end ProofWord

#print axioms ProofWord.pass_iff
#print axioms ProofWord.least

end
end LogicUnity.CrossRepo.PointerCover.Stack
