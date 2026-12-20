import LogicUnity.CrossRepo.BOPathStrict
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import Mathlib.Logic.Equiv.List

/-!
# Numbered addresses below the whole pure order-two core

Checks on numbers only inspect finite walks. The ordinal interpretation and
the proof of coverage are separate from the tests.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


def pathOf (n : ℕ) := Denumerable.ofNat (List ℕ) n
def number (xs : List ℕ) := Encodable.encode xs

@[simp] theorem path_number (xs : List ℕ) : pathOf (number xs) = xs :=
  Denumerable.ofNat_encode xs

@[simp] theorem number_path (n : ℕ) : number (pathOf n) = n :=
  Denumerable.encode_ofNat n

def live (n : ℕ) := (walk rawStep Named.bo (pathOf n)).isSome
def proper (n : ℕ) := live n && drops Named.bo (pathOf n)
def ltCode (m n : ℕ) := earlier Named.bo (pathOf m) (pathOf n)

def Holds (n : ℕ) (a : O) : Prop := Result Named.bo (pathOf n) a

theorem covers : (∃ n, Holds n a) ↔ a ≤ coreBound := by
  constructor
  · rintro ⟨n,w⟩
    exact Result.le w rank_coreBound
  intro h
  obtain ⟨P,e,r⟩ := realize_of_le_rank rank_coreBound h
  obtain ⟨xs,f⟩ := ConeDownJointStack.walk_iff.mpr e
  exact ⟨number xs,P,by rwa [path_number],r⟩

theorem live_iff : live n = true ↔ ∃ a, Holds n a := by
  unfold live
  constructor
  · intro h
    obtain ⟨Q,t⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨a,_,r⟩ := rank_below_reaches rank_coreBound
      (ConeDownJointStack.walk_iff.mp ⟨_,t⟩)
    exact ⟨a,Q,t,r⟩
  rintro ⟨a,Q,t,_⟩
  exact Option.isSome_iff_exists.mpr ⟨_,t⟩

theorem Holds.live (h : Holds m a) : Notation.live m = true :=
  live_iff.mpr ⟨a,h⟩

theorem Holds.unique (h : Holds m a) (t : Holds m b) : a = b :=
  Result.unique h t

theorem Holds.lt (h : Holds m a) (t : Holds n b) : ltCode m n = true ↔ a < b :=
  bo_compare h t

theorem Holds.proper (h : Holds n a) : Notation.proper n = true ↔ a < coreBound := by
  rw [Notation.proper, Bool.and_eq_true, h.live, eq_self_iff_true, true_and]
  exact drops_iff bo rank_coreBound h

theorem proper_iff : proper n = true ↔ ∃ a < coreBound, Holds n a := by
  constructor
  · intro h
    have l := h
    rw [proper,Bool.and_eq_true] at l
    obtain ⟨a,t⟩ := live_iff.mp l.1
    exact ⟨a,t.proper.mp h,t⟩
  rintro ⟨a,l,t⟩
  exact t.proper.mpr l

def same (m n : ℕ) := live m && !(ltCode m n) && !(ltCode n m)

theorem Holds.same (t : Holds n a) : Notation.same m n = true ↔ Holds m a := by
  by_cases h : Notation.live m = true
  · obtain ⟨b,u⟩ := live_iff.mp h
    have r : Holds m a ↔ b = a := ⟨u.unique,fun e => e ▸ u⟩
    simp only [Notation.same,Bool.and_eq_true,h,true_and,
      Bool.not_eq_true',Bool.eq_false_iff,r]
    exact ⟨fun e => le_antisymm (le_of_not_gt (e.2 ∘ (t.lt u).mpr))
       (le_of_not_gt (e.1 ∘ (u.lt t).mpr)),
      fun e => ⟨e.ge.not_gt ∘ (u.lt t).mp,e.le.not_gt ∘ (t.lt u).mp⟩⟩
  simp [Notation.same,h,show ¬ Holds m a from fun q => h q.live]


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.covers
#print axioms LogicUnity.CrossRepo.BOPath.Notation.live_iff
#print axioms LogicUnity.CrossRepo.BOPath.Notation.proper_iff
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Holds.lt
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Holds.same
