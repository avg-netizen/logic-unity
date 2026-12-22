import LogicUnity.CrossRepo.JointPinsWellorderExtensionTests
import LogicUnity.CrossRepo.JointPinsWellorderExtensionBranch

/-!
# Transferring all finite rows and countably determined labels
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}
universe v
variable {L : Type v} {B B' : PrefixData (Set.Iio o) L}
variable {T T' : PrefixTree (Set.Iio o) L}

/-- Labels with a definite value at each level. We use countable
intersections for labels given by countably many bits. -/
def Frozen (L : Type v) :=
  ∀ (x : O) (r : O → L), ∃ l, Seed z x (fun a => r a = l)

theorem frozen_countable [Countable L] : Frozen z L := by
  intro x r
  exact Seed.pick z (fun l a => r a = l)
    (SeedAll z _ _ fun a => ⟨r a,rfl⟩)

theorem frozen_bits {ι : Type*} [Countable ι] (c : L → ι → Prop)
    (d : Function.Injective c) : Frozen z L := by
  intro x r
  let s := fun i => Seed z x (fun a => c (r a) i)
  have e : Seed z x (fun a => c (r a) = s) := by
    have h (i) : Seed z x (fun a => c (r a) i ↔ s i) := by
      by_cases t : s i
      · exact Seed.mono z t (fun _ l => iff_of_true l t)
      exact ((Seed.not_iff z).mpr t).mono z (fun _ l => iff_of_false l t)
    exact ((Seed.all_iff z (fun i a => c (r a) i ↔ s i)).mpr h).mono z
      fun _ v => funext (fun i => propext (v i))
  obtain ⟨b,u⟩ := e.witness z
  exact ⟨r b,e.mono z (fun _ l => d (l.trans u.symm))⟩

theorem finite_values (x : ℕ → O) (n : ℕ) :
    ∃ p, ∃ F : ℕ → O → O, ∀ i < n, Value z p (F i) (x i) := by
  induction n with
  | zero => exact ⟨x 0,fun _ => id,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ n ih =>
    obtain ⟨p,F,r⟩ := ih
    obtain ⟨q,g,h,u,v⟩ := Windows.joint z p (x n)
    refine ⟨q,fun i => if i = n then h else F i ∘ g,fun i l => ?_⟩
    dsimp only
    split
    · next e => exact e.symm ▸ v
    · next e => exact u.comp z (r i (by omega))

theorem Seed.unique {ι : Type*} {r : O → ι} {a b : ι}
    (h : Seed z x (fun t => r t = a)) (t : Seed z x (fun t => r t = b)) : a = b := by
  obtain ⟨_,u,v⟩ := (h.both z t).witness z
  exact u.symm.trans v

structure ReadsData (B B' : PrefixData O L) : Prop where
  tag : ∀ p, Seed z p (fun a => B.tag a = B'.tag p)
  len : ∀ p, Seed z p (fun a => B.len a = B'.len p)
  row : ∀ i p, Value z p (B.row i) (B'.row i p)

theorem readsData_exists (h : Frozen z L) (B : PrefixData O L) :
    ∃ B', ReadsData z B B' := by
  choose tag t using fun x => h x B.tag
  choose len l using fun x => frozen_countable z x B.len
  choose row w using fun i p => Value.total z p (B.row i)
  suffices full : ∀ b n (x : ℕ → O), ∃ a, tag a = b ∧ len a = n ∧ ∀ i < n, row i a = x i from
    ⟨⟨tag,len,row,full⟩,t,l,w⟩
  intro b n x
  obtain ⟨p,F,r⟩ := finite_values z x n
  choose g u v s using fun a => B.full b n (fun i => F i a)
  obtain ⟨q,m⟩ := Value.total z p g
  have pull {P : O → Prop} (e : ∀ a, P (g a)) : Seed z q P := by
    exact Pair.left z (Pair.reverse z m) fun _ _ l => l ▸ e _
  refine ⟨q,Seed.unique z (t q) (pull u),Seed.unique z (l q) (pull v),fun i d => ?_⟩
  exact ((m.comp z (w i q)).eq z (r i d)).mpr (SeedAll z _ _ fun a => s a i d)

theorem Windows.Value.at_seed {P : O → Prop} (t : Value z p f x) (h : Seed z x P) :
    Seed z p (fun a => P (f a)) :=
  Pair.left z (Pair.last z t h) fun _ _ u => u.1.symm ▸ u.2

#print axioms frozen_countable
#print axioms frozen_bits
#print axioms finite_values
#print axioms Seed.unique
#print axioms readsData_exists
#print axioms Windows.Value.at_seed

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
