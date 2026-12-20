import LogicUnity.CrossRepo.JointPinsCardinalBaseMeet

/-!
# Names for closure in the ground order

A name for any entry of a ground witness list uses only the slots
read by its arguments. Closing the measured hull under these names
takes no additional cardinal budget.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

variable {d : Ω}

noncomputable def run (t : ℕ → Ω) (x : I) := val x t

noncomputable def atList (d : Ω) (a : Need) (k : ℕ) (L K N : List I) (t : ℕ → Ω) : Ω :=
  (witness d a (L.map (run t)) (K.map (run t)) (N.map (run t))).getD k d

noncomputable def length (L : List I) : ℕ := L.toFinset.sup fun x => (rep x).arity

noncomputable def name (d : Ω) (a : Need) (k : ℕ) (L K N : List I) : I :=
  ofFn M (length (L ++ K ++ N)) d (atList d a k L K N)

theorem read_name (d : Ω) (a : Need) (k : ℕ) (L K N : List I) :
    AE M {t | run t (name d a k L K N) = atList d a k L K N t} := by
  apply val_ofFn
  intro t u h
  have e (x : I) (m : x ∈ L ++ K ++ N) : run t x = run u x :=
    val_congr x (fun i b => h i (b.trans_le
      (Finset.le_sup (f:=fun y => (rep y).arity) (List.mem_toFinset.mpr m))))
  have l : L.map (run t) = L.map (run u) :=
    List.map_congr_left (fun x m => e x (by simp [m]))
  have k' : K.map (run t) = K.map (run u) :=
    List.map_congr_left (fun x m => e x (by simp [m]))
  have n : N.map (run t) = N.map (run u) :=
    List.map_congr_left (fun x m => e x (by simp [m]))
  rw [atList,atList,l,k',n]

structure Names (d : Ω) (H : Set I) : Prop extends SeedHull H where
  closed : ∀ a k L K N, (∀ x ∈ L, x ∈ H) → (∀ x ∈ K, x ∈ H) → (∀ x ∈ N, x ∈ H) →
    name d a k L K N ∈ H

theorem names {F : Set I} (d : Ω) (l : ℵ₀ ≤ c) (b : #F ≤ c) :
    ∃ Y : Set I, F ⊆ Y ∧ #Y ≤ c ∧ Names d Y := by
  let op : ULift.{u} (ℕ ⊕ List ℕ) ⊕ ULift.{u} (Need × ℕ) → List I → List I → List I → List I :=
    Sum.elim (seedOp M) (fun z L K N => [name d z.down.1 z.down.2 L K N])
  obtain ⟨Y,e,m,v,w⟩ := native_hull (s 0) l (mk_le_aleph0.trans l) op b
  refine ⟨Y,e,m,⟨v,?_,?_⟩,?_⟩
  · intro n
    exact w (.inl ⟨.inl n⟩) [] [] [] (by simp) (by simp) (by simp) _ List.mem_cons_self
  · intro p a x hx
    apply w (.inl ⟨.inr (Blocks.word x p)⟩) [x] [] [] (by simpa using hx) (by simp) (by simp)
    simp [op,seedOp,Blocks.read_shift x a]
  exact fun a k L K N l q t => w (.inr ⟨(a,k)⟩) L K N l q t _ List.mem_cons_self

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.read_name
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.names


/-!
# Tests for a single set of simultaneous ground evaluations

The witness tests include arbitrary finite output indices. This
avoids any fixed bound on the length of a ground answer.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}


theorem short (h : #H < #Ω) (a : #ι < #Ω) : #(Trials H ι) < #Ω := by
  let b := max ℵ₀ (max (#H) (#ι))
  have v : b < #Ω := max_lt (many M) (max_lt h a)
  have m : ℵ₀ ≤ b := le_max_left _ _
  have u : #H ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have k : #ι ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have l : #(List H) ≤ b := (mk_list_le_max H).trans (max_le m u)
  have f : Cardinal.lift.{u} (#Fm) ≤ b :=
    (Cardinal.lift_le.mpr (Cardinal.mk_le_aleph0 (α:=Fm))).trans (by simpa using m)
  simp only [Trials,Tests,mk_sum,mk_prod,mk_list_eq_mk,mk_nat,lift_id,lift_uzero,lift_aleph0]
  exact (add_le_of_le m (add_le_of_le m (mul_le_of_le m l f)
    (mul_le_of_le m l (mul_le_of_le m l m))) (add_le_of_le m (mul_le_of_le m u m)
      (mul_le_of_le m l k))).trans_lt v

abbrev Tasks (H : Set I) := ULift.{u} (Need × ℕ) × List H × List H × List H

theorem size (b : #H < #Ω) : #(Tasks H) < #Ω := by
  let a := max ℵ₀ (#H)
  have v : a < #Ω := max_lt (many M) b
  have m : ℵ₀ ≤ a := le_max_left _ _
  have l : #(List H) ≤ a := mk_list_le_max H
  have f : #(ULift.{u} (Need × ℕ)) ≤ a := mk_le_aleph0.trans m
  simp only [Tasks,mk_prod,lift_id]
  exact (mul_le_of_le m f (mul_le_of_le m l (mul_le_of_le m l l))).trans_lt v

def Tasks.check (d : Ω) (z : Tasks H) : Set (ℕ → Ω) :=
  let a := z.1.down.1
  let i := z.1.down.2
  let L := z.2.1.map Subtype.val
  let K := z.2.2.1.map Subtype.val
  let N := z.2.2.2.map Subtype.val
  {t | run t (name d a i L K N) = atList d a i L K N t}

structure Checks (M : NormalMeasure Ω) (d : Ω) (H : Set (IterUlt M))
    (D : Set Ω) (R : ι → Extra Ω) : Prop extends Names d H where
  large : D ∈ M.U
  cores : ∀ x ∈ D, Core x ∧ CoreI x
  read : ∀ t, Good D t → ∀ z, t ∈ trial R H z
  close : ∀ t, Good D t → ∀ z : Tasks H, t ∈ Tasks.check d z

theorem checks (r : Names d H) (h : #H < #Ω) (R : ι → Extra Ω) (a : #ι < #Ω) :
    ∃ D, Checks M d H D R := by
  obtain ⟨X,b,k⟩ := common (short h a) (trial R H) (valid R)
  obtain ⟨Y,v,l⟩ := common (M:=M) (size h) (Tasks.check d) (fun _ => read_name _ _ _ _ _ _)
  exact ⟨X ∩ Y ∩ {x | Core x ∧ CoreI x},r,M.U.inter_mem (M.U.inter_mem b v) (core_set M),
    fun _ m => m.2,fun t w => k t (w.mono (fun _ u => u.1.1)),
    fun t w => l t (w.mono (fun _ u => u.1.2))⟩

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.short
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.checks


/-!
# Common charts in the actual measured order

Every increasing sequence from the selected core set realizes the
same native diagrams and all requested predicates. Reindexing the
input sequence agrees exactly with acting on the source hull.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

noncomputable def sample (t : ℕ → Ω) (x : H) := run t x.val

theorem ground_rows {n : ℕ} {x y z w : ℕ → Ω}
    (a : ∀ i ≤ n, x i = z i) (b : ∀ i ≤ n, y i = w i) :
    E n x y ↔ E n z w :=
  ⟨fun h => h.congr a b,fun h => h.congr (fun i k => (a i k).symm) (fun i k => (b i k).symm)⟩

namespace Checks
variable (v : Checks M d H D R) (w : Good D t)
include v w

theorem seed (i : ℕ) : sample t (v.point i) = t i := by
  have h : val (s (List.range i).length) t = t (List.range i).length :=
    (v.read t w (.inr (.inl (v.point 0,List.range i)))).2
  rw [List.length_range] at h
  exact h

theorem reindex (a : StrictMono p) (x : H) :
    sample t (v.act a x) = sample (t ∘ p) x := by
  let z := Blocks.word x.val p
  let b := Blocks.read x.val z
  have h : val (shift M _ b.strictMono x.val) t = val x.val (t ∘ b) :=
    (v.read t w (.inr (.inl (x,z)))).1
  rw [show shift M _ b.strictMono x.val = shift M _ a x.val from Blocks.read_shift _ a] at h
  exact h.trans (Blocks.word_agree x.val (Blocks.read_spec x.val a) t)

theorem elementary : Elementary (sample t : H → Ω) := by
  intro φ x
  obtain ⟨L,e⟩ := segment (H:=H) (x:=Subtype.val ∘ x) (n:=bd φ) (fun i _ => (x i).property)
  have a : Sat φ (listed L) ↔ Sat φ (vals (listed L) t) :=
    v.read t w (.inl (.inl (L,φ)))
  have b (i) (k : i < bd φ) : vals (listed L) t i = sample t (x i) :=
    congrArg (run t) (e i k)
  exact (sat_congr φ b).symm.trans (a.symm.trans ((sat_congr φ e).trans (v.incl φ x)))

theorem pins_at (n : ℕ) (x y : ℕ → H) :
    E n x y ↔ E n (sample t ∘ x) (sample t ∘ y) := by
  obtain ⟨L,e⟩ := segment (H:=H) (x:=Subtype.val ∘ x) (n:=n+1) (fun i _ => (x i).property)
  obtain ⟨K,f⟩ := segment (H:=H) (x:=Subtype.val ∘ y) (n:=n+1) (fun i _ => (y i).property)
  have a : E n (listed L) (listed K) ↔ E n (vals (listed L) t) (vals (listed K) t) :=
    v.read t w (.inl (.inr (L,K,n)))
  have X (i) (k : i ≤ n) := e i (Nat.lt_succ_of_le k)
  have Y (i) (k : i ≤ n) := f i (Nat.lt_succ_of_le k)
  exact (v.rows n x y).trans ((row_congr X Y).symm.trans (a.trans (ground_rows
    (fun i k => congrArg (run t) (X i k)) (fun i k => congrArg (run t) (Y i k)))))

theorem extra (a : ι) (x : ℕ → H) :
    Direct.Holds (R a) (Subtype.val ∘ x) ↔ sample t ∘ x ∈ (R a).truth := by
  obtain ⟨L,e⟩ := segment (H:=H) (x:=Subtype.val ∘ x) (n:=(R a).width)
    (fun i _ => (x i).property)
  have b : Direct.Holds (R a) (listed L) ↔ vals (listed L) t ∈ (R a).truth :=
    v.read t w (.inr (.inr (L,a)))
  have m (i) (h : i < (R a).width) : vals (listed L) t i = sample t (x i) :=
    congrArg (run t) (e i h)
  exact (extra_congr _ e).symm.trans (b.trans ⟨(R a).finite _ _ m,
    (R a).finite _ _ (fun i h => (m i h).symm)⟩)

end Checks
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Checks.seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Checks.reindex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Checks.elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Checks.pins_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Checks.extra

