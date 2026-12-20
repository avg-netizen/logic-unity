import LogicUnity.CrossRepo.JointPinsCardinalBaseRepresentation

/-!
# Alignment by the order of finitely many labels

When the labels used by a finite family have the same order
before and after a change, the family can be read with the same
names in two increasing ground charts. The labels themselves
need no closure properties.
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

variable {n i j : ℕ}

namespace Atlas
variable (A : Atlas M H)

variable {L : Finset (IterUlt M)} {g h : IterUlt M → Ω}

theorem extend (M : NormalMeasure Ω) (f : Fin n → Ω) (b : StrictMono f) :
    ∃ t : ℕ → Ω, StrictMono t ∧ ∀ i : Fin n, t i = f i := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let G := insert d (Finset.univ.image f)
  have m : G.Nonempty := ⟨d,Finset.mem_insert_self _ _⟩
  obtain ⟨y,h,z⟩ := M.above (S:=Set.univ) Filter.univ_mem (G.max' m)
  obtain ⟨w,k,e⟩ := starts (M:=M) (D:=Set.univ) Filter.univ_mem h
  let t (i : ℕ) := if c : i < n then f ⟨i,c⟩ else w i
  refine ⟨t,fun i j a => ?_,fun i => by simp [t,i.isLt]⟩
  unfold t
  split_ifs with u v
  · exact b (show (⟨i,u⟩ : Fin n) < ⟨j,v⟩ from a)
  · have l : f ⟨i,u⟩ ∈ G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _))
    exact (Finset.le_max' G _ l).trans_lt
      (z.trans_le (e.symm.trans_le (k.1.monotone (Nat.zero_le j))))
  · omega
  exact k.1 a

theorem chart (b : StrictMonoOn g (L : Set I)) :
    ∃ t : ℕ → Ω, StrictMono t ∧ ∀ i : Fin L.card, t i = g ((L.orderIsoOfFin rfl) i).val := by
  let f := L.orderIsoOfFin rfl
  exact extend M _ (fun i j l => b (f i).property (f j).property (f.strictMono l))

theorem positions {w : ℕ → I} (b : StrictMono w) (k : ∀ i < n, w i ∈ L) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i < n, ∃ j : Fin L.card, p i = j.val ∧
      ((L.orderIsoOfFin rfl) j).val = w i := by
  let f := L.orderIsoOfFin rfl
  let q (i : Fin n) := f.symm ⟨w i,k _ i.isLt⟩
  have h : StrictMono q := fun _ _ l => f.symm.strictMono (b l)
  let N := L.card
  let p (i : ℕ) := if l : i < n then (q ⟨i,l⟩).val else N+i
  refine ⟨p,fun i j l => ?_,fun i l => ?_⟩
  · unfold p
    split_ifs with a b
    · exact h (show (⟨i,a⟩ : Fin n) < ⟨j,b⟩ from l)
    · exact (q ⟨i,a⟩).isLt.trans_le (Nat.le_add_right _ j)
    · omega
    omega
  exact ⟨q ⟨i,l⟩,dif_pos l,congrArg Subtype.val (f.apply_symm_apply _)⟩

theorem align {w : ℕ → I} (x : H) (b : StrictMono w) (k : ∀ i < span x, w i ∈ L)
    (a : StrictMono t) (c : StrictMono u)
    (r : ∀ i : Fin L.card, t i = g ((L.orderIsoOfFin rfl) i).val)
    (z : ∀ i : Fin L.card, u i = h ((L.orderIsoOfFin rfl) i).val) :
    ∃ y : H, A.read t y = A.read (g ∘ w) x ∧ A.read u y = A.read (h ∘ w) x := by
  obtain ⟨p,d,e⟩ := positions b k
  refine ⟨A.act d x,(A.rename t a d x).trans (A.finite _ _ _ ?_),
    (A.rename u c d x).trans (A.finite _ _ _ ?_)⟩
  · intro i l
    obtain ⟨j,q,v⟩ := e i l
    exact (congrArg t q).trans ((r j).trans (congrArg g v))
  intro i l
  obtain ⟨j,q,v⟩ := e i l
  exact (congrArg u q).trans ((z j).trans (congrArg h v))

theorem reads_order {f : I → I} (b : StrictMonoOn f (L : Set I)) :
    AE M {t | StrictMonoOn (fun z => val (f z) t) (L : Set I)} := by
  let T (x y : I) := {t | x < y → val (f x) t < val (f y) t}
  have a (x) (h : x ∈ L.toList) (y) (m : y ∈ L.toList) : AE M (T x y) := by
    by_cases l : x < y
    · exact ((lt_iff_ae _ _).mp (b (Finset.mem_toList.mp h) (Finset.mem_toList.mp m) l)).mono
        fun _ z _ => z
    exact ae_of_forall fun _ z => (l z).elim
  have k := AE.list (M:=M) L.toList (fun x => {t | ∀ y ∈ L.toList, t ∈ T x y})
    (fun x h => AE.list L.toList (T x) (a x h))
  exact k.mono fun _ w i h j l => w i (Finset.mem_toList.mpr h) j (Finset.mem_toList.mpr l)

end Atlas
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.extend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.chart
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.positions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.align
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.reads_order
