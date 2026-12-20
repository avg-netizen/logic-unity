import LogicUnity.CrossRepo.JointPinsWellorderWindowWidth

/-!
# Transferring interval width and compressing short gaps

The only functions that need to be sampled are an interval
embedding and its inverse on the range.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


theorem Span.image (h : Span u a b) : Span ((j) u) ((j) a) ((j) b) := by
  classical
  obtain ⟨e⟩ := h.get
  let f := fun i => if v : i < u then (e ⟨i,v⟩).val else a
  have m (i) (l : i < u) : f i ∈ Set.Ico a b := by
    simp only [f,dif_pos l]
    exact (e ⟨i,l⟩).prop
  have t {i s} (l : i < s) (r : s < u) : f i < f s := by
    simp only [f,dif_pos r,dif_pos (l.trans r)]
    exact e.strictMono (show (⟨i,l.trans r⟩ : Set.Iio u) < ⟨s,r⟩ from l)
  choose y w using fun v : Set.Iio ((j) u) => evaluate z f v.val
  have v (i) : Seed z (y i) (fun s => s ∈ Set.Ico a b) :=
    (seed_below z i.prop).push z (w i) (fun _ _ l r => r ▸ m _ l)
  have c (i) : y i ∈ Set.Ico ((j) a) ((j) b) := by
    refine ⟨le_of_not_gt ?_,((v i).mono z (fun _ r => r.2)).lt z⟩
    intro l
    obtain ⟨_,r,m⟩ := ((v i).both z (seed_below z l)).witness z
    exact m.not_ge r.1
  refine Span.of (OrderEmbedding.ofStrictMono (fun i => ⟨y i,c i⟩) ?_)
  intro i s l
  have r : Pair z s.val i.val (fun x y => y < x) := pair_permits z (k:=none) l
  have q := r.first z (seed_below z s.prop)
  have k : Pair z (y s) i.val (fun x y => f y < x) :=
    (w s).reverse z |>.compose z q fun _ _ _ m u => (t u.2 u.1).trans_eq m
  exact Pair.lt z (k.compose z (w i) (fun _ _ _ l m => m.symm.trans_lt l))

theorem short_gap (h : Gap z p d) (m : ¬ Broad u d) : FromBelow z ((j) u) p := by
  classical
  unfold Broad at m
  push Not at m
  obtain ⟨a,l,b⟩ := m
  obtain ⟨e⟩ := thin b
  letI : Nonempty (Set.Ico a d) := ⟨⟨a,le_rfl,l⟩⟩
  let r := fun i : Set.Ico a d => (e i).val
  let f := fun i => if v : i ∈ Set.Ico a d then r ⟨i,v⟩ else u
  have g : Seed z p (fun t => t ∈ Set.Ico a d) :=
    ((seed_above z (h.bot _ l)).both z (seed_below z h.top)).mono z
      (fun _ w => ⟨w.1.le,w.2⟩)
  obtain ⟨q,k⟩ := evaluate z f p
  have v : Seed z q (fun i => i < u) := by
    refine g.push z k ?_
    intro i s t w
    rw [←w]
    simp only [f,dif_pos t]
    exact (e ⟨i,t⟩).prop
  refine ⟨q,(v.lt z).le,(fun i => (Function.invFun r i).val),?_⟩
  have w : Function.Injective r := fun _ _ t => e.injective (Subtype.ext t)
  refine ((k.first z g).reverse z).mono z ?_
  rintro i s ⟨t,b⟩
  rw [← b]
  simp only [f,dif_pos t]
  exact congrArg Subtype.val (Function.leftInverse_invFun w ⟨s,t⟩)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Span.image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.short_gap
