import LogicUnity.CrossRepo.JointPinsCardinalBasePointed

/-!
# Natural codes with the correct term at each seed

The naturality is simultaneous for all increasing shifts. The
first label representing a seed is literally that seed. After a
change of labels the new distinguished points are obtained by a
single strictly increasing thinning that fixes every old seed.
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

variable {F : Set (IterUlt M)} {B : Finset (IterUlt M)}
variable {f : IterUlt M → IterUlt M}

variable {A}

namespace Code
variable (C : Code A)
variable {g : Ω → Ω}

structure Marked : Prop where
  natural : C.Natural
  initial : ∀ i, C.term (s i) = A.point 0 ∧ C.labels (s i) 0 = s i

theorem marked {u : Ω → Ω} (v : Pointed A u) : ∃ C : Code A, C.Marked := by
  choose t k h using v.encode
  choose g e pin using h
  choose x m using A.constant g
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let w (z : I) (i : ℕ) := ofFn M (rep z).arity d (fun u => t (val z u) i)
  have b (z i) : AE M {u | val (w z i) u = t (val z u) i} :=
    val_ofFn d (fun u l a => congrArg (fun y => t y i) (val_congr z a))
  have inc (z) : StrictMono (w z) := by
    intro i j a
    exact (lt_iff_ae _ _).mpr (((b z i).inter (b z j)).mono (fun u r =>
      lt_of_eq_of_lt r.1 ((k (val z u) a).trans_eq (Eq.symm r.2))))
  have back (z) : A.build (x z) (w z) = z := by
    have l := Full.Thin.ae_first (span (x z)) (fun i => {u | val (w z i) u = t (val z u) i})
      (M:=M) (fun i _ => b z i)
    apply (eq_iff_ae _ _).mpr
    refine ((A.at_build (x z) (w z)).inter ((m z).inter l)).mono ?_
    rintro u ⟨q,r,h⟩
    exact q.trans ((A.finite (x z) _ _ h).trans
      ((congrArg (A.read (t (val z u))) (Eq.symm r)).trans (e (val z u))))
  refine ⟨⟨x,w,inc,back⟩,?_,?_⟩
  swap
  · intro i
    have h := Full.Thin.ae_coord v.fixed i
    obtain ⟨u,l,n⟩ := (h.inter (m (s i))).nonempty
    exact ⟨(Eq.symm n).trans (pin (val (s i) u) l).2,(eq_iff_ae _ _).mpr
      (((b (s i) 0).inter h).mono fun u t => Eq.trans t.1 (pin _ t.2).1)⟩
  intro p a z
  constructor
  · obtain ⟨u,r,v,q⟩ :=
      ((m (shift M _ a z)).inter ((val_shift a z).inter (ae_comp a (m z)))).nonempty
    exact (Eq.symm r).trans ((congrArg g v).trans q)
  funext i
  apply (eq_iff_ae _ _).mpr
  refine ((b (shift M _ a z) i).inter ((val_shift a z).inter
    ((ae_comp a (b z i)).inter (val_shift a (w z i))))).mono ?_
  rintro u ⟨r,v,q,l⟩
  exact r.trans ((congrArg (fun y => t y i) v).trans ((Eq.symm q).trans (Eq.symm l)))

theorem evaluate {w : ℕ → I} (v : Pointed A g) (m : StrictMono w) :
    A.build (A.point 0) w = Full.Thin.trim g (w 0) := by
  classical
  let N := span (A.point 0) + 1
  have l := Full.Thin.ae_first N (fun j => {t | ∀ i < j, val (w i) t < val (w j) t})
    (M:=M) (fun j _ => Full.Thin.ae_first j (fun i => {t | val (w i) t < val (w j) t})
      (fun _ h => (lt_iff_ae _ _).mp (m h)))
  have r : AE M {t | g (val (w 0) t) = Full.Thin.read g (w 0) t} := by
    by_cases y : w 0 ∈ Set.range s
    · obtain ⟨i,b⟩ := y
      rw [←b]
      simpa only [Full.Thin.read_seed,Set.mem_setOf_eq] using Full.Thin.ae_coord v.fixed i
    exact ae_of_forall fun _ => by simp [Full.Thin.read,y]
  apply (eq_iff_ae _ _).mpr
  refine ((A.at_build (A.point 0) w).inter (l.inter (r.inter
    (Full.Thin.eval_trim g (w 0))))).mono ?_
  rintro t ⟨k,p,h,u⟩
  obtain ⟨a,d,e⟩ := extend M (fun i : Fin N => val (w i.val) t) (fun i j b => p j j.isLt i b)
  exact k.trans ((A.finite (A.point 0) _ a (fun i b => (e ⟨i,Nat.lt_succ_of_lt b⟩).symm)).trans
    ((v.initial a d).trans ((congrArg g (e ⟨0,Nat.zero_lt_succ _⟩)).trans
      (Eq.trans h (Eq.symm u)))))

theorem at_seed (v : Pointed A g) (h : C.Marked) (l : StrictMonoOn f (C.support F))
    (d : s i ∈ F) : C.change f (s i) = Full.Thin.trim g (f (s i)) := by
  obtain ⟨a,b⟩ := h.initial i
  have m : StrictMono (f ∘ C.labels (s i)) := fun j k e =>
    l ⟨(⟨_,d⟩,j),rfl⟩ ⟨(⟨_,d⟩,k),rfl⟩ (C.mono _ e)
  rw [change,a,evaluate v m,Function.comp_apply,b]

end Code
end Atlas
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.marked
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.evaluate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Atlas.Code.at_seed
