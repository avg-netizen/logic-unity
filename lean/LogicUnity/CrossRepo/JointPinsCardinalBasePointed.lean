import LogicUnity.CrossRepo.JointPinsCardinalBaseOrbit

/-!
# Presentations normalized at all the old seeds

We retain the identification of the labels when transporting
the charts to the ground order. A fixed name for the first label
will make the change of labels compatible with arbitrary extra
equations at each seed.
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



structure Pointed (A : Atlas M H) (g : Ω → Ω) : Prop where
  strict : StrictMono g
  fixed : {x | g x = x} ∈ M.U
  initial : ∀ t, StrictMono t → A.read t (A.point 0) = g (t 0)

variable (v : Checks M d H D R)

include v in
theorem pointed_at (l : #H < #Ω) (a : Ω ≃o D) (e : arena H D ≃o Ω) :
    ∃ (A : Atlas M H) (g : Ω → Ω), Pointed A g := by
  classical
  let b : Ω → Ω := Subtype.val ∘ a
  let g (z : Ω) := if m : z ∈ arena H D then e ⟨z,m⟩ else d
  let f (t : ℕ → Ω) (x : H) := g (sample (b ∘ t) x)
  have good (t) (k : StrictMono t) : Good D (b ∘ t) :=
    ⟨((Subtype.strictMono_coe D).comp a.strictMono).comp k,fun i => (a (t i)).property⟩
  have eq (t) (k : StrictMono t) : f t = e ∘ readAt (good t k) := by
    funext x
    exact dif_pos (belongs (good t k) x)
  have u (x : arena H D) : ∃ y, x < y := by
    obtain ⟨z,_,m⟩ := M.above v.large (e x)
    exact ⟨e.symm z,e.lt_iff_lt.mp (by rwa [e.apply_symm_apply])⟩
  refine ⟨⟨v.toSeedHull,l,f,fun x t u h => congrArg g
    (sample_agree x (fun i m => congrArg b (h i m))),?_,?_,?_,?_⟩,Whole.label v a e,Whole.strict v a e,Whole.unchanged v a e,?_⟩
  · intro z
    obtain ⟨w,k,x,r⟩ := present (e.symm z)
    let t (i : ℕ) := a.symm ⟨w i,k.2 i⟩
    have j : StrictMono t := fun _ _ h => a.symm.strictMono (k.1 h)
    have p : b ∘ t = w := funext fun i => congrArg Subtype.val (a.apply_symm_apply ⟨w i,k.2 i⟩)
    refine ⟨t,j,x,?_⟩
    rw [eq t j,Function.comp_apply]
    exact (congrArg e ((show readAt (good t j) x = readAt k x from
      Subtype.ext (congrArg (fun u => sample u x) p)).trans r)).trans (e.apply_symm_apply z)
  · intro t k
    rw [eq t k]
    exact (Products.iso_elementary _ u).comp (readAt_elementary _ v)
  · intro t k n x y
    rw [eq t k]
    exact (readAt_signs _ v n x y).trans (Products.iso_rows _ _ _ _)
  · intro t k p m x
    exact congrArg g (v.reindex (good t k) m x)
  intro t k
  change f t (v.point 0) = Whole.label v a e (t 0)
  rw [eq t k]
  exact congrArg e (Subtype.ext (v.seed (good t k) 0))


theorem pointed (M : NormalMeasure Ω) :
    ∃ (H : Set (IterUlt M)) (A : Atlas M H) (g : Ω → Ω), Pointed A g := by
  have l := many M
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨Y,_,b,w⟩ := names (M:=M) (F:=∅) d le_rfl (by simp)
  have m := b.trans_lt l
  obtain ⟨S,x⟩ := checks w m (fun _ : PUnit.{u+1} => binary (fun _ _ => True))
    (mk_le_aleph0.trans_lt l)
  obtain ⟨a⟩ := enumerate x.large
  obtain ⟨e⟩ := enumerate (M:=M) (Filter.mem_of_superset x.large (seed_subset x))
  exact ⟨Y,pointed_at x m a e.symm⟩

variable {A : Atlas M H} {g : Ω → Ω}

theorem Pointed.encode (v : Pointed A g) (z : Ω) :
    ∃ t : ℕ → Ω, StrictMono t ∧ ∃ x, A.read t x = z ∧
      (g z = z → t 0 = z ∧ x = A.point 0) := by
  by_cases h : g z = z
  · obtain ⟨t,w,e⟩ := starts (M:=M) (D:=Set.univ) Filter.univ_mem (Set.mem_univ z)
    exact ⟨t,w.1,A.point 0,(v.initial t w.1).trans ((congrArg g e).trans h),fun _ => ⟨e,rfl⟩⟩
  obtain ⟨t,w,x,e⟩ := A.onto z
  exact ⟨t,w,x,e,fun t => (h t).elim⟩

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.pointed_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.pointed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Pointed.encode
