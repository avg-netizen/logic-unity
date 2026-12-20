import LogicUnity.CrossRepo.JointPinsCardinalBaseAction

/-!
# Presenting the entire ground order by finite tuples of labels

The union of the charts contains a set of measure one. Its order
type is therefore the original order type. Its intrinsic rows and
formulas agree with the ambient ones by witness closure. Transport
by the order isomorphism gives an exhaustive presentation in which
all the native relations can be read on any common increasing chart.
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


theorem large_size (h : S ∈ M.U) : #S = #Ω := by
  refine le_antisymm (mk_set_le _) (le_of_not_gt fun l => ?_)
  let A := Set.Ioi '' S
  have b : #A < #Ω := mk_image_le.trans_lt l
  have u : ∀ T ∈ A, T ∈ M.U := by
    rintro _ ⟨x,_,rfl⟩
    exact M.tail _
  obtain ⟨a,e,k⟩ := M.U.nonempty_of_mem (M.U.inter_mem h (small_intersection u b))
  exact lt_irrefl a (k _ (Set.mem_image_of_mem Set.Ioi e))

theorem enumerate (h : S ∈ M.U) : Nonempty (Ω ≃o S) := by
  have t : Ordinal.type (α:=Ω) (· < ·) = Ordinal.type (α:=S) (· < ·) := by
    refine le_antisymm ?_ ?_
    · rw [←base_order_type (M:=M),←large_size h]
      exact ord_le_type _
    let g : RelEmbedding (fun x y : S => x < y) (fun x y : Ω => x < y) :=
      ⟨Function.Embedding.subtype _,Iff.rfl⟩
    exact g.ordinal_type_le
  obtain ⟨g⟩ := Ordinal.type_eq.mp t
  exact ⟨OrderIso.ofRelIsoLT g⟩

noncomputable def span (x : H) := (rep x.val).arity

structure Atlas (M : NormalMeasure Ω) (H : Set (IterUlt M)) extends SeedHull H where
  small : #H < #Ω
  read : (ℕ → Ω) → H → Ω
  finite : ∀ x t u, (∀ j < span x, t j = u j) → read t x = read u x
  onto : ∀ a : Ω, ∃ t, StrictMono t ∧ ∃ x, read t x = a
  truth : ∀ t, StrictMono t → Elementary (read t)
  signs : ∀ t, StrictMono t → ∀ n x y, E n x y ↔ E n (read t ∘ x) (read t ∘ y)
  rename : ∀ t, StrictMono t → ∀ {p : ℕ → ℕ} (m : StrictMono p) x,
    read t (toSeedHull.act m x) = read (t ∘ p) x

variable (v : Checks M d H D R)

include v in
theorem atlas_of_checks (l : #H < #Ω) (a : Ω ≃o D) (e : arena H D ≃o Ω) :
    Nonempty (Atlas M H) := by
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
  refine ⟨v.toSeedHull,l,f,fun x t u h => congrArg g
    (sample_agree x (fun i m => congrArg b (h i m))),?_,?_,?_,?_⟩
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
  intro t k p m x
  exact congrArg g (v.reindex (good t k) m x)

theorem atlas (M : NormalMeasure Ω) :
    ∃ H : Set (IterUlt M), H.Countable ∧ Nonempty (Atlas M H) := by
  have l := many M
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨Y,_,b,w⟩ := names (M:=M) (F:=∅) d le_rfl (by simp)
  have m := b.trans_lt l
  obtain ⟨S,x⟩ := checks w m (fun _ : PUnit.{u+1} => binary (fun _ _ => True))
    (mk_le_aleph0.trans_lt l)
  obtain ⟨a⟩ := enumerate x.large
  obtain ⟨e⟩ := enumerate (M:=M) (Filter.mem_of_superset x.large (seed_subset x))
  exact ⟨Y,le_aleph0_iff_set_countable.mp b,atlas_of_checks x m a e.symm⟩

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.large_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.enumerate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.atlas_of_checks
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.atlas
