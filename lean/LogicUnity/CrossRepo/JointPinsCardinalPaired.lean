import LogicUnity.CrossRepo.JointPinsCardinalTests
import LogicUnity.CrossRepo.JointPinsProductMeasured

/-!
# Paired lifts on domains smaller than the selector size

First thin the lexicographic array simultaneously on all its unary
sections. Diagonal intersection handles all earlier arguments at each
level. The ordinary paired lifting equations are then pointwise.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Paired
open PairSlots
variable {H : Set (IterUlt M)} {ι : Type u}

theorem ground (l : #ι < selectorSize M) (T : ι → Set Ω) (h : ∀ i, T i ∈ M.U) :
    ∃ g, Ground g Set.univ ∧
      ∀ i, {z | ∀ a < z, ∀ b < z, g z a b ∈ T i} ∈ M.U := by
  haveI := infinite_base M
  have m : #(Ω × Ω) ≤ #Ω := by
    rw [mk_prod,Cardinal.lift_id]
    exact mul_le_of_le (aleph0_le_mk Ω) le_rfl le_rfl
  obtain ⟨f,u⟩ := PairSlots.ground M Filter.univ_mem
  obtain ⟨v,inc,t⟩ := strict_thinning m (fun p z => f z p.1 p.2) l T h
  let g (z a b : Ω) := v (f z a b)
  refine ⟨g,⟨fun _ _ => trivial,fun _ _ => ?_,fun a b c d q => inc (u.lex a b c d q)⟩,?_⟩
  · rename_i a b
    exact (u.high a b).trans_le inc.le_apply
  intro i
  refine M.diag (fun a => {z | ∀ b < z, g z a b ∈ T i}) (fun a =>
    M.diag (fun b => {z | g z a b ∈ T i}) (fun b => ?_))
  exact Filter.mem_of_superset
    (M.U.inter_mem (t (a,b) i) (M.U.inter_mem (M.tail a) (M.tail b)))
    fun _ r => r.1 (u.high r.2.1 r.2.2).le

theorem pull (l : #ι < selectorSize M) (T : ι → Set (ℕ → Ω)) (good : ∀ i, AE M (T i)) :
    ∃ g, ∀ i, AE M {t | fill g t ∈ T i} := by
  choose H B N V using fun i => large_box (good i)
  obtain ⟨g,u,k⟩ := ground l H B
  refine ⟨g,fun i => ?_⟩
  let W := H i ∩ ({z | ∀ a < z, ∀ b < z, g z a b ∈ H i} ∩ {z | ClosedAt g z})
  have z : W ∈ M.U := M.U.inter_mem (B i) (M.U.inter_mem (k i) (closed_mem M g))
  refine ⟨N i,prodMem_mono M ?_ (prodMem_inter M (prodMem_all_mem z (N i))
    (prodMem_strictMono M (N i)))⟩
  rintro a ⟨w,t⟩ x r
  have mem (j : ℕ) (q : j < N i) : x j ∈ W := by rw [r ⟨j,q⟩]; exact w _
  have v : PairSlots.Prefix g x (N i) := by
    refine ⟨fun j b => (mem j b).2.2,fun j k h q => ?_⟩
    rw [r ⟨j,h.trans q⟩,r ⟨k,q⟩]
    exact t (show (⟨j,h.trans q⟩ : Fin (N i)) < ⟨k,q⟩ from h)
  refine V i _ ?_ fun j k h q => v.strict u j k h ((Blocks.short P k).trans_lt q)
  intro j q
  have d : level j < N i := (Blocks.short P j).trans_lt q
  rcases decompose j with ⟨m,rfl⟩|⟨m,a,b,h,p,rfl⟩
  · rw [fill_base]
    rw [level_base] at d
    exact (mem _ d).1
  rw [level_tag h p] at d
  rw [fill_tag _ _ h p]
  exact (mem _ d).2.1 _ (v.lower d (h.lt.trans p)) _ (v.lower d p)

theorem signed (b : #H < selectorSize M) (l : #ι < selectorSize M)
    (T : ι → Set (ℕ → Ω)) (v : ∀ i, AE M (T i)) :
    ∃ g, ∃ f : I → I, DiagramOn H f ∧
      (∀ x, AE M {t | val (f x) t = val x (fill g t)}) ∧
      (∀ i, AE M {t | fill g t ∈ T i}) := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨g,w,h⟩ := signed_tests fill pull b l T v
  let f (x : I) := ofFn M (rep x).arity d (fun t => val x (fill g t))
  have eq (x) : AE M {t | val (f x) t = val x (fill g t)} :=
    val_ofFn d (fun _ _ r => val_congr x (supported g r))
  exact ⟨g,f,h f eq,eq,w⟩

theorem project (v : Reflect H) (b : #H < selectorSize M) : ∃ f : H → I, Copy H f := by
  have m := word_bound b
  let T (i : H × List ℕ) : Set (ℕ → Ω) :=
    let a := Blocks.read i.1.val i.2
    {t | val (shift M a a.strictMono i.1.val) t = val i.1.val (t ∘ a)}
  obtain ⟨g,F,d,e,Y⟩ := signed b m T (fun i => val_shift _ _)
  have read (x : H) {σ : ℕ → ℕ} (a : StrictMono σ) :
      AE M {t | val (F (shift M _ a x.val)) t = val x.val (fill g t ∘ σ)} := by
    let y := Blocks.read x.val (Blocks.word x.val σ)
    apply ((e _).inter (Y (x,Blocks.word x.val σ))).mono
    rintro t ⟨w,r⟩
    have q : val (shift M y y.strictMono x.val) (fill g t) =
        val x.val (fill g t ∘ y) := r
    rw [show shift M y y.strictMono x.val = shift M σ a x.val from Blocks.read_shift _ a] at q
    exact w.trans (q.trans (Blocks.word_agree _ (Blocks.read_spec x.val a) _))
  refine ⟨F ∘ Subtype.val,v,?_,?_,?_,?_⟩
  · intro φ x
    exact (d.formulas φ (Subtype.val ∘ x) (fun i _ => (x i).property)).symm.trans (v.incl φ x)
  · intro n x y
    exact (v.rows _ _ _).trans (d.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))
  · intro x
    apply (eq_iff_ae _ _).mpr
    exact (read x inc).mono fun t w => w.trans
      (congrArg (val x.val) (show fill g t ∘ P = t from funext (fill_base _ _)))
  intro q u x
  apply (eq_iff_ae _ _).mpr
  apply ((read x (lift_strict u)).inter ((ae_comp u (e x.val)).inter (val_shift u (F x.val)))).mono
  rintro t ⟨r,b,c⟩
  exact r.trans ((congrArg (val x.val) (fill_lift g t u)).trans (b.symm.trans c.symm))

theorem measured_domain {B : Set I} {c : Cardinal.{u}} (l : ℵ₀ ≤ c)
    (b : #B ≤ c) (m : c < selectorSize M) :
    ∃ (H A : Set I) (F : ℕ → I → I), B ⊆ H ∧ H ⊆ A ∧ #A ≤ c ∧
      Tower H A F ∧ Products.Measured A F := by
  obtain ⟨H,h,g,v⟩ := reflect_hull l b
  obtain ⟨f,r⟩ := project v (g.trans_lt m)
  exact ⟨H,Set.range f,_,h,r.cover,mk_range_le.trans g,r.tower,Products.measured r⟩

end Paired

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Paired.ground
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Paired.pull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Paired.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Paired.project
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Paired.measured_domain
