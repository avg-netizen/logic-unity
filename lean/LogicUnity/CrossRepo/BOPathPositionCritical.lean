import LogicUnity.CrossRepo.BOPathPositionAbsorption

/-!
# Common limit argument for a moving position

For a decreasing family L the normal function x ↦ L(x)(0) has as
fixed points the ordinals x in the range of their own section.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

variable {T : ℕ → Pat} {F G : O → O}

open Order (IsNormal)

open FiniteArityVeblen (Sec sec_zero sec_props range_sec)
open LogicUnity.Lanes.AstraA6 (higherDerivative higherDerivative_step rangeHierarchy
  rangeHierarchy_zero rangeHierarchy_succ rangeHierarchy_limit rangeHierarchy_stages
  rangeHierarchy_diag_normal finiteVeblen_eq_rangeHierarchy)
variable {z : O} {rnk : ℕ}

open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef diag_normal mem_range_sec sec_fix
  base_fix_of_sec range_sec_mono range_sec_base diag_eq_self_iff)
open TransfiniteVeblenCodeFinite (fin_sec_eq fixAll_succ_iff)
variable {π ρ σ : O} {A B : ℕ → ℕ → Pat}

namespace Decreasing

variable {L : O → O → O}
noncomputable def initial (L : O → O → O) (π : O) := L π 0
noncomputable def ascend (L : O → O → O) (x : O) := nextOf (L x) x

theorem initial_normal (s : Decreasing L) (p : ∀ x,0<L x 0) : IsNormal (initial L) := by
  have m : StrictMono (initial L) := by
    intro a b l
    exact ((s.normal a).strictMono (p b)).trans_eq (s.lower l 0)
  refine Order.isNormal_iff.mpr ⟨m,?_⟩
  intro b l y h
  haveI : Nonempty (Set.Iio b) := ⟨⟨0,l.bot_lt⟩⟩
  let g (i : Set.Iio b) := initial L i.1
  have f (a : O) (t : a<b) : L a (⨆ i,g i)=⨆ i,g i := by
    have v := s.normal a
    refine le_antisymm ?_ v.strictMono.le_apply
    rw [v.map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun i=>?_
    let j : Set.Iio b := ⟨max a i.1+1,l.add_one_lt (max_lt t i.2)⟩
    have u : a<j.1 := (le_max_left _ _).trans_lt (lt_add_one _)
    have w : i.1<j.1 := (le_max_right _ _).trans_lt (lt_add_one _)
    exact ((v.monotone (m w).le).trans_eq (s.lower u 0)).trans (Ordinal.le_iSup g j)
  obtain ⟨i,w⟩ := s.closed l f
  exact ((s.normal b).monotone (zero_le (a:=i))).trans
    (w.le.trans (Ordinal.iSup_le fun j=>h _ j.2))

theorem initial_mem (s : Decreasing L) (p : ∀ x,0<L x 0) :
    initial L x=x ↔ x ∈ Set.range (L x) := by
  refine ⟨fun h=>⟨0,h⟩,?_⟩
  rintro ⟨i,w⟩
  exact le_antisymm (((s.normal x).monotone zero_le).trans_eq w)
    (s.initial_normal p).strictMono.le_apply

theorem ascend_eps (s : Decreasing L) (e : ∀ x,EpsilonRange (L x)) : EpsilonRange (ascend L) := by
  intro x
  obtain ⟨i,w⟩ := (next_spec (s.normal x) x).1.2
  unfold ascend
  rw [←w]
  exact e _ _

theorem ascend_sup (s : Decreasing L) (e : ∀ x,EpsilonRange (L x)) (z : O) :
    (⨆ n : ℕ,(ascend L)^[2^(n+1)] z)=nextOf (deriv (initial L)) z := by
  refine next_orbit (s.initial_normal (fun x=>(e x).pos 0))
    (fun x=>(next_spec (s.normal x) x).1.1) ?_ ?_ z
  · intro x
    obtain ⟨i,w⟩ := (next_spec (s.normal x) x).1.2
    exact ((s.normal x).monotone zero_le).trans_eq w
  intro x y l h
  have r : (ω:O)^y=y := by
    have u : (ω:O)^initial L y=initial L y := e _ _
    rwa [h] at u
  have t := s.normal x
  have f := s.lower l 0
  change L y 0=y at h
  rw [h] at f
  exact ((next_spec t x).2 ⟨(lt_add_one x).trans_le t.strictMono.le_apply,_,rfl⟩).trans_lt
    ((t.strictMono ((eps_limit r).add_one_lt l)).trans_eq f)

end Decreasing

end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Decreasing.initial_normal
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Decreasing.initial_mem
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Decreasing.ascend_eps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Decreasing.ascend_sup
