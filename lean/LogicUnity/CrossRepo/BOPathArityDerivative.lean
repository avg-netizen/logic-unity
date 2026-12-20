import LogicUnity.CrossRepo.BOPathArityNext

/-!
# A derivative also admits arbitrary epsilon starting points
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


theorem epsilon_jump : Jumps epsStep (fun x=>ε_ x) := by
  refine ⟨base_step.toSegment,base_step.normal,eps_range,?_⟩
  intro U z h e l
  obtain ⟨x,w⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr e
  have p : ε_ x=z := (epsilon_eq_deriv _).trans w
  rw [←p] at h ⊢
  rw [next_at base_step.normal]
  exact base_step.step h l

theorem Jumps.above (s : Jumps T F) (z : O) (r : (ω:O)^z=z) :
    ∃ G, Launch T G z ∧ EpsilonRange G ∧ Tail F G z := by
  have p := next_spec s.normal z
  obtain ⟨a,w⟩ := p.1.2
  let G (x : O) := F (a+x)
  have g : G 0=nextOf F z := by simpa [G] using w
  have u : IsNormal G := s.normal.comp (isNormal_add_right a)
  have q := s.advances
  refine ⟨G,⟨⟨s.toSegment,u,?_⟩,p.1.1.trans_eq g.symm,?_⟩,fun _=>s.eps _,?_⟩
  · intro U b h l
    unfold G at *
    rw [←add_assoc]
    exact q.step h l
  · intro U h l
    rw [g]
    exact s.step h r l
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(p.1.1.trans_eq g.symm).trans_le (u.monotone zero_le),_,rfl⟩
  rintro ⟨l,x,rfl⟩
  have d := s.normal.strictMono.le_iff_le.mp (w.trans_le (p.2 ⟨l,_,rfl⟩))
  exact ⟨x-a,by unfold G;rw [Ordinal.add_sub_cancel_of_le d]⟩

theorem Jumps.derivative (s : Jumps T F) : Jumps (upgrade T) (deriv F) := by
  refine ⟨s.toSegment.feed.cap,isNormal_deriv _,s.eps.derive s.normal,?_⟩
  intro U z h e l
  obtain ⟨G,v,q,t⟩ := s.above z e
  have r : Tail (deriv F) (deriv G) z := by
    intro x
    rw [mem_range_deriv v.normal,mem_range_deriv s.normal]
    exact t.fixed s.normal v.normal s.eps
  rw [next_tail (isNormal_deriv _) (isNormal_deriv _) r]
  exact (v.derivative q e).enter h l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.epsilon_jump
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.above
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Jumps.derivative
