import LogicUnity.CrossRepo.BOPathProjectionClosure

/-!
# Strong normalization failure required by a crossing

Take any fixed bound below the stable supremum. Arbitrarily late
openings already contain a first M call whose output rank exceeds
that bound, while all those sources normalize below a fixed ceiling
when the original normalization is ranked.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open RawCompletionConfluence RawNormalizationReduction RawStablePrefixAccess
open Relation
variable {w : ℕ → Pat} {f : ℕ → O}

theorem high_exit (v : Valid P) (r : HasRankRaw P a) (l : x+ε₀ ≤ a) :
    ∃ R Q y,ReflTransGen BeforeM R P ∧ Raw.case R=.M ∧ M R=some Q ∧
      Valid R ∧ HasRankRaw R y ∧ Valid Q ∧ Stable Q ∧ HasRankRaw Q y ∧ x<y ∧ y<stableSup := by
  have d : ¬CoversExits P x := by
    intro h
    exact ((shadow_add v r h).trans_lt ((isNormal_add_right x).strictMono (shadow_lt v))).not_ge l
  unfold CoversExits at d
  push Not at d
  obtain ⟨Q,e,y,u,t⟩ := d
  have k := exit_stable v e
  have w := valid_path v (literal_exit e)
  obtain ⟨R,p,c,g⟩ := e
  have q : Reaches P R := p.mono fun _ _ h=>h.1
  exact ⟨R,Q,y,p,c,g,valid_path v q,.trans c g u,w,k,u,t,below_stable w k u⟩

theorem Crossing.late (c : Crossing P w f) (l : x<stableSup) (n : ℕ) :
    ∃ m≥n,∃ R Q y,ReflTransGen BeforeM R (w m) ∧ Raw.case R=.M ∧ M R=some Q ∧
      Valid R ∧ HasRankRaw R y ∧ Valid Q ∧ Stable Q ∧ HasRankRaw Q y ∧ x<y ∧ y<stableSup := by
  obtain ⟨m,i,t⟩ := c.tail (epsilon_room l) n
  exact ⟨m,i,high_exit (raw_call_valid c.valid (c.child m)) (c.ranks m) t.le⟩

theorem Crossing.loss (c : Crossing P w f) (r : HasRankRaw (canonical P) a)
    (l : x<stableSup) (n : ℕ) :
    ∃ m≥n,∃ R Q y z,ReflTransGen BeforeM R (w m) ∧ Raw.case R=.M ∧ M R=some Q ∧
      Valid R ∧ ¬Stable R ∧ HasRankRaw R y ∧ Valid Q ∧ Stable Q ∧ HasRankRaw Q y ∧
      Reaches (canonical P) (canonical R) ∧ HasRankRaw (canonical R) z ∧
      z≤a ∧ a+ε₀<y ∧ x<y ∧ y<stableSup := by
  have h := below_stable (canonical_valid c.valid) (canonical_stable c.valid) r
  obtain ⟨m,t,R,Q,y,u,k,g,v,b,d,j,e,floor,Y⟩ := c.late (max_lt (epsilon_room h) l) n
  have s : ReflTransGen BeforeM R P := u.tail ⟨⟨m,c.child m⟩,by rw [c.lim];decide⟩
  have p := canonical_before c.valid ⟨_,r⟩ s
  obtain ⟨z,L,Z⟩ := rank_below_reaches r p
  obtain ⟨q,q'⟩ := max_lt_iff.mp floor
  refine ⟨m,t,R,Q,y,z,u,k,g,v,?_,b,d,j,e,p,Z,L,q,q',Y⟩
  intro st
  have eq := stable_fixed st (canonical_path R)
  exact (le_self_add.trans_lt q).not_ge ((hasRankRaw_unique b (eq.symm ▸ Z)).trans_le L)

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.high_exit
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Crossing.late
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Crossing.loss
