import LogicUnity.CrossRepo.BOPathAboveAction

/-!
# Turning a uniform multiplier into the next parameter

Closing a full suffix under a pointer takes β to β^ω. In the
exponent coordinate this is exactly right multiplication by ω.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


variable {A : family} {f : O → O} {c d : ℕ}

theorem Scheme.raise (t : Scheme c A f) (h : A D a) (v : Over A D Q x) :
    Over A D (push Q (point D)) (x*ω) := by
  obtain ⟨z,U,rfl,u,r⟩ := v
  refine ⟨mul_pos z omega0_pos,U++[nodeRow (point D) (point (D++U))],
    (List.append_assoc ..),by simp,?_⟩
  intro P b d p e
  have s := t.high.trans (t.level h).le
  have m : 1 < (ω:O)^x := one_lt_opow.mpr ⟨one_lt_omega0,z.ne'⟩
  rw [lift_push s s e,show sh (point D) d (point D)=point P by
    simp [sh,e],opow_mul,← dyadic m]
  exact t.close (r p e) (t.level p) (by simpa using u)
    (fun i => r.finite p e (2^(i+1)))

theorem Over.mid (v : Over A D (P++U) x) (l : point D < point P) :
    ∃ V, P = D++V := by
  have b : D <+: P++U := by
    obtain ⟨_,V,g,_⟩ := v
    exact ⟨V,g.symm⟩
  have e : D.length ≤ P.length := by
    simp [point] at l
    omega
  obtain ⟨V,f⟩ := List.prefix_of_prefix_length_le b (List.prefix_append P U) e
  exact ⟨V,f.symm⟩


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.Scheme.raise
#print axioms LogicUnity.CrossRepo.BOPath.Above.Over.mid
