import LogicUnity.CrossRepo.RealizeOrbitTapes
import LogicUnity.CrossRepo.AppSingleLevelQiEvaluator

/-!
# Doubling inequalities for unlabelled raw rows

No common witness across rows is needed. The last two images of a
four-point orbit are also successive images of the same critical point
under a new word, obtained by applying a self-application.
-/

namespace LogicUnity.CrossRepo.RealizeTapeGaps

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver
open RealizeFiniteOrbits RealizeTapeRecognition
open AppSingleLevelQiEvaluator (finite_gap)

variable {c x y z : ℕ}

theorem doubles {N : ℕ} (w : LTerm) (a : actN N w c = x) (b : actN N w x = y)
    (cx : c ≤ x) (yn : y < N) : 2*x ≤ c+y := by
  have h := finite_gap w cx (b ▸ yn)
  rw [a,b] at h
  omega

theorem triple (cx : c < x) (w : (witness [c,x,y] 1).isSome = true) : 2*x ≤ c+y := by
  let N := c+x+y+1
  have a : ∀ i ∈ [c,x,y], i < N := by simp [N];omega
  obtain ⟨u,_,r⟩ := (witness_at a _).mp w
  exact doubles u (r 0 (by simp)) (r 1 (by simp)) cx.le (by unfold N;omega)

theorem skip_word {N : ℕ} {u : LTerm} (cu : sigN N u = c) (cx : c < x)
    (a : actN N u c = x) (b : actN N u x = y) (d : actN N u y = z) :
    let v := LTerm.dot (.dot u u) u
    sigN N v = c ∧ actN N v c = y ∧ actN N v y = z := by
  let p := LTerm.dot u u
  have sc : sigN N p = x := by unfold p;rw [sigN_app,cu,a]
  have f : actN N p c = c := actN_fix (by rw [sc];exact cx)
  have g : actN N p x = y := by
    have h := actN_app N u u c
    rwa [a,b] at h
  have t : actN N p y = z := by
    have h := actN_app N u u x
    rwa [b,d] at h
  have i := actN_app N p u c
  have j := actN_app N p u x
  rw [f,a,g] at i
  rw [g,b,t] at j
  exact ⟨by rw [sigN_app,cu];exact f,i,j⟩

theorem four (cx : c < x) (xy : x < y)
    (w : (witness [c,x,y,z] 1).isSome = true) : 2*x ≤ c+y ∧ 2*y ≤ c+z := by
  let N := c+x+y+z+1
  have a : ∀ i ∈ [c,x,y,z], i < N := by simp [N];omega
  obtain ⟨u,⟨_,s⟩,r⟩ := (witness_at a _).mp w
  have h : actN N u c = x := r 0 (by simp)
  have g : actN N u x = y := r 1 (by simp)
  have t : actN N u y = z := r 2 (by simp)
  obtain ⟨_,b,d⟩ := skip_word s cx h g t
  exact ⟨doubles u h g cx.le (by unfold N;omega),
    doubles _ b d (cx.trans xy).le (by unfold N;omega)⟩

end LogicUnity.CrossRepo.RealizeTapeGaps

#print axioms LogicUnity.CrossRepo.RealizeTapeGaps.triple
#print axioms LogicUnity.CrossRepo.RealizeTapeGaps.skip_word
#print axioms LogicUnity.CrossRepo.RealizeTapeGaps.four
