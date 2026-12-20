import LogicUnity.CrossRepo.RealizeTapePointwiseReturns
import LogicUnity.CrossRepo.RealizeOrbitSeparation
import LogicUnity.CrossRepo.RealizeLimitJumps

/-!
# A descent producing a cheaper extension

The endpoint of a chain with a fixed start can be passed by a
triple at that start. The last address is bounded by the action
of the supplied word at the endpoint. The descent uses only the
table at the endpoint, even if the final address is much larger.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open AppFiniteCriticalAction RealizeRowSolver RealizeFiniteOrbits
open AppSingleLevelQiEvaluator (finite_gap)

variable {c x y z i j n N : ℕ} {f g : LTerm}

theorem Returns.reduce (h : Returns y c) (f : LTerm) (b : y < N)
    (d : sigN N f < y) (a : actN N f c = c) (v : actN N f y < N) :
    ∃ z t, y ≤ z ∧ z < t ∧ t ≤ actN N f y ∧ Triple c z t := by
  obtain ⟨i,j,l,e,u,s,r,p⟩ := h.cross b d (a.trans_lt h.lt)
  obtain ⟨g,gc,gx,gy⟩ := (triple_iff (e.trans (u.trans b)) (u.trans b) b).mp p
  have lt := actN_strict_active u ((actN_mono N f u.le).trans_lt v)
  have ge := a.symm.trans_le (actN_mono N f l)
  rcases ge.eq_or_lt with q|q
  · exact ⟨_,_,r,lt,le_rfl,by rw [q]; exact p.transport e u b v⟩
  have t : actN N (.dot f g) y ≤ actN N f y := by
    have k := actN_mono N (.dot f g) r
    rwa [actN_app,gy] at k
  have m : sigN N (.dot f g) = actN N f i := by rw [sigN_app,gc]
  obtain ⟨w,z,k,o,q',r'⟩ := h.reduce (.dot f g) b (m.trans_lt s)
    (actN_fix (q.trans_eq m.symm)) (t.trans_lt v)
  exact ⟨w,z,k,o,q'.trans t,r'⟩
termination_by 2^y - evalL y f
decreasing_by
  apply active_application_depth
  exact mt (sigN_zero f b.le).mp d.not_ge

def pairWord (x y : ℕ) := shiftWord (2^y - 2^x - 1)

/-- A dyadic jump at the target level, without a totality premise. -/
theorem pair_actions (l : x < y) (b : y < N) :
    sigN N (pairWord x y) = x ∧ actN N (pairWord x y) x = y := by
  let a := 2^y - 2^x
  have p : (2:ℕ)^x < 2^y := Nat.pow_lt_pow_right (by decide) l
  have ap : 0 < a := Nat.sub_pos_of_lt p
  have h : a + 2^x = 2^y := Nat.sub_add_cancel p.le
  let w := shiftWord (a-1)
  have an : a ≤ 2^N := (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) b.le)
  have t : evalL N w = a := numeral_at ap an
  have lo : x ≤ sigN N w := (sigN_at_table w (l.trans b).le).mpr (by
    rw [t]
    exact Nat.dvd_sub (pow_dvd_pow 2 l.le) (dvd_refl _))
  have up : ¬ x+1 ≤ sigN N w := by
    rw [sigN_at_table w (l.trans b),t]
    intro r
    have u : 2^(x+1) ∣ 2^x := (Nat.dvd_add_iff_right r).mpr
      (h ▸ pow_dvd_pow 2 l)
    exact Nat.not_dvd_of_pos_of_lt (Nat.two_pow_pos _) (Nat.pow_lt_pow_right (by decide)
      (Nat.lt_succ_self _)) u
  change sigN N w = x ∧ actN N w x = y
  refine ⟨by omega,?_⟩
  have e : actN (y+1) w x = y := by
    apply power_image (by omega) (by omega)
    have g := Nat.pow_lt_pow_right (a:=2) (by decide) (Nat.lt_succ_self y)
    rw [show evalL (y+1) w = a from numeral_at ap ((Nat.sub_le _ _).trans g.le)]
    exact (RealizeLaverLimit.lower_half_run ap h (Nat.two_pow_pos _) le_rfl).trans h
  rw [actN_project b] at e
  omega

theorem finite_pair (l : x < y) (b : y < N) :
    ∃ w, sigN N w = x ∧ actN N w x = y := ⟨_,pair_actions l b⟩

theorem Triple.raise (t : Triple c x y) (cx : c < x) (xy : x < y) (yz : y ≤ z) :
    Triple c x z := by
  rcases yz.eq_or_lt with rfl|d
  · exact t
  obtain ⟨w,e,g⟩ := finite_pair d (Nat.lt_succ_self z)
  have a := t.transport cx xy (Nat.lt_succ_of_le d.le) (g.trans_lt (Nat.lt_succ_self z))
  rwa [actN_fix ((cx.trans xy).trans_eq e.symm),actN_fix (xy.trans_eq e.symm),g] at a

theorem generator_small (b : 9 ≤ N) :
    sigN N .gen = 0 ∧ actN N .gen 0 = 1 ∧ actN N .gen 1 = 2 ∧
      actN N .gen 2 = 4 ∧ actN N .gen 3 = 8 := by
  obtain ⟨a,p,q,r,_⟩ := RealizeOrbitSeparation.generator_actions
  have s : actN 9 .gen 3 = 8 := power_image (by decide) (by decide)
    RealizeTableNine.intermediate.2.1
  rw [sigN_project b] at a
  rw [actN_project b] at p q r s
  omega

theorem gen_triple : Triple 1 2 4 := by
  obtain ⟨a,b,c,d,_⟩ := generator_small (le_refl 9)
  refine (triple_iff (N:=9) (by decide) (by decide) (by decide)).mpr
    ⟨.dot .gen .gen,by rw [sigN_app,a,b],?_,?_⟩
  · have i := actN_app 9 .gen .gen 0
    rwa [b,c] at i
  · have i := actN_app 9 .gen .gen 1
    rwa [c,d] at i

theorem returns_four : Returns 4 1 :=
  .step (show 1 < 2 by decide) gen_triple (returns_pow 1).upper

theorem Triple.square (t : Triple 1 4 16) : Triple 4 8 16 := by
  obtain ⟨w,c,a,b⟩ := (triple_iff (N:=17) (by decide) (by decide) (by decide)).mp t
  have f : actN 17 w 0 = 0 := actN_fix (by rw [c];decide)
  have p := gen_triple.transport (by decide) (by decide) (by decide) (b.trans_lt (by decide))
  have q := (jump_pow 0).transport (by decide) (by decide) (by decide)
    ((actN_mono 17 w (by decide : 2^1 ≤ 4)).trans_lt (b.trans_lt (by decide)))
  have r := (jump_pow 1).transport (by decide) (by decide) (by decide) (b.trans_lt (by decide))
  change Triple (actN 17 w 0) (actN 17 w 1) (actN 17 w 2) at q
  change Triple (actN 17 w 0) (actN 17 w 2) (actN 17 w 4) at r
  rw [f,a] at q
  rw [f,b] at r
  have s := RealizeTapeGaps.triple (show 0 < 4 by decide) q
  have u := RealizeTapeGaps.triple (show 0 < actN 17 w 2 by omega) r
  rw [a,b,show actN 17 w 2 = 8 by omega] at p
  exact p

theorem returns_sixteen (p : Triple 1 4 16) : Returns 16 1 :=
  .step (show 1 < 4 by decide) p (.step (show 4 < 8 by decide) p.square (returns_pow 3).upper)

/-- Every proposed last triple through 8 can be beaten by going
through a point at least 16. Both use the same start 1. -/
theorem cheaper (p : Triple 1 4 16) (a : Triple 1 8 z) (b : 8 < z) :
    ∃ x y, 16 ≤ x ∧ x < y ∧ y < z ∧ Triple 1 x y := by
  let N := z+1
  obtain ⟨u,c,v,t⟩ := (triple_iff (N:=N) (by unfold N;omega)
    (by unfold N;omega) (Nat.lt_succ_self z)).mp a
  have zn : z < N := Nat.lt_succ_self z
  have f : actN N u 0 = 0 := actN_fix (by rw [c];decide)
  obtain ⟨_,j₀,j₁,_,j₃⟩ := generator_small (show 9 ≤ N by omega)
  let F := u.dot .gen
  have s : actN N F 0 = 8 := by
    have h := actN_app N u .gen 0
    rwa [f,j₀,v] at h
  have r : actN N F 8 = actN N u 2 := by
    have h := actN_app N u .gen 1
    rwa [v,j₁] at h
  have o : actN N F (actN N u 3) = z := by
    have h := actN_app N u .gen 3
    rwa [j₃,t] at h
  have ub : actN N u 2 < N := (actN_mono N u (by decide : 2 ≤ 8)).trans_lt (t.trans_lt zn)
  have k : 16 ≤ actN N F 8 := by
    have d := finite_gap F (by decide : 0 ≤ 8) (r.trans_lt ub)
    omega
  have l : 16 < actN N u 3 := (k.trans_eq r).trans_lt (actN_strict_active (by decide) ub)
  have q : actN N F 16 < z := (actN_strict_active l
    ((actN_mono N F l.le).trans_lt (o.trans_lt zn))).trans_eq o
  have mn := k.trans_lt (r.trans_lt ub)
  obtain ⟨g,a,_,d⟩ := (triple_iff (N:=N) (by omega) (by omega) mn).mp (jump_pow 3)
  change actN N g 8 = 16 at d
  have fc : sigN N (.dot F g) = 8 := by rw [sigN_app,a,s]
  have ft : actN N (.dot F g) 16 ≤ actN N F 16 :=
    (actN_mono N (.dot F g) k).trans_eq (by rw [actN_app,d])
  obtain ⟨x,y,u₀,u₁,u₂,h⟩ := (returns_sixteen p).reduce (.dot F g) mn
    (by rw [fc];decide) (actN_fix (by rw [fc];decide)) (ft.trans_lt (q.trans zn))
  exact ⟨x,y,u₀,u₁,u₂.trans_lt (ft.trans_lt q),h⟩

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Returns.reduce
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.finite_pair
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.cheaper

