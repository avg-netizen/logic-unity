import LogicUnity.CrossRepo.ConeWilkenCompareTransfer

namespace LogicUnity.CrossRepo.ConeWilkenCompare
open Ordinal Wilken2021 ConeBuchholzNCardinal
open O6Gain2 (E ep plus pow)
open ConeDownUniformLower (psiN_mono)
open ConeDownJointStack (nestN nestN_of_lt nestN_of_ge nestN_bounds)
open DotBuchholzWilken (sumL Desc Principal Heads merge merge_desc merge_sum merge_mem
  parts_injective parts_ex head_le_sumL sumL_lt_of)
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {N i j k n m : ℕ} {a b d x y : O}
variable {F G : Frame}
variable {p q : Letter} {xs ys : List Letter}

/-!
# Independence of the finite Wilken thresholds

Every smaller source is a term, hence has a matching target. Comparison
therefore forces the source to be exactly the same ordinal on the two
ladders below their respective first cardinals.
-/

theorem Word.reflects (vx : Word F N n xs) (vy : Word F N m ys)
    (h : target xs < target ys) : source xs < source ys := by
  rcases lt_trichotomy (source xs) (source ys) with l|l|l
  · exact l
  · exact (h.ne (congrArg target (vx.unique vy l))).elim
  · exact (lt_asymm h (vy.compare vx l)).elim

theorem Word.source_le (vx : Word F N n xs) (vy : Word G N m ys)
    (hN : 0 < N) (low : source xs < F.Ω 1) (e : target xs = target ys) :
    source xs ≤ source ys := by
  induction x : source xs using WellFoundedLT.induction generalizing xs ys n m with
  | ind a ih =>
    apply le_of_forall_lt
    intro b hb
    have t := (T_iff_lt_thetaSup F.ladder hN low).mp vx.in_T
    have ba := hb.trans_eq x.symm
    have h := (T_iff_lt_thetaSup F.ladder hN (ba.trans low)).mpr (ba.trans t)
    obtain ⟨k, us, vu, q⟩ := represented hN h
    obtain ⟨vs, vv, eq⟩ := vu.transfer G
    have small := q.trans_lt ba
    have u := ih b hb vu vv (small.trans low) eq.image q
    have v := vu.compare vx small
    rw [eq.image, e] at v
    exact u.trans_lt (vv.reflects vy v)

theorem Agreement.source_eq (e : Agreement F G xs ys) (vx : Word F N n xs) (vy : Word G N m ys)
    (hN : 0 < N) (low : source xs < F.Ω 1) : source xs = source ys :=
  (vx.source_le vy hN low e.image).antisymm (vy.source_le vx hN (e.bound 0 low) e.image.symm)

theorem threshold_mono (F G : Frame) (hN : 0 < N) :
    thetaSup F.Ω N 0 ≤ thetaSup G.Ω N 0 := by
  apply le_of_forall_lt
  intro x hx
  have low := hx.trans (thetaSup_lt F.ladder hN)
  have h := (T_iff_lt_thetaSup F.ladder hN low).mpr hx
  obtain ⟨n, xs, vx, rfl⟩ := represented hN h
  obtain ⟨ys, vy, e⟩ := vx.transfer G
  rw [e.source_eq vx vy hN low]
  exact (T_iff_lt_thetaSup G.ladder hN (e.bound 0 low)).mp vy.in_T

theorem thetaSup_independent {Ω Λ : ℕ → O} (L : Ladder Ω) (M : Ladder Λ)
    (z : Ω 0 = 1) (w : Λ 0 = 1) (N : ℕ) : thetaSup Ω N 0 = thetaSup Λ N 0 := by
  cases N with
  | zero =>
    unfold thetaSup
    congr 1
    funext k
    rw [bigTheta_top (by omega), bigTheta_top (by omega)]
    have t (Ω : ℕ → O) : theta Ω 0 0 = fun _ => 0 := by rw [theta]; simp
    rw [t, t]
  | succ N =>
    exact (threshold_mono ⟨Ω, L, z⟩ ⟨Λ, M, w⟩ (Nat.zero_lt_succ N)).antisymm
      (threshold_mono ⟨Λ, M, w⟩ ⟨Ω, L, z⟩ (Nat.zero_lt_succ N))

/-- The lowest collapse also agrees for every argument in the
countable segment of the finite system. -/
theorem collapse_agrees (F G : Frame) (hN : 0 < N) (h : x < thetaSup F.Ω N 0) :
    theta F.Ω N 0 x = theta G.Ω N 0 x := by
  have low := h.trans (thetaSup_lt F.ladder hN)
  obtain ⟨n, xs, vx, rfl⟩ := represented hN ((T_iff_lt_thetaSup F.ladder hN low).mpr h)
  obtain ⟨ys, vy, e⟩ := vx.transfer G
  let p := collapse F N 0 xs
  let q := collapse G N 0 ys
  have vp : Word F N (n+1) [p] := by
    refine ⟨by simp, fun r hr => ?_⟩
    rw [List.mem_singleton.mp hr]
    exact ⟨0, xs, hN, vx, low.trans (F.ladder.lt_succ _), rfl⟩
  have vq : Word G N (n+1) [q] := by
    refine ⟨by simp, fun r hr => ?_⟩
    rw [List.mem_singleton.mp hr]
    exact ⟨0, ys, hN, vy, (e.bound 0 low).trans (G.ladder.lt_succ _), rfl⟩
  have l : source [p] < F.Ω 1 := by
    rw [source_cons, source_nil, add_zero]
    exact vx.collapses hN
  have r : source [q] < G.Ω 1 := by
    rw [source_cons, source_nil, add_zero]
    exact vy.collapses hN
  have d : target [p] = target [q] := by
    rw [target_cons, target_cons, (e.collapse vy hN).image]
  have s := (vp.source_le vq hN l d).antisymm (vq.source_le vp hN r d.symm)
  rw [source_cons, source_cons, source_nil, add_zero, add_zero] at s
  exact s.trans (congrArg _ (e.source_eq vx vy hN low).symm)

theorem theta_independent {Ω Λ : ℕ → O} (L : Ladder Ω) (M : Ladder Λ)
    (z : Ω 0 = 1) (w : Λ 0 = 1) (hN : 0 < N) (h : x < thetaSup Ω N 0) :
    theta Ω N 0 x = theta Λ N 0 x :=
  collapse_agrees ⟨Ω, L, z⟩ ⟨Λ, M, w⟩ hN h

end LogicUnity.CrossRepo.ConeWilkenCompare

#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Word.source_le
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.Agreement.source_eq
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.thetaSup_independent
#print axioms LogicUnity.CrossRepo.ConeWilkenCompare.theta_independent

