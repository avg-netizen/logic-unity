import LogicUnity.CrossRepo.RealizeTableNine
import LogicUnity.CrossRepo.RealizeTapeGaps

/-!
# A valid tape whose least chart cannot lie on one critical orbit

The base uses the generator. The new row [0,3,4] uses the fifteenth
left power. Doubling at each link forces the minimum and uniqueness
at the minimum top. The obstruction to using one word holds for every
chart below level nine and does not assume F-total.
-/

namespace LogicUnity.CrossRepo.RealizeOrbitSeparation

open Proofs.III25 LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppDyadicCritical AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver
open RealizeFiniteOrbits RealizeTapeRecognition RealizeOrbitTapes OmegaLinedSeeds
open RealizeTapeMinimum (last)

def tape : Pat := base ++ [([0,3,4],1)]

def pins : List ℕ := [0,1,2,4,8]

theorem valid : Valid tape := valid_iff_syntax.mpr (by decide)

private theorem val_at {a : LTerm} {n : ℕ} (lt : n < 9)
    (d : 2^n ∣ evalL 9 a) (e : ¬2^(n+1) ∣ evalL 9 a) :
    sigN 9 a = n := by
  have l := (sigN_at_table a lt.le).2 d
  have u := mt (sigN_at_table a lt).1 e
  omega

private theorem act_at {a : LTerm} {x n i v : ℕ} (lt : n < 9)
    (r : evalL 9 a = x) (b : i ≤ 9) (cell : value 512 x (2^i) = v)
    (d : 2^n ∣ v) (e : ¬2^(n+1) ∣ v) : actN 9 a i = n := by
  have m : evalL 9 (.dot a (dyadic i)) = v := by
    change value 512 (evalL 9 a) (evalL 9 (dyadic i)) = v
    rw [r,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos _)
      (Nat.pow_le_pow_right (by decide) b),cell]
  apply val_at lt <;> rwa [m]

theorem generator_actions :
    sigN 9 .gen = 0 ∧ actN 9 .gen 0 = 1 ∧ actN 9 .gen 1 = 2 ∧
      actN 9 .gen 2 = 4 ∧ actN 9 .gen 4 = 9 := by
  obtain ⟨a,b,c,d⟩ := RealizeTableNine.generator
  refine ⟨val_at (by decide) (by decide) (by decide),?_,?_,?_,?_⟩
  · exact act_at (x:=1) (by decide) rfl (by decide) a (by decide) (by decide)
  · exact act_at (x:=1) (by decide) rfl (by decide) b (by decide) (by decide)
  · exact act_at (x:=1) (by decide) rfl (by decide) c (by decide) (by decide)
  · apply le_antisymm (sigN_le _ _) ((sigN_zero _ le_rfl).mp ?_)
    change value 512 1 (evalL 9 (dyadic 4)) = 512
    rw [dyadic_eval]
    exact d

theorem fifteen_actions :
    sigN 9 (shiftWord 14) = 0 ∧ actN 9 (shiftWord 14) 0 = 4 ∧
      actN 9 (shiftWord 14) 4 = 8 := by
  have e : evalL 9 (shiftWord 14) = 15 := by rw [shiftWord_eval];rfl
  obtain ⟨a,b⟩ := RealizeTableNine.fifteen
  refine ⟨val_at (by decide) (by rw [e];decide) (by rw [e];decide),?_,?_⟩
  · exact act_at (by decide) e (by decide) a (by decide) (by decide)
  · exact act_at (by decide) e (by decide) b (by decide) (by decide)

theorem admitted : Admitted tape pins := by
  obtain ⟨a,b,c,d,_⟩ := generator_actions
  obtain ⟨e,f,g⟩ := fifteen_actions
  refine ⟨valid,rfl,by decide,?_⟩
  intro r m
  simp [tape,base] at m
  rcases m with rfl|rfl|rfl
  · change (witness [0,1,2] 1).isSome = true
    refine (witness_at (N:=9) (by decide) _).mpr ⟨.gen,⟨by decide,a⟩,?_⟩
    intro i l
    have : i = 0 ∨ i = 1 := by simp at l;omega
    rcases this with rfl|rfl
    · exact b
    · exact c
  · change (witness [0,1,2,4] 1).isSome = true
    refine (witness_at (N:=9) (by decide) _).mpr ⟨.gen,⟨by decide,a⟩,?_⟩
    intro i l
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at l;omega
    rcases this with rfl|rfl|rfl
    · exact b
    · exact c
    · exact d
  · change (witness [0,4,8] 1).isSome = true
    refine (witness_at (N:=9) (by decide) _).mpr ⟨shiftWord 14,⟨by decide,e⟩,?_⟩
    intro i l
    have : i = 0 ∨ i = 1 := by simp at l;omega
    rcases this with rfl|rfl
    · exact f
    · exact g

theorem fourth_hidden : evalL 9 (uL 4) = 2^9 := by
  obtain ⟨a,b,c,d,e⟩ := generator_actions
  apply (sigN_zero _ le_rfl).mpr
  rw [uL_finite_succ 9 3,uL_finite_succ 9 2,uL_finite_succ 9 1,uL_finite_succ 9 0]
  change sigN 9 (uL 0) = 0 at a
  rw [a,b,c,d,e]

theorem no_orbit {ys : List ℕ} (b : ∀ i ∈ ys, i < 9) : ¬ OrbitTape tape ys :=
  fun h => (visible_valid valid 9).mpr ⟨ys,h,b⟩ fourth_hidden

theorem separated : Admitted tape pins ∧ ¬ OrbitTape tape pins :=
  ⟨admitted,no_orbit (by decide)⟩


theorem bounds {c x y z t : ℕ} (h : Admitted tape [c,x,y,z,t]) :
    c < x ∧ 2*x ≤ c+y ∧ 2*y ≤ c+z ∧ 2*z ≤ c+t := by
  have o := h.sorted
  simp at o
  have u : (witness [c,x,y,z] 1).isSome = true :=
    h.rows ([0,1,2,3],1) (by decide)
  have v : (witness [c,z,t] 1).isSome = true :=
    h.rows ([0,3,4],1) (by decide)
  have a := RealizeTapeGaps.four (by omega) (by omega) u
  exact ⟨by omega,a.1,a.2,RealizeTapeGaps.triple (by omega) v⟩

theorem least {ys : List ℕ} (h : Admitted tape ys) :
    List.Forall₂ (· ≤ ·) pins ys ∧ 8 ≤ last ys ∧ (last ys = 8 → ys = pins) := by
  have len : ys.length = 5 := h.length
  rcases ys with _|⟨c,_|⟨x,_|⟨y,_|⟨z,_|⟨t,_|⟨q,qs⟩⟩⟩⟩⟩⟩ <;> simp at len
  obtain ⟨a,b,d,e⟩ := bounds h
  change _ ∧ 8 ≤ t ∧ (t = 8 → [c,x,y,z,t] = pins)
  refine ⟨.cons (Nat.zero_le _) (.cons (by omega) (.cons (by omega)
    (.cons (by omega) (.cons (by omega) .nil)))),by omega,?_⟩
  intro l
  have hc : c = 0 := by omega
  have hx : x = 1 := by omega
  have hy : y = 2 := by omega
  have hz : z = 4 := by omega
  rw [hc,hx,hy,hz,l]
  rfl

theorem selected {n : ℕ} (e : RealizeTapeMinimum.pool tape n ≠ []) :
    RealizeTapeMinimum.select tape n e = pins := by
  have h := (RealizeTapeMinimum.selected e).1
  have b := RealizeTapeMinimum.last_le h admitted (RealizeTapeMinimum.global e admitted)
  exact (least h).2.2 (le_antisymm b (least h).2.1)

theorem below_initial (H : Leveled) : last pins < cap H tape := by
  rw [cap_spec]
  exact (show last pins < 9 by decide).trans_le ((sig_zero H (uL 4) 9).mp fourth_hidden)

end LogicUnity.CrossRepo.RealizeOrbitSeparation

#print axioms LogicUnity.CrossRepo.RealizeOrbitSeparation.separated
#print axioms LogicUnity.CrossRepo.RealizeOrbitSeparation.no_orbit
#print axioms LogicUnity.CrossRepo.RealizeOrbitSeparation.least
#print axioms LogicUnity.CrossRepo.RealizeOrbitSeparation.selected
#print axioms LogicUnity.CrossRepo.RealizeOrbitSeparation.below_initial
