import LogicUnity.CrossRepo.HeightWilkenTraceTransfer
import LogicUnity.CrossRepo.ConeWilkenCompareBound

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal
open ConeBuchholzNCardinal hiding O
open O6Gain2 (E ep plus pow)
open ConeDownUniformLower (psiN_mono)
open DotBuchholzWilken (Principal)

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

open ConeWilkenCompare (stage stage_E below_stage)
open ConeDownJointStack (nestN nestN_of_lt nestN_lt_of_hull)

/-!
# Every placement label fits below the finite stack

At an occurrence of rank j, the previous calls and the ordinal sum of
the children lie below the same epsilon number at rank j+1. This also
bounds the replacement for their maximum.
-/

theorem Legal.bound (v : Legal N i t) (hN : 0 < N) :
    mass N t < stage N i ∧
      ∀ j a, Exposed j a t → call N j a < stage N (j+1) := by
  induction t generalizing i with
  | nil =>
    refine ⟨ep (stage_E hN _), ?_⟩
    rintro _ _ ⟨_, g⟩
    cases g
  | cons k p r hp hr =>
    obtain ⟨ki, hk, vp, vr⟩ := v.parts
    obtain ⟨mp, cp⟩ := hp vp
    obtain ⟨mr, cr⟩ := hr vr
    have both (h : Bool) : peak N k h p < stage N (k+1) :=
      peak_lt (ep (stage_E hN _)) fun _ g => cp _ _ g.exposed
    have b : call N k p < stage N (k+1) :=
      max_lt (plus (stage_E hN _) (both false) (pow (stage_E hN _) mp)) (both true)
    constructor
    · rw [mass_cons]
      refine plus (stage_E hN _) ?_ mr
      rcases ki.eq_or_lt with rfl|l
      · rw [stage, nestN_of_lt hk]
        exact vp.strict b
      · exact below_stage l hk _
    · rintro j a ⟨_, g⟩
      cases g with
      | here => exact b
      | rest g => exact cr _ _ g.exposed
      | inner _ g => exact cp _ _ g.exposed

theorem Legal.mass_lt (v : Legal N 0 t) (hN : 0 < N) :
    mass N t < nestN N 0 (capN N) :=
  (v.bound hN).1.trans (nestN_lt_of_hull (baseN_lt_capN N) (fun _ _ _ => .c (by simp)))

def Ended (R : Rows) (N : ℕ) (y : O) : Prop :=
  ∃ t, Legal N 0 t ∧ IsLeast {z | Play R (fun _ => 0) 0 t 0 z} y

theorem ended_zero (R : Rows) (N : ℕ) : Ended R N 0 :=
  ⟨.nil, trivial, .nil le_rfl, fun _ _ => zero_le⟩


open Proofs.N61 (canonicalRange)
open RnIndexOmegaOmega (idxBelow idxBelow_le_of idxBelow_eq_valueIndex)

theorem idxBelow_le_mass (hR : presents (· ≤ 2) false R) (v : Legal N 0 t)
    (ps : IsLeast {z | Play R (fun _ => 0) 0 t 0 z} y)
    (small : ∀ x ∈ canonicalRange 2, x < y → Ended R N x) :
    idxBelow y ≤ mass N t := by
  induction y using WellFoundedLT.induction generalizing t with
  | ind y ih =>
    apply idxBelow_le_of
    intro w wy
    obtain ⟨s, vs, p⟩ := small _ w.2 wy
    rw [← idxBelow_eq_valueIndex]
    exact Order.succ_le_of_lt ((ih _ wy vs p (fun _ g l => small _ g (l.trans wy))).trans_lt
      ((least_lt_iff hR vs v p ps).mp wy))

theorem idxBelow_le_stage (hR : presents (· ≤ 2) false R) (hN : 0 < N)
    (small : ∀ x ∈ canonicalRange 2, x < y → Ended R N x) :
    idxBelow y ≤ stage N 0 := by
  apply idxBelow_le_of
  intro w wy
  obtain ⟨s, vs, p⟩ := small _ w.2 wy
  rw [← idxBelow_eq_valueIndex]
  exact Order.succ_le_of_lt ((idxBelow_le_mass hR vs p
    (fun _ g l => small _ g (l.trans wy))).trans_lt (vs.bound hN).1)

theorem idxBelow_lt_stack (hR : presents (· ≤ 2) false R) (hN : 0 < N)
    (small : ∀ x ∈ canonicalRange 2, x < y → Ended R N x) :
    idxBelow y < nestN N 0 (capN N) :=
  (idxBelow_le_stage hR hN small).trans_lt
    (nestN_lt_of_hull (baseN_lt_capN N) (fun _ _ _ => .c (by simp)))

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Legal.bound
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Legal.mass_lt
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.idxBelow_le_mass
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.idxBelow_le_stage
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.idxBelow_lt_stack

