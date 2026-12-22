import LogicUnity.CrossRepo.PointerCoverUniform

/-!
# All compiled values stay below the first higher diagonal above BO
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
variable {s t w z : Word} {P Q : Pat}
open Script
open BOPath.Above BOPath.Above.Words RawFrozenSuffixCopy
variable {D : ℕ → Pat} {d a n i j p : ℕ} {r : ℕ → K}
variable {u v : Word}

variable {h : Stock d D r}
universe u
variable {A : Type u} {R : A → A → Prop} {f : A → K} {b : A → Pat}
variable {η : ℕ → A}
open BOPath.Above.Product
variable {U V : Pat} {F : K → K} {T : ℕ → Pat}
open Alexander313.Carlson (coreBound)
open TransfiniteVeblenCodeSem (FixAll Diag sec_zero_coef sec_fix range_sec_mono le_diag)
variable {x y z' l m n' : K}

def ceilingAt (F : K → K) := nextOf (largeOn F) coreBound

theorem ceiling_spec (g : Jumps T F) :
    IsLeast {x | coreBound < x ∧ x ∈ Set.range (largeOn F)} (ceilingAt F) :=
  next_spec g.large.normal _

theorem ceiling_eps (g : Jumps T F) : (ω:K)^(ceilingAt F) = ceilingAt F := by
  obtain ⟨t,e⟩ := (ceiling_spec g).1.2
  rw [←e]
  exact g.large.eps _

theorem fixed_level (g : Jumps T F) (p : x < ceilingAt F) (q : y < ceilingAt F) :
    level x F y (ceilingAt F) = ceilingAt F := by
  have f := ((large_mem g.normal g.eps).mp (ceiling_spec g).1.2).2 x p
  exact (sec_fix x g.normal (g.eps.pos 0) q ⟨0,f⟩).1

theorem section_fixed (g : Jumps T F) (p : x < ceilingAt F) (q : y < ceilingAt F) :
    sectionAfter F x y (ceilingAt F) = ceilingAt F :=
  ((section_tail g.normal g.eps x y).fixed (level_normal g.normal g.eps _ _)
    (section_normal g.normal g.eps _ _) (g.eps.atLevel g.normal _ _)).mpr ⟨p,fixed_level g p q⟩

theorem ceiling_high (g : Jumps T F) : 1 < ceilingAt F :=
  strong.trans (ceiling_spec g).1.1

theorem act_bound (g : Jumps T F) (i : Fin 3) (p : x < ceilingAt F) (q : y < ceilingAt F)
    (r : z' < ceilingAt F) : Tri.act F i x y z' < ceilingAt F := by
  have e := ceiling_eps g
  have h := ceiling_high g
  unfold Tri.act
  split_ifs
  · have a := isPrincipal_add_omega0_opow (ceilingAt F)
    rw [e] at a
    exact max_lt r (a p q)
  · have m := isPrincipal_mul_omega0_opow_opow (ceilingAt F)
    rw [e,e] at m
    exact max_lt r (m (max_lt h p) (((isNormal_opow one_lt_omega0).strictMono q).trans_eq e))
  exact ((section_normal g.normal g.eps _ _).strictMono r).trans_eq
    (section_fixed g p (max_lt h q))

theorem Tri.bound (g : Jumps T F) (t : Tri) : t.val F < ceilingAt F := by
  induction t with
  | atom i =>
    fin_cases i
    · exact zero_lt_one.trans (ceiling_high g)
    · exact ceiling_high g
    exact (ceiling_spec g).1.1
  | branch i _ _ _ p q r => exact act_bound g i p q r

theorem Diagram.bound (g : Jumps T F) (p : Diagram) : p.rank F < ceilingAt F := p.shape.bound g

theorem ceiling_block (g : Jumps T F) :
    Product.Block (factorRows ++ largeRows T (slot factorRows)) (ceilingAt F) :=
  g.large.step factor_block core_power (by decide)

#print axioms section_fixed
#print axioms Diagram.bound
#print axioms ceiling_block

end
end LogicUnity.CrossRepo.PointerCover.Stack
