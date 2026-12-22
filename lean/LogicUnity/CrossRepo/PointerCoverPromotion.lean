import LogicUnity.CrossRepo.PointerCoverFour

/-!
# Changing the normal base independently below each branch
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
variable {G : K → K}
open TransfiniteVeblenCodeSem (Sec mem_range_sec diag_normal)
variable {S : ℕ → Pat}

theorem large_above (g : Jumps T F) : F ≤ largeOn F := by
  apply compare_ranges g.normal g.large.normal
  intro z h
  exact ⟨z,((large_mem g.normal g.eps).mp h).1⟩

theorem large_mono (g : Jumps T F) (j : Jumps S G) (h : F ≤ G) :
    largeOn F ≤ largeOn G := by
  apply compare_ranges g.large.normal j.large.normal
  intro z hz
  have r := (large_mem j.normal j.eps).mp hz
  apply (large_mem g.normal g.eps).mpr
  refine ⟨le_antisymm ((h z).trans_eq r.1) g.normal.strictMono.le_apply,?_⟩
  intro q l
  have sub := thin_base q g.normal g.eps j.normal j.eps h z (zero_le.trans_lt l)
  have m := compare_ranges (level_normal g.normal g.eps q z)
    (level_normal j.normal j.eps q z) sub
  exact le_antisymm ((m 0).trans_eq (r.2 q l))
    (diag_normal q g.normal (g.eps.pos 0)).strictMono.le_apply

namespace Four

def act (F : K → K) (i : Fin 4) (x y z : K) :=
  if i = 3 then max (max x y) z else Tri.act F ⟨i.val%3,by omega⟩ x y z

def val (F : K → K) : Four → K
  | .atom i => if i=0 then 0 else if i=1 then 1 else coreBound
  | .branch i x y z => act F i (val F x) (val F y)
      (val (if i=3 then largeOn F else F) z)

theorem act_le (g : Jumps T F) (j : Jumps S G) (h : F ≤ G) (i : Fin 4)
    (u : α ≤ x) (v : β ≤ y) (w : γ ≤ z') : act F i α β γ ≤ act G i x y z' := by
  unfold act
  split_ifs
  · exact max_le_max (max_le_max u v) w
  refine (Tri.act_le g.normal g.eps _ u v w).trans ?_
  unfold Tri.act
  split_ifs
  · exact le_rfl
  · exact le_rfl
  exact section_base g.normal g.eps j.normal j.eps h _ _ (zero_lt_one.trans_le (le_max_left ..)) _

theorem base (g : Jumps T F) (j : Jumps S G) (h : F ≤ G) (p : Four) :
    p.val F ≤ p.val G := by
  induction p generalizing T F S G with
  | atom => exact le_rfl
  | branch i _ _ _ a b c =>
    rw [val,val]
    refine act_le g j h i (a g j h) (b g j h) ?_
    split_ifs
    · exact c g.large j.large (large_mono g j h)
    exact c g j h

theorem parts (g : Jumps T F) (i : Fin 4) (a b c : Four) :
    a.val F ≤ val F (.branch i a b c) ∧ b.val F ≤ val F (.branch i a b c) ∧
    c.val F ≤ val F (.branch i a b c) := by
  rw [val,act]
  split_ifs
  · exact ⟨(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),
      (base g g.large (large_above g) _).trans (le_max_right ..)⟩
  exact Tri.parts g.normal g.eps _ _ _ _

theorem Emb.mono {a b : Four} (u : Emb a b) (g : Jumps T F) :
    a.val F ≤ b.val F := by
  induction u generalizing T F with
  | atom => exact le_rfl
  | match3 _ _ _ p q r =>
    rw [val,val]
    refine act_le g g le_rfl _ (p g) (q g) ?_
    split_ifs
    · exact r g.large
    exact r g
  | one _ p => exact (p g).trans (parts g _ _ _ _).1
  | two _ p => exact (p g).trans (parts g _ _ _ _).2.1
  | three _ p => exact (p g).trans (parts g _ _ _ _).2.2

def plug : Term (Leaf Four) → Four
  | .atom (i,t) => if i = 0 then .atom 0 else if i = 1 then .atom 1 else t
  | .pair j x y => .branch (Fin.castSucc (Fin.castSucc j)) (plug x) (plug y) (.atom 0)

theorem plug_val (F : K → K) (v : Term (Leaf Four)) :
    (plug v).val F = v.value (amountOf (val F)) := by
  induction v with
  | atom q =>
    rcases q with ⟨i,t⟩
    fin_cases i <;> rfl
  | pair j x y h k =>
    rw [plug,val,h,k,Term.value]
    have q (z : K) : max (val F (.atom 0)) z = z := max_eq_right zero_le
    fin_cases j <;> exact q _
end Four

#print axioms large_above
#print axioms large_mono
#print axioms Four.base
#print axioms Four.Emb.mono
#print axioms Four.plug_val

end
end LogicUnity.CrossRepo.PointerCover.Stack
