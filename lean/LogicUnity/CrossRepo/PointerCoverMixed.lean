import LogicUnity.CrossRepo.PointerCoverPromotion

/-!
# Recursive moving tapes with independent internal base changes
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

/-- The position also supplies the starting tape for the first jump.
No uniform bound is imposed on the number of children or on nesting. -/
inductive Mixed where
  | seed
  | raise (t : Mixed)
  | move (p q : Mixed) (d : ℕ) (kids : Fin d → Mixed) (word : Word)

namespace Mixed

def legal : Mixed → Prop
  | .seed => True
  | .raise t => t.legal
  | .move p q d kids w => legal p ∧ legal q ∧ (∀ i, legal (kids i)) ∧ Allowed (lower d w)

open Diagram (fill following following_spec following_length)

def shape : Mixed → Four
  | .seed => .atom 2
  | .raise t => .branch 3 (.atom 0) (.atom 0) t.shape
  | .move p q d kids w =>
    .branch 2 p.shape q.shape
      (Four.plug (weighted d (fill (.atom 0) (fun i => (kids i).shape)) w))

def rank (F : K → K) (v : Mixed) := v.shape.val F

def rows (T : ℕ → Pat) : Mixed → Pat
  | .seed => factorRows
  | .raise t => rows (largeRows T) t
  | .move p q d kids w =>
    following T (rows T p) (rows T q) (fill [] (fun i => rows T (kids i))) d w

def tape (T : ℕ → Pat) (p : Mixed) := stem ++ p.rows T

structure Exact (T : ℕ → Pat) (F : K → K) (p : Mixed) : Prop where
  block : Product.Block (p.rows T) (p.rank F)
  eps : (ω:K)^(p.rank F) = p.rank F
  len : 0 < (p.rows T).length

theorem rank_raise (t : Mixed) : rank F (.raise t) = rank (largeOn F) t := by
  change max (max (0:K) 0) (rank (largeOn F) t) = _
  simp

theorem move_eq {p q : Mixed} {kids : Fin d → Mixed}
    (u : Exact T F q) (k : ∀ i, Exact T F (kids i)) (w : Word) :
    rank F (.move p q d kids w) = sectionAfter F (p.rank F) (q.rank F)
      (amount (Four.val F ∘ fill (.atom 0) (fun i => (kids i).shape)) d w) := by
  have e : ∀ i < d, Four.val F (fill (.atom 0) (fun j => (kids j).shape) i) > 0 := by
    intro i l
    rw [fill,dif_pos l]
    exact (k _).block.positive
  have y : 1 ≤ q.rank F := by simpa using Order.succ_le_iff.mpr u.block.positive
  rw [rank,shape,Four.val,if_neg (by decide : (2:Fin 4) ≠ 3),Four.plug_val,weighted_val e]
  change sectionAfter F (p.rank F) (max 1 (q.rank F)) _ = _
  rw [max_eq_right y]

theorem exact (g : Jumps T F) (p : Mixed) (v : p.legal) : Exact T F p := by
  induction p generalizing T F with
  | seed => exact ⟨factor_block,core_power,by change 0<factorRows.length;decide⟩
  | raise t ih =>
    obtain ⟨u,e,h⟩ := ih g.large v
    constructor
    · rw [rank_raise]
      exact u
    · rw [rank_raise]
      exact e
    exact h
  | move p q d kids w a b c =>
    obtain ⟨vp,vq,vk,vw⟩ := v
    have u := a g vp
    have t := b g vq
    have k := fun i => c i g (vk i)
    constructor
    · rw [rows,move_eq t k]
      refine following_spec g u.block t.block u.eps u.len ?_ vw
      intro i h
      simp only [Function.comp_apply,fill,dif_pos h]
      exact (k _).block
    · rw [move_eq t k]
      exact g.eps.atLevel g.normal _ _ _
    rw [rows]
    exact following_length u.len _ _ _ _ _

theorem literal (g : Jumps T F) (p : Mixed) (v : p.legal) :
    Valid (p.tape T) ∧ HasRankRaw (p.tape T) (p.rank F) :=
  ⟨(exact g p v).block.root.valid,(exact g p v).block.rank⟩

end Mixed

#print axioms Mixed.rank_raise
#print axioms Mixed.exact
#print axioms Mixed.literal

end
end LogicUnity.CrossRepo.PointerCover.Stack
