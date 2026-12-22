import LogicUnity.CrossRepo.PointerCoverThreeRank

/-!
# Recursive moving tapes with linked positions, coefficients and lists of indices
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
inductive Diagram where
  | seed
  | move (p q : Diagram) (d : ℕ) (kids : Fin d → Diagram) (word : Word)

namespace Diagram

def legal : Diagram → Prop
  | .seed => True
  | .move p q d kids w => legal p ∧ legal q ∧ (∀ i, legal (kids i)) ∧ Allowed (lower d w)

def fill {B : Type*} (c : B) (k : Fin d → B) (i : ℕ) : B :=
  if h : i < d then k ⟨i,h⟩ else c

def shape : Diagram → Tri
  | .seed => .atom 2
  | .move p q d kids w =>
    .branch 2 p.shape q.shape
      (Tri.plug (weighted d (fill (.atom 0) (fun i => (kids i).shape)) w))

def rank (F : K → K) (v : Diagram) := v.shape.val F

def baseStep (T : ℕ → Pat) (P Q : Pat) :=
  inscribe (atBlock P) Q T

def following (T : ℕ → Pat) (P Q : Pat) (D : ℕ → Pat) (d : ℕ) (w : Word) :=
  let L := baseStep T P Q
  indexed (P++L (slot P)) L D d w

def rows (T : ℕ → Pat) : Diagram → Pat
  | .seed => factorRows
  | .move p q d kids w =>
    following T (rows T p) (rows T q) (fill [] (fun i => rows T (kids i))) d w

def tape (T : ℕ → Pat) (p : Diagram) := stem ++ p.rows T

structure Exact (T : ℕ → Pat) (F : K → K) (p : Diagram) : Prop where
  block : Product.Block (p.rows T) (p.rank F)
  eps : (ω:K)^(p.rank F) = p.rank F
  len : 0 < (p.rows T).length

theorem following_spec (g : Jumps T F) (h : Product.Block P α) (q : Product.Block Q β)
    (e : (ω:K)^α = α) (l : 0<P.length) (k : ∀ i < d, Product.Block (D i) (r i))
    (v : Allowed (lower d w)) :
    Product.Block (following T P Q D d w) (sectionAfter F α β (amount r d w)) := by
  have j := linked_level h q g
  have p := j.step h e l
  rw [←offset_next j.normal] at p
  exact advances p (by simp only [List.length_append]; omega) j.advances k v

theorem following_length (l : 0 < P.length) (T : ℕ → Pat) (Q : Pat)
    (D : ℕ → Pat) (d : ℕ) (w : Word) : 0 < (following T P Q D d w).length := by
  simp only [following,indexed,build,List.length_append]
  omega

theorem move_eq {p q : Diagram} {kids : Fin d → Diagram}
    (u : Exact T F q) (k : ∀ i, Exact T F (kids i)) (w : Word) :
    rank F (.move p q d kids w) = sectionAfter F (p.rank F) (q.rank F)
      (amount (Tri.val F ∘ fill (.atom 0) (fun i => (kids i).shape)) d w) := by
  have e : ∀ i < d, Tri.val F (fill (.atom 0) (fun j => (kids j).shape) i) > 0 := by
    intro i l
    rw [fill,dif_pos l]
    exact (k _).block.positive
  have y : 1 ≤ q.rank F := by simpa using Order.succ_le_iff.mpr u.block.positive
  rw [rank,shape,Tri.val,Tri.plug_val,weighted_val e]
  change sectionAfter F (p.rank F) (max 1 (q.rank F)) _ = _
  rw [max_eq_right y]

theorem exact (g : Jumps T F) (p : Diagram) (v : p.legal) : Exact T F p := by
  induction p with
  | seed => exact ⟨factor_block,core_power,by change 0<factorRows.length;decide⟩
  | move p q d kids w a b c =>
    obtain ⟨vp,vq,vk,vw⟩ := v
    have u := a vp
    have t := b vq
    have k := fun i => c i (vk i)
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

theorem literal (g : Jumps T F) (p : Diagram) (v : p.legal) :
    Valid (p.tape T) ∧ HasRankRaw (p.tape T) (p.rank F) :=
  ⟨(exact g p v).block.root.valid,(exact g p v).block.rank⟩

end Diagram

#print axioms Diagram.following_spec
#print axioms Diagram.exact
#print axioms Diagram.literal

end
end LogicUnity.CrossRepo.PointerCover.Stack
