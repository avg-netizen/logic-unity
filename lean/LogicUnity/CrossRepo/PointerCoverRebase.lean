import LogicUnity.CrossRepo.PointerCoverEliminate
import LogicUnity.CrossRepo.RawPointerAccessible

/-!
# Independent suffixes and shifted copies over any number of external cuts
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

variable [Flow X] {x y z : X}
open Flow
open Act
variable {i j p : ℕ} {ρ σ : ℕ → X}
open LogicUnity.TrackA.Raw RawPointerWords
variable {s t w : Word} {a d n : ℕ}
open Script

theorem old (ρ : ℕ → X) (w : Word) (h : p < i) :
    out ρ i (w ++ [p]) = cat (out ρ i w) (ρ p) := by
  induction w generalizing X i with
  | nil => rw [out_nil,start];rfl
  | cons r w ih =>
    rw [List.cons_append,out_cons,ih _ (by omega),out_cons,next,liftAt,if_neg h.ne]
    rfl

theorem call (ρ : ℕ → X) (i : ℕ) (h : 0 < t.length) :
    out ρ i (t ++ [i]) = rep (out ρ i t) ω := by
  cases t with
  | nil => simp at h
  | cons p t =>
    rw [List.cons_append,out_cons,old _ _ (by omega),out_cons,next,liftAt,if_pos rfl]
    change up _ 1 = _
    rw [up,opow_one]

theorem renamed (w : Word) (h : a ≤ i)
    (env : ∀ p, σ (sh a d p) = ρ p) :
    out σ (i+d) (w.map (sh a d)) = out ρ i w := by
  induction w generalizing X i with
  | nil => rfl
  | cons p w ih =>
    rw [List.map_cons,out_cons,out_cons,env,show i+d+1=i+1+d by omega]
    have q (k : ℕ) : liftAt (i+d) σ (sh a d k) = liftAt i ρ k := by
      have e : sh a d k = i+d ↔ k=i := by unfold sh;split <;>omega
      simp only [liftAt,env,e]
    rw [ih (by omega) q]


theorem appendedAux (w t : Word) (h : a ≤ i) (len : i+w.length=a+d)
    (env : ∀ p, σ (sh a d p) = ρ p) :
    out σ i (w ++ t.map (sh a d)) = cat (out σ i w) (out ρ a t) := by
  induction w generalizing X i with
  | nil =>
    simp only [List.length_nil,add_zero] at len
    rw [List.nil_append,out_nil,start,len]
    exact renamed t le_rfl env
  | cons p w ih =>
    rw [List.length_cons] at len
    have q (k : ℕ) : liftAt i σ (sh a d k) = push (ρ k) := by
      have r : sh a d k ≠ i := by unfold sh;split <;>omega
      rw [liftAt,if_neg r,env]
    rw [List.cons_append,out_cons,ih (by omega) (by omega) q,out_push,next,out_cons]
    rfl

def Flat (ρ : ℕ → X) (i : ℕ) := ∀ p ≥ i, ρ p = ρ i

theorem Flat.lift (u : Flat ρ i) : Flat (liftAt i ρ) (i+1) := by
  intro p h
  simp only [liftAt,if_neg (by omega : p ≠ i),if_neg (by omega : i+1 ≠ i),
    u p (by omega),u (i+1) (by omega)]

theorem copies (u : Flat ρ i) (t : Word) (n : ℕ) :
    out ρ i (blocks i t n) = rep (out ρ i t) (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero,rep_zero];rfl
  | succ n ih =>
    rw [blocks,Nat.cast_succ,rep_succ,←ih]
    -- Only previously allocated names occur in the exterior environment.
    apply appendedAux _ _ le_rfl (by rw [RawPointerAccessible.blocks_len])
    intro p
    unfold sh
    split
    · rfl
    exact (u _ (by omega)).trans (u p (by omega)).symm

#print axioms old
#print axioms call
#print axioms renamed
#print axioms copies

end
end LogicUnity.CrossRepo.PointerCover.Stack
