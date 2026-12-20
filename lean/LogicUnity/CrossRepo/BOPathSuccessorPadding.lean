import LogicUnity.CrossRepo.BOPathSuccessorRead

/-!
# Finite repetition and uniqueness on the protected tail
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


variable {d : ℕ}

theorem Ready.finite (h : Ready P) (r : HasRankRaw P a) (l : ω≤a) (d : ℕ) (x : O) :
    ∃ k, ∀ n, h.value d n=x → n<k := by
  by_cases t : ∃ i,h.value d i=x
  · obtain ⟨i,rfl⟩ := t
    obtain ⟨j,q,g⟩ := h.available r l (max d (select P d i))
    obtain ⟨u,v⟩ := max_le_iff.mp q
    refine ⟨j+1,fun n c=>?_⟩
    rw [h.key_eq] at c
    by_contra! b
    exact (select_after u g b).not_ge (c.trans_le v)
  exact ⟨0,fun i p=>(t ⟨i,p⟩).elim⟩

theorem Ready.keep (h : Ready P) (r : HasRankRaw P a) (l : ω≤a) (p : Protects h a d)
    (t : a<h.value d i+ω) : i=select P d i := by
  cases q : select P d i with
  | zero =>
    rw [h.at_zero q,zero_add] at t
    exact (t.not_ge l).elim
  | succ j =>
    rw [h.at_code q,add_assoc,one_add_of_omega0_le (le_add_self)] at t
    exact (select_spec q).2.resolve_right fun b=>t.not_ge
      (p ⟨_,(select_spec q).1⟩ b (h.below r _))

theorem Ready.padding (h : Ready P) (r : HasRankRaw P a) (l : ω≤a) (p : Protects h a d) :
    Padding a (h.value d) where
  bound := h.bound r l d
  onto := fun _=>h.covers r l d
  finite := h.finite r l d
  unique := by
    intro i j e t
    exact (h.keep r l p t).trans ((h.key_eq.mp e).trans (h.keep r l p (e ▸ t)).symm)

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.finite
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.keep
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.padding
