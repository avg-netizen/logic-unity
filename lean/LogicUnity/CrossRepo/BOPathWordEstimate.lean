import LogicUnity.CrossRepo.BOPathWordPlace

/-!
# Relative upper bound with an equality criterion

A root contributes one. A link to the first owner multiplies by ω.
The second operation dominates the first at every positive rank.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Words
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}
open RawPointerWords RawNodeProjection RawPointerAccessible
variable {s t u v w : Word}
variable {d p : ℕ}


theorem rank_pos (h : Solid D a) : 0<a := by
  have e := prefix_gap h.ok h.st h.free h.rank (show HasRankRaw base 0 from .zero rfl)
    (List.prefix_append ..) le_rfl (by rw [List.length_append]; have := h.pos;omega)
  simpa using lt_of_lt_of_le (show (0 : O)<0+1 by simp) e

def Estimate (D : Pat) (a : O) (w : Word) (x : O) : Prop :=
  ∀ {v}, Safe (point D) v → lower (point D) v = w →
    ∃ b, Solid (place D v) b ∧ b ≤ a * ω^x ∧ (0 ∉ v → b = a * ω^x)

theorem initial (h : Solid D a) : Estimate D a [] 0 := by
  intro v _ e
  have z : v=[] := by simpa [lower] using e
  subst v
  exact ⟨a,by simpa,by simp,by simp⟩

theorem Estimate.root (c : Estimate D a w x) : Estimate D a (w++[0]) (x+1) := by
  intro v sv e
  obtain ⟨u,p,rfl,t,q⟩ := lower_end e
  obtain ⟨b,h,l,r⟩ := c (safe_cat.mp sv).1 t
  have pp : p=0 ∨ p=3 := by
    have := sv p (by simp)
    unfold low at q
    split at q <;>omega
  rw [place_snoc,opow_add_one,← mul_assoc]
  have bound := mul_le_mul_left l ω
  rcases pp with rfl|rfl
  · refine ⟨_,plus_one h,?_,by simp⟩
    have z : b < b*ω := by simpa using (isNormal_mul_right (rank_pos h)).strictMono one_lt_omega0
    exact (Order.succ_le_iff.mpr z).trans bound
  exact ⟨_,basic.step h,bound,fun m => congrArg (· * ω) (r (fun k => m (List.mem_append_left _ k)))⟩

theorem lower_link (e : lower d w = (s++t)++[s.length+3]) :
    ∃ u v, w = (u++v)++[d+u.length] ∧ lower d u=s ∧ lower d v=t := by
  obtain ⟨q,p,rfl,y,z⟩ := lower_end e
  obtain ⟨u,v,rfl,r,b⟩ := lower_cut y
  have len : u.length=s.length := by simpa using congrArg List.length r
  have eq : p=d+u.length := by unfold low at z;split at z <;>omega
  exact ⟨u,v,by rw [eq],r,b⟩


end LogicUnity.CrossRepo.BOPath.Above.Words

#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.rank_pos
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.initial
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.Estimate.root
#print axioms LogicUnity.CrossRepo.BOPath.Above.Words.lower_link
