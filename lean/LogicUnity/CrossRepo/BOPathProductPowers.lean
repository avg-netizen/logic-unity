import LogicUnity.CrossRepo.BOPathProductSquare

/-!
# Repetition at address four raises rank to a power
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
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

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


theorem Block.finite (h : Block U a) (n : ℕ) :
    Block (RawTransientClosure.copies 4 U n) (a^(n : O)) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using unit
  | succ n ih =>
    rw [Nat.cast_succ,opow_add_one]
    simpa only [product,liftAt,copies_len,RawTransientClosure.copies] using ih.mul h

theorem Block.omega (h : Block U a) (l : 1 < a) (u : 0 < U.length) :
    Block (U++[nodeRow 4 ((stem++U).length+1)]) (a^(ω:O)) := by
  have i : point leaf=4 := rfl
  have e : point (leaf++U)=(stem++U).length+1 := by rw [point,←List.append_assoc];rfl
  have d : (⨆ m : ℕ, a^((2^(m+1) : ℕ) : O)) = a^(ω:O) := by simpa using dyadic l 1
  have z := basic.close (D:=leaf) (U:=U) (a:=a) (g:=fun m=>a^((2^(m+1) : ℕ) : O))
    h.powered (by decide) u (fun m=>(h.finite (2^(m+1))).powered)
  rw [push,i,e,d,List.append_assoc] at z
  exact Block.ofSolid (h.linked.node (by decide) (by simp;omega)) z

def Raised (b : O) (D : Pat) (x : O) := 0 < x ∧
  ∃ U, D=leaf++U ∧ 0 < U.length ∧ Block U (b^x)

theorem Raised.high (h : Raised b D x) : 4 < point D := by
  obtain ⟨_,U,rfl,u,_⟩ := h
  rw [point_add,show point leaf=4 from rfl]
  omega

theorem Raised.solid (h : Raised b D x) : Solid D (b^x) := by
  obtain ⟨_,U,rfl,_,s⟩ := h
  exact s.powered

theorem Raised.extend (h : Raised b D x) (p3 : 3 ≤ p) (lp : p < point D)
    (hy : 0 < y) (r : Solid (push D p) (b^y)) : Raised b (push D p) y := by
  obtain ⟨_,U,rfl,_,s⟩ := h
  rw [Above.push,List.append_assoc] at r ⊢
  exact ⟨hy,_,rfl,by simp,Block.ofSolid (s.linked.node p3 lp) r⟩

theorem Raised.next (l : 1 < b) (h : Raised b D x) : Raised b (push D 4) (x*ω) := by
  refine h.extend (by decide) h.high (mul_pos h.1 omega0_pos) ?_
  obtain ⟨x0,U,rfl,u,s⟩ := h
  have e : point (leaf++U)=(stem++U).length+1 := by rw [point,←List.append_assoc];rfl
  rw [Above.push,e,List.append_assoc,opow_mul]
  exact (s.omega (one_lt_opow.mpr ⟨l,x0.ne'⟩) u).powered


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.finite
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.omega
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Raised.high
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Raised.solid
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Raised.extend
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Raised.next
