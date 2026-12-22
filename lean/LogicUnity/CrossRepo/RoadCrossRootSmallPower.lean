import LogicUnity.CrossRepo.RoadCrossRootSmallProduct

/-!
# Exponentiation and iteration preserve completeness of the codes

At a successor exponent repeat the preceding power a finite number
of times. At a limit descend to a smaller exponent still high enough
for the requested cut.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}

theorem FullCode.repeated (p : FullCode U x) (k : ℕ) :
    FullCode (RawTransientClosure.copies 4 U k) (x*(k:O)) := by
  induction k with
  | zero => simpa [RawTransientClosure.copies] using full_unit
  | succ k ih =>
    rw [Nat.cast_succ,mul_add_one]
    simpa only [product,BOPath.Above.liftAt,copies_len,RawTransientClosure.copies] using ih.mul p

theorem fourth_copy (h : Block U a) (l : 0<U.length) (k : ℕ) :
    InPlace (U++[nodeRow 4 (slot U)]) (RawTransientClosure.copies 4 U k) := by
  have e : E (stem++(U++[nodeRow 4 (slot U)])) (k+1) =
      some (stem++RawTransientClosure.copies 4 U (2^(k+1))) := by
    exact close_step (U:=[]) (V:=U) h l (k+1)
  exact .node le_rfl (slot_gt l) e
    (.pre (copies_mono ((Nat.le_succ k).trans (Nat.lt_two_pow_self (n:=k+1)).le) _ _) (.refl _))

theorem pow_initial (l : 0<U.length) (V : Pat) :
    layer 1 U (initial V) = layer 1 U V ++ [nodeRow 4 (slot (layer 1 U V))] := by
  rw [initial,slot,layer_node (by simp) le_rfl,show jump 1 U.length 3 = 4 by
    simp [jump,Nat.min_eq_left l]]
  rfl

theorem FullCode.opow (p : FullCode U x) (q : FullCode V y) (l : 0<U.length) :
    FullCode (layer 1 U V) (x*(ω:O)^y) := by
  induction y using Ordinal.limitRecOn generalizing V with
  | zero =>
    have a := q.block
    rw [opow_zero] at a
    have e : V = [] := by
      by_contra h
      exact (lt_irrefl _ (a.large (List.length_pos_iff.mpr h)))
    rw [e,opow_zero,mul_one]
    simpa only [layer,relabel,List.map_nil,List.append_nil]
  | add_one y ih =>
    refine ⟨p.code.opow q.code l,?_⟩
    intro z h
    obtain ⟨W,t,d⟩ := q.below (lt_add_one y)
    rw [opow_add_one,←mul_assoc,←iSup_mul_natCast] at h
    obtain ⟨k,m⟩ := Ordinal.lt_iSup_iff.mp h
    have u := ih t
    obtain ⟨X,b,r⟩ := (u.repeated k).cuts m
    have g := InPlace.layered (pivot:=1) p.block d q.block
    rw [pow_initial l] at g
    have a : 0 < (layer 1 U W).length := by simp [layer];omega
    exact ⟨X,b,g.trans ((fourth_copy u.block a k).trans r)⟩
  | limit y lim ih =>
    refine ⟨p.code.opow q.code l,?_⟩
    intro z h
    have ax : 0<x := by
      by_contra! hx
      rw [le_antisymm hx zero_le,zero_mul] at h
      exact h.not_ge zero_le
    have norm := (isNormal_mul_right ax).comp (isNormal_opow one_lt_omega0)
    obtain ⟨ξ,lt,v⟩ := (norm.lt_iff_exists_lt lim).mp h
    obtain ⟨W,t,d⟩ := q.below lt
    obtain ⟨X,b,r⟩ := (ih ξ lt t).cuts v
    exact ⟨X,b,(InPlace.layered p.block d.forget q.block).trans r⟩

theorem FullCode.diag (p : FullCode U x) (l : 0<U.length) :
    FullCode (ready U) (x*(ω:O)^x) := by
  refine ⟨p.code.diag l,?_⟩
  intro y h
  obtain ⟨V,b,r⟩ := (p.opow p l).cuts h
  exact ⟨_,b,inplace_stub p.block l r⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.FullCode.repeated
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.fourth_copy
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.pow_initial
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.FullCode.opow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.FullCode.diag
