import LogicUnity.CrossRepo.BOPathProjectionFailures

/-!
# Primitive recursion for the pure pointer projection and its comparison index
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open RawAffineProjection (shadowRow shadow_valid shadow_pure shadow_length shadow_limit
  shadow_affine_M shadowFits shadowFits_iff)
open RawMinimalBadSpine (CutMove)
open RawAffineTransient (Affine)
local notation "π" => RawAffineProjection.shadow

open Primrec
open RawAffineProjection (shadowAddress shadowIndex)

theorem node_pr : Primrec₂ nodeRow := by
  have h := list_cons.comp (snd (α:=ℕ) (β:=ℕ)) (Primitive.one (nat_add.comp snd (const 1)))
  have k := list_append.comp (const [0,1,2]) h
  have q := list_append.comp (const [0,1,2]) (list_cons.comp fst h)
  exact Primrec.ite (Primrec.eq.comp fst (const 0)) (k.pair (const 2)) (q.pair (const 3))

theorem addr_pr : Primrec shadowAddress := by
  have u : Primrec cutLo := Primitive.back.comp fst (nat_add.comp snd (const 2))
  have v := Primitive.back.comp (fst (α:=Row) (β:=ℕ)) (const 3)
  have w := Primitive.back.comp (fst (α:=Row) (β:=ℕ)) (const 2)
  exact Primrec.ite ((nat_le.comp (const 3) v).and (Primrec.eq.comp Primrec.id (node_pr.comp v w))) v
    (Primrec.ite (nat_le.comp (const 3) u) u (const 0))

theorem shadowRow_pr : Primrec shadowRow := by
  have n := Primitive.back.comp (fst (α:=Row) (β:=ℕ)) (const 2)
  exact Primrec.ite (nat_le.comp n (const 2)) Primrec.id (node_pr.comp addr_pr n)

theorem shadow_pr : Primrec π := list_map Primrec.id (shadowRow_pr.comp snd).to₂

theorem logarithm : Primrec Nat.log2 := by
  have e : Primrec₂ (fun x y : ℕ=>x^y) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have t : Primrec₂ (fun n j : ℕ=>decide (n < 2^(j+1))) :=
    (nat_lt.comp fst (e.comp (const 2) (Primrec.succ.comp snd))).decide
  apply (list_findIdx (list_range.comp Primrec.succ) t).of_eq
  intro n
  by_cases z : n=0
  · subst n; rfl
  have k : n.log2 < (List.range (n+1)).length := by
    rw [List.length_range]
    exact (Nat.log2_lt z).mpr ((Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  apply (List.findIdx_eq k).mpr
  simp only [List.getElem_range,decide_eq_true_eq,decide_eq_false_iff_not]
  exact ⟨(Nat.log2_lt z).mp (Nat.lt_succ_self _),fun j h t=>h.not_ge
    (Nat.le_of_lt_succ ((Nat.log2_lt z).mpr t))⟩

theorem index_pr : Primrec₂ shadowIndex := by
  have h := Primrec.eq.comp (Primitive.case_pr.comp (shadow_pr.comp (fst (β:=Pat)))) (const 3)
  apply (Primrec.ite h (logarithm.comp (list_length.comp snd)) (const 0)).of_eq
  rintro ⟨P,Q⟩
  change (if Primitive.tag (Raw.case (π P))=3 then Q.length.log2 else 0) = shadowIndex P Q
  unfold shadowIndex
  cases Raw.case (π P) <;> rfl

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.node_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.addr_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.shadowRow_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.shadow_pr
#print axioms LogicUnity.CrossRepo.BOPath.Projection.logarithm
#print axioms LogicUnity.CrossRepo.BOPath.Projection.index_pr
