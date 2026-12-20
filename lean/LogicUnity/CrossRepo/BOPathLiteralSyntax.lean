import LogicUnity.CrossRepo.BOPathLiteralPrimitive

/-!
# Primitive recursion for the original validity test
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}

open Primrec
open Notation (pathOf number path_number number_path)
variable {X : Type} [Primcodable X]
open OmegaLinedSeeds (rowSyntax patternSyntax)

theorem all_pr {u : X → List ℕ} {p : X → ℕ → Bool} (t : Primrec u) (v : Primrec₂ p) :
    Primrec fun x=>(u x).all (p x) := by
  have b := list_foldr t (const true)
    (Primrec.and.comp (v.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  apply b.of_eq
  intro x
  induction u x with
  | nil => rfl
  | cons a s ih => simp [ih]

theorem pairwise_pr : Primrec (fun s : Row=>decide (s.Pairwise (· < ·))) := by
  have k : Primrec fun q : Row × ℕ × Row × Bool =>
      (q.2.2.1.all fun i=>decide (q.2.1 < i)) && q.2.2.2 :=
    Primrec.and.comp (all_pr (fst.comp (snd.comp snd))
      (nat_lt.decide.comp (fst.comp (snd.comp fst)) snd).to₂)
      (snd.comp (snd.comp snd))
  apply (list_rec Primrec.id (const true) k.to₂).of_eq
  intro s
  induction s with
  | nil => rfl
  | cons i s ih =>
    apply Bool.eq_iff_iff.mpr
    dsimp at ih
    simp [List.pairwise_cons,ih]

theorem row_pr : Primrec₂ rowSyntax := by
  have r : Primrec fun x : ℕ × (Row × ℕ)=>x.2.1 := fst.comp snd
  have k := snd.comp (snd (α:=ℕ) (β:=Row × ℕ))
  have u := list_length.comp r
  have t := (Primrec.eq.comp (Primitive.back.comp r (const 2)) fst).and
    (Primrec.eq.comp (Primitive.back.comp r (const 1)) (Primrec.succ.comp fst))
  have b := nat_div.comp u (const 2)
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (nat_le.decide.comp (const 3) u)
      (pairwise_pr.comp r)) t.decide)
    (Primrec.ite (Primrec.eq.comp (nat_mod.comp u (const 2)) (const 1))
      (Primrec.beq.comp k (nat_div.comp (nat_sub.comp u (const 1)) (const 2)))
      (Primrec.ite (Primrec.eq.comp u (const 4)) (Primrec.beq.comp k (const 1))
        (Primrec.or.comp (Primrec.beq.comp k b)
          (Primrec.beq.comp k (nat_sub.comp b (const 1))))))

theorem valid_pr : Primrec patternSyntax :=
  Primrec.and.comp
    (Primrec.and.comp (nat_le.decide.comp (const 2) list_length)
      ((Primrec.eq.decide.comp (list_take.comp (const 2) Primrec.id) (const base)).of_eq
        (fun _=>by apply Bool.eq_iff_iff.mpr;simp)))
    (all_pr (list_range.comp list_length)
      (row_pr.comp (Primrec.succ.comp snd) ((list_getD ([],0)).comp fst snd)).to₂)

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.all_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.pairwise_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.row_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.valid_pr
