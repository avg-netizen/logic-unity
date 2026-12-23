import LogicUnity.CrossRepo.RoadCrossRootWqoForm

/-!
# CROSS-ROOT: a canonical form for the rewritings of words

`Co.canon`: `cat` bracketed to the right, placed blocks joined, groups of rows to one cut joined.
**`Co.Rw_canon`: `Rw a b ↔ a.canon = b.canon`**, for all forms, good or not. So `Rw` is decidable.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

deriving instance DecidableEq for Co

namespace Co

theorem product_assoc (X Y Z : Pat) : product (product X Y) Z = product X (product Y Z) := by
  unfold Product.product
  rw [List.append_assoc]
  congr 1
  unfold liftAt
  rw [List.map_append,List.map_map,List.length_append,List.length_map]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply,sh]
  split_ifs <;> omega

/-- `cat` with the first word taken apart. -/
def catN : Co → Co → Co
  | .cat a b, c => .cat a (catN b c)
  | a, c => .cat a c

/-- A placed block, joined to an earlier one. -/
def ovN : Co → Pat → Co
  | .ov a X, Y => .ov a (product X Y)
  | a, Y => .ov a Y

/-- Rows to a cut, joined to earlier rows to the same cut. -/
def mkN : Co → ℕ → ℕ → Co
  | .mk a y u, x, v => if y = x then .mk a x (u+v+1) else .mk (.mk a y u) x v
  | a, x, v => .mk a x v

/-- **The canonical form.** -/
def canon : Co → Co
  | .st T => .st T
  | .cat a b => catN a.canon b.canon
  | .ov a X => ovN a.canon X
  | .mk a x v => mkN a.canon x v

theorem catN_rw : ∀ a b : Co, Rw (.cat a b) (catN a b)
  | .cat a b, c => (Rw.assoc a b c).trans (.cat (.refl a) (catN_rw b c))
  | .st _, _ => .refl _
  | .ov _ _, _ => .refl _
  | .mk _ _ _, _ => .refl _

theorem ovN_rw (a : Co) (X : Pat) : Rw (.ov a X) (ovN a X) := by
  cases a with
  | ov a Y => exact .ovov a Y X
  | _ => exact .refl _

theorem mkN_rw (a : Co) (x v : ℕ) : Rw (.mk a x v) (mkN a x v) := by
  cases a with
  | mk a y u =>
    rw [mkN]; split_ifs with q
    · subst q; exact .mkmk a y u v
    · exact .refl _
  | _ => exact .refl _

/-- A form is joined to its canonical form. -/
theorem canon_rw : ∀ a : Co, Rw a a.canon
  | .st _ => .refl _
  | .cat a b => (Rw.cat a.canon_rw b.canon_rw).trans (catN_rw _ _)
  | .ov a X => (Rw.ov X a.canon_rw).trans (ovN_rw _ _)
  | .mk a x v => (Rw.mk x v a.canon_rw).trans (mkN_rw _ _ _)

theorem catN_assoc : ∀ a b c : Co, catN (catN a b) c = catN a (catN b c)
  | .cat a b, c, d => by rw [catN,catN,catN,catN_assoc b c d]
  | .st _, _, _ => rfl
  | .ov _ _, _, _ => rfl
  | .mk _ _ _, _, _ => rfl

theorem ovN_ovN (a : Co) (X Y : Pat) : ovN (ovN a X) Y = ovN a (product X Y) := by
  cases a with
  | ov a Z => rw [ovN,ovN,ovN,product_assoc]
  | _ => rfl

theorem mkN_mkN (a : Co) (x u v : ℕ) : mkN (mkN a x u) x v = mkN a x (u+v+1) := by
  cases a with
  | mk a y w =>
    rw [mkN,mkN]; split_ifs with q
    · rw [mkN,if_pos rfl]; congr 1; omega
    · rw [mkN,if_pos rfl]
  | _ => simp [mkN]

theorem Rw.canon {a b : Co} (h : Rw a b) : a.canon = b.canon := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i k => exact i.trans k
  | cat _ _ i k => rw [Co.canon,Co.canon,i,k]
  | ov X _ i => rw [Co.canon,Co.canon,i]
  | mk x v _ i => rw [Co.canon,Co.canon,i]
  | assoc a b c => simp only [Co.canon,catN_assoc]
  | ovov a X Y => simp only [Co.canon,ovN_ovN]
  | mkmk a x u v => simp only [Co.canon,mkN_mkN]

/-- **The rewritings join two forms exactly if the canonical forms are equal.** -/
theorem Rw_canon {a b : Co} : Rw a b ↔ a.canon = b.canon :=
  ⟨Rw.canon,fun e => a.canon_rw.trans (e ▸ b.canon_rw.symm)⟩

instance (a b : Co) : Decidable (Rw a b) := decidable_of_iff _ Rw_canon.symm

theorem canon_canon (a : Co) : a.canon.canon = a.canon := a.canon_rw.canon.symm

/-- Two good words have the same rows exactly if their canonical forms are equal. -/
theorem den_canon {a b : Co} {j : ℕ} (hj : 4 < j) (h : a.Ok j) (h' : b.Ok j) : a.den j = b.den j ↔ a.canon = b.canon :=
  (Rw_iff hj h h').trans Rw_canon

end Co

/-- Two words with amounts have the same rows at a slot exactly if their canonical forms are equal. -/
theorem reading_canon {D D' : Desc} {k k' : SKey} {c c' : Cnf} {e e' : Wd} {j : ℕ} (hj : 4 < j) (h : e.inc D k = some c)
    (h' : e'.inc D' k' = some c') : e.den j = e'.den j ↔ (e.nf j).canon = (e'.nf j).canon :=
  (reading hj h h').trans Co.Rw_canon

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
