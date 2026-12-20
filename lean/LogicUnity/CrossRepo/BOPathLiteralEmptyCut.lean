import LogicUnity.CrossRepo.BOPathLiteralEverywhere
import LogicUnity.CrossRepo.BOPathLiteralBO

/-!
# The empty address is an explicit cut at epsilon ranks

Only the root is removed. In the everywhere presentation, the
extra initial block is absorbed on the left.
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

variable {l : Row → Bool}

theorem empty_index (z : l []=true) [IsWellOrder _ (Branch l)]
    (e : Ordinal.type (Branch l)=a+1) :
    Ordinal.typein (Branch l) ⟨[],z⟩=a := by
  have h : a < Ordinal.type (Branch l) := e.symm ▸ lt_add_one a
  let t := Ordinal.enum (Branch l) ⟨a,h⟩
  have E : Ordinal.typein (Branch l) t=a := Ordinal.typein_enum _ h
  refine le_antisymm (Order.lt_succ_iff.mp ?_) ?_
  · rw [Order.succ_eq_add_one,←e]
    exact Ordinal.typein_lt_type _ _
  · rw [←E]
    rcases t with ⟨_ | ⟨i,s⟩,w⟩
    · exact le_rfl
    · exact ((Ordinal.typein_lt_typein (Branch l)).mpr (KB.beforeRoot i s)).le

theorem empty_segment (z : l []=true) [IsWellOrder _ (Branch l)]
    (e : Ordinal.type (Branch l)=a+1) :
    ∃ w : IsWellOrder _ (On (below l (number []))), @Ordinal.type _ _ w=a := by
  let root : {t // l t=true} := ⟨[],z⟩
  let k := (numberIso _).trans (cutIso root)
  letI w := k.toRelEmbedding.isWellOrder
  exact ⟨w,k.ordinalType_congr.trans ((Ordinal.type_subrel _ root).trans (empty_index z e))⟩

theorem absorbs (f : (ω:O)^a=a) : ω+a=a := by
  have p := isNormal_opow (one_lt_omega0 : 1 < (ω : O))
  have zero : 0<a := (opow_pos _ omega0_pos).trans_eq f
  have one : 1<a := by simpa only [opow_zero] using (p.strictMono zero).trans_eq f
  have w : (ω:O)<a := by simpa only [opow_one] using (p.strictMono one).trans_eq f
  have v := add_omega0_opow (w.trans_eq f.symm)
  rwa [f] at v

def literalOrder (P : Pat) := before (below (tree P) (number []))

theorem literalOrder_pr (P : Pat) : PrimrecRel (literalOrder P) :=
  before_pr ((below_pr (tree_pr.comp (const P) Primrec.id)).comp (const _) Primrec.id)

theorem exact_empty (p : Root P) (r : HasRankRaw P a) (l : Raw.case P=.limit)
    (f : (ω:O)^a=a) : Presents (below (tree P) (number [])) a := by
  letI : IsWellOrder _ (Branch (tree P)) := litLT_isWellOrder (raw_calls_accessible r)
  obtain ⟨w,e⟩ := empty_segment (l:=tree P) rfl (size_eq p r l f)
  letI := w
  obtain ⟨v,g⟩ := prefaced (l:=below (tree P) (number []))
  exact ⟨literalOrder_pr _,v,g.trans (by rw [e,absorbs f])⟩

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.empty_index
#print axioms LogicUnity.CrossRepo.BOPath.Literal.empty_segment
#print axioms LogicUnity.CrossRepo.BOPath.Literal.absorbs
#print axioms LogicUnity.CrossRepo.BOPath.Literal.literalOrder_pr
#print axioms LogicUnity.CrossRepo.BOPath.Literal.exact_empty
