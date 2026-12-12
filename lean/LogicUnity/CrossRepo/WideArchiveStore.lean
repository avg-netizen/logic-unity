import LogicUnity.CrossRepo.WideArchiveFrame
import LogicUnity.CrossRepo.WideBandOrigin
import LogicUnity.CrossRepo.WideArchiveBudget
import LogicUnity.CrossRepo.WideNativeBand

/-! A source-backed archive is a finite typed stack.
At its base, a seed can point to an actual earlier
stack. Reading that seed does not create a new cell. -/
namespace LogicUnity.CrossRepo.WideArchiveStore

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchiveFrame WideBareRibbon WideBareBandBuild WideBandOrigin
open LogicUnity.CrossRepo.WideNativeBand WideXDrain WidePackedWord WideArchiveBudget
open LogicUnity.CrossRepo.WideCompletionRibbon

/-- The oldest pending read, with the real low source parameters. -/
structure Native (P : Pat) (u v p : ℕ) where
  prefixRows : Pat
  left : ℕ
  atV : prefixRows.length+1=v
  pos : 3<u
  order : u<v
  below : left<u
  bound : p=v+3
  shape : P=prefixRows++evenRows [3,left] u v
  index : ℕ
  leftAt : left=9+3*index
  literalSource : WideCompletionSecond.oldPrefix index<+:prefixRows
  oddIndex : ∃ r : ℕ,index=2*r+1

inductive Store (k : ℕ) : Pat → ℕ → ℕ → ℕ → ℕ → Type
  | native {P u v p d} (B : Band P u v p) (N : Native P u v p) :
      Store k P u v p d
  | seed {P u v p d oldDepth} (B : Band P u v p) (O : Origin B)
      (single : B.rows.length=1) (older : Store k O.source O.oldU O.oldV O.oldParent oldDepth) :
      Store k P u v p d
  | cell {P u v p d} (B : Band P u v p) (C : WideArchiveFrame.Cell P u v p k d)
      (older : Store k C.frame.older u v C.frame.owner d) :
      Store k P u v p d

def Store.linked {k P u v p d} : Store k P u v p d → Prop
  | .native _ _ => False
  | .seed _ _ _ _ => True
  | .cell _ _ D => Store.linked D

def Store.band {k P u v p d} : Store k P u v p d → Band P u v p
  | .native B _ => B
  | .seed B _ _ _ => B
  | .cell B _ _ => B

def Cell.tag {P u v p k d} (C : WideArchiveFrame.Cell P u v p k d) :
    WideArchiveBudget.Cell :=
  ⟨C.packed.word,if C.n=0 then .warmArchive else .xArchive C.n⟩

def Store.tokens {k P u v p d} : Store k P u v p d → List WideArchiveBudget.Cell
  | .native _ _ => []
  | .seed _ _ _ prior => prior.tokens
  | .cell _ C prior => prior.tokens++[Cell.tag C]

def Store.links {k P u v p d} : Store k P u v p d → ℕ
  | .native _ _ => 0
  | .seed _ _ _ prior => prior.links+1
  | .cell _ _ prior => prior.links

noncomputable def Store.budget {k P u v p d} (A : Store k P u v p d) : Ordinal.{0} :=
  ω*tape A.tokens+A.links

theorem Store.seed_lower {P : Pat} {u v p k d g : ℕ} (B : Band P u v p)
    (O : Origin B) (single : B.rows.length=1)
    (prior : Store k O.source O.oldU O.oldV O.oldParent g) :
    prior.budget<(Store.seed (d:=d) B O single prior).budget := by
  apply pay_link
  exact Or.inr ⟨rfl,Nat.lt_succ_self _⟩

theorem Store.cell_lower {P : Pat} {u v p k d : ℕ} (B : Band P u v p)
    (C : WideArchiveFrame.Cell P u v p k d) (prior : Store k C.frame.older u v C.frame.owner d) :
    prior.budget<(Store.cell B C prior).budget := by
  apply pay_link
  left
  change tape prior.tokens<tape (prior.tokens++[Cell.tag C])
  rw [tape_append]
  apply lt_add_of_pos_right
  simp only [tape,add_zero]
  exact opow_pos _ omega0_pos

def archiveBlocks {s t u v n k d : ℕ} (F : XFrame s t n)
    (K : Packed F.older F.window u v F.owner k d)
    (D : Store k F.older u v F.owner d)
    (reader : t+1<u ∨ (s=u ∧ t=v)) (old : n=0 ∨ t+1<u) :
    ∀ m,Store k (F.older++F.layout.blocks F.owner m) u v (F.owner+F.layout.width*m) d
  | 0 => Eq.mp (congrArg₂ (fun T e=>Store k T u v e d)
      (by simp [Layout.blocks]) (by simp)) D
  | m+1 => .cell (append_layout F D.band K reader (m+1))
      (atCopyCell F K D.band reader old m)
      (archiveBlocks F K D reader old m)

theorem Store.tokens_cast {k : ℕ} {P Q : Pat} {u v p q d : ℕ}
    (N : Store k P u v p d) (hp : P=Q) (hq : p=q) :
    (Eq.mp (congrArg₂ (fun T e=>Store k T u v e d) hp hq) N).tokens=N.tokens := by
  cases hp
  cases hq
  rfl

theorem Store.linked_cast {k : ℕ} {P Q : Pat} {u v p q d : ℕ}
    (N : Store k P u v p d) (hp : P=Q) (hq : p=q) :
    (Eq.mp (congrArg₂ (fun T e=>Store k T u v e d) hp hq) N).linked ↔ N.linked := by
  cases hp
  cases hq
  rfl

theorem archive_linked {s t u v n k d : ℕ} (F : XFrame s t n)
    (K : Packed F.older F.window u v F.owner k d)
    (D : Store k F.older u v F.owner d)
    (reader : t+1<u ∨ (s=u ∧ t=v)) (old : n=0 ∨ t+1<u) (linked : D.linked) :
    ∀ m,(archiveBlocks F K D reader old m).linked
  | 0 =>
    (Store.linked_cast (Q:=F.older++F.layout.blocks F.owner 0)
      (q:=F.owner+F.layout.width*0) D (by simp [Layout.blocks]) (by simp)).mpr linked
  | m+1 => archive_linked F K D reader old linked m

theorem archive_tokens {s t u v n k d : ℕ} (F : XFrame s t n)
    (K : Packed F.older F.window u v F.owner k d)
    (D : Store k F.older u v F.owner d)
    (reader : t+1<u ∨ (s=u ∧ t=v)) (old : n=0 ∨ t+1<u) :
    ∀ m,(archiveBlocks F K D reader old m).tokens =
      D.tokens++List.replicate m ⟨K.word,if n=0 then .warmArchive else .xArchive n⟩
  | 0 => by
    rw [archiveBlocks,List.replicate_zero,List.append_nil]
    exact Store.tokens_cast (Q:=F.older++F.layout.blocks F.owner 0)
      (q:=F.owner+F.layout.width*0) D (by simp [Layout.blocks]) (by simp)
  | m+1 => by
    change (archiveBlocks F K D reader old m).tokens++[Cell.tag (atCopyCell F K D.band reader old m)]=_
    rw [archive_tokens F K D reader old m]
    change (D.tokens++List.replicate m _)++[⟨K.word,if n=0 then .warmArchive else .xArchive n⟩]=_
    rw [List.append_assoc,List.replicate_add]
    rfl

end LogicUnity.CrossRepo.WideArchiveStore

#print axioms LogicUnity.CrossRepo.WideArchiveStore.Store.seed_lower
#print axioms LogicUnity.CrossRepo.WideArchiveStore.Store.cell_lower
#print axioms LogicUnity.CrossRepo.WideArchiveStore.archive_tokens
