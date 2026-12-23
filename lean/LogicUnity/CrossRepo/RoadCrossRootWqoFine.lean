import LogicUnity.CrossRepo.RoadCrossRootWqoNormal
import LogicUnity.CrossRepo.RoadCrossRootWqoTapeEx

/-!
# CROSS-ROOT: an order on the tapes of the class that looks at the normal form

`emb`: a program that decides the embedding `GEmb` of finite trees with the gap condition. `encF` writes a normal form as such a tree:
rows of literal bottoms, `stub`s, bottoms with the lists of steps and of letters, steps with stage and parts.
`covF U V`: `covT U V`, and the normal form of `U` embeds in that of `V`. It is reflexive exactly on the class, transitive, antisymmetric,
a well-quasi-order on the class, and monotone for the ranks.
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
open RnRespectingForestWQO
variable {U V W : Pat} {x y : O}

/-- Embedding of lists, matching each entry as early as possible. -/
def subG {α : Type} (r : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | _::_, [] => false
  | a::l, b::m => if r a b = true then subG r l m else subG r (a::l) m

theorem subL_tail {α : Type} {r : α → α → Bool} {a : α} : ∀ {l m : List α}, subL r (a::l) m = true → subL r l m = true
  | [], m, _ => by rw [subL]
  | _::_, [], h => by simp [subL] at h
  | c::l, b::m, h => by
    rw [subL,Bool.or_eq_true,Bool.and_eq_true] at h
    rw [subL,Bool.or_eq_true]
    rcases h with ⟨_,h⟩|h
    · exact .inr h
    · exact .inr (subL_tail h)

/-- The early match loses nothing, and does not branch. -/
theorem subL_eq {α : Type} (r : α → α → Bool) : ∀ l m : List α, subL r l m = subG r l m
  | [], m => by rw [subL,subG]
  | _::_, [] => by rw [subL,subG]
  | a::l, b::m => by
    rw [subL,subG,subL_eq r l m,subL_eq r (a::l) m]
    split_ifs with q
    · rw [q,Bool.true_and]
      cases h : subG r (a::l) m with
      | false => rw [Bool.or_false]
      | true =>
        rw [← subL_eq] at h
        rw [← subL_eq r l m,subL_tail h]; rfl
    · rw [Bool.eq_false_iff.mpr q,Bool.false_and,Bool.false_or]

section
variable {k : ℕ} {Q : Type} (r : Q → Q → Bool)

/-- Decide the embedding of trees; `n` bounds the size of the second tree. -/
def embF : ℕ → GTree k Q → GTree k Q → Bool
  | 0, _, _ => false
  | _+1, .leaf p, .leaf q => r p q
  | n+1, .leaf p, .node _ cs => cs.any (embF n (.leaf p))
  | _+1, .node _ _, .leaf _ => false
  | n+1, .node l cs, .node m ds => (decide (l ≤ m) && ds.any (embF n (.node l cs))) || (decide (l = m) && subG (embF n) cs ds)

theorem subl_congr {α : Type} {R S : α → α → Prop} : ∀ {l m : List α}, (∀ a, ∀ b ∈ m, R a b → S a b) →
    List.SublistForall₂ R l m → List.SublistForall₂ S l m
  | _, _, _, .nil => .nil
  | _, b::_, h, .cons a s => .cons (h _ b List.mem_cons_self a) (subl_congr (fun a b m => h a b (List.mem_cons_of_mem _ m)) s)
  | _, _::_, h, .cons_right s => .cons_right (subl_congr (fun a b m => h a b (List.mem_cons_of_mem _ m)) s)

theorem embF_iff : ∀ (n : ℕ) (s t : GTree k Q), t.size ≤ n → (embF r n s t = true ↔ GEmb (fun a b => r a b = true) s t)
  | 0, _, t, h => by have := t.size_pos; omega
  | _+1, .leaf p, .leaf q, _ => by
    rw [embF]; exact ⟨fun h => GEmb.leaf (R:=fun a b => r a b = true) h,fun h => by cases h; assumption⟩
  | n+1, .leaf p, .node m ds, h => by
    rw [embF,List.any_eq_true]
    have sz : ∀ c ∈ ds, c.size ≤ n := fun c q => by have := GTree.size_lt_node_of_mem (l:=m) q; omega
    constructor
    · rintro ⟨c,q,e⟩; exact .diveLeaf q ((embF_iff n _ c (sz c q)).mp e)
    · intro e
      cases e with
      | diveLeaf q e => exact ⟨_,q,(embF_iff n _ _ (sz _ q)).mpr e⟩
  | _+1, .node _ _, .leaf _, _ => by
    rw [embF]; exact ⟨(fun h => by cases h),(fun h => by cases h)⟩
  | n+1, .node l cs, .node m ds, h => by
    have sz : ∀ c ∈ ds, c.size ≤ n := fun c q => by have := GTree.size_lt_node_of_mem (l:=m) q; omega
    rw [embF,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,List.any_eq_true,← subL_eq,subL_iff]
    constructor
    · rintro (⟨g,c,q,e⟩|⟨rfl,e⟩)
      · exact .diveNode g q ((embF_iff n _ c (sz c q)).mp e)
      · exact .matchNode (subl_congr (fun a b q e => (embF_iff n a b (sz b q)).mp e) e)
    · intro e
      cases e with
      | diveNode g q e => exact .inl ⟨g,_,q,(embF_iff n _ _ (sz _ q)).mpr e⟩
      | matchNode e => exact .inr ⟨rfl,subl_congr (fun a b q e => (embF_iff n a b (sz b q)).mpr e) e⟩

/-- **The embedding of finite trees, as a program.** -/
def emb (s t : GTree k Q) : Bool := embF r t.size s t

theorem emb_iff {s t : GTree k Q} : emb r s t = true ↔ GEmb (fun a b => r a b = true) s t := embF_iff r _ s t le_rfl
end

/-! ## Normal forms as finite trees -/

abbrev FT := GTree 6 (Row × ℕ)

mutual
/-- A normal form as a finite tree. -/
def encF : Fm → FT
  | .lit U => .node 0 (U.map .leaf)
  | .stub V => .node 1 [encF V]
  | .row B _ ps ls => .node 1 [encF B,.node 2 (encL ps),.node 3 (encL ls)]
def encL : Fms → List FT
  | .nil => []
  | .eps t => .node 4 []::encL t
  | .ins i P Q t => .node 5 [.leaf ([i],0),encF P,encF Q]::encL t
  | .lt X t => encF X::encL t
end

/-- The normal form of `U` embeds in that of `V`. -/
def formLe (U V : Pat) : Bool := emb rowLe (encF (nfT U)) (encF (nfT V))

theorem rowLe_rfl (a : Row × ℕ) : rowLe a a = true := by
  have s : ∀ l : List ℕ, subL (fun m n => decide (m ≤ n)) l l = true := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => rw [subL,ih]; simp
  rw [rowLe,s]; simp

theorem rowLe_tr {a b c : Row × ℕ} (h : rowLe a b = true) (k : rowLe b c = true) : rowLe a c = true := by
  rw [rowLe,Bool.and_eq_true,decide_eq_true_iff,subL_iff] at *
  refine ⟨?_,h.2.trans k.2⟩
  have : IsTrans ℕ (fun m n => decide (m ≤ n) = true) := ⟨fun a b c x y => by simp only [decide_eq_true_eq] at *; omega⟩
  exact _root_.trans h.1 k.1

theorem formLe_refl (U : Pat) : formLe U U = true := (emb_iff _).mpr (GEmb.refl rowLe_rfl _)
theorem formLe_trans (h : formLe U V = true) (k : formLe V W = true) : formLe U W = true :=
  (emb_iff rowLe).mpr (GEmb.trans (R:=fun a b => rowLe a b = true) (fun _ _ _ => rowLe_tr) ((emb_iff rowLe).mp h) ((emb_iff rowLe).mp k))

/-- **The embedding of normal forms is a well-quasi-order on all tapes.** -/
theorem formLe_wqo : WellQuasiOrdered fun U V : Pat => formLe U V = true := by
  intro f
  obtain ⟨i,j,l,h⟩ := gTree_wqo 6 rowLe_wqo rowLe_rfl (fun _ _ _ => rowLe_tr) fun n => encF (nfT (f n))
  exact ⟨i,j,l,(emb_iff _).mpr h⟩

/-- **The order**: tapes, rows and normal forms. -/
def covF (U V : Pat) : Bool := covT U V && formLe U V

theorem covF_iff : covF U V = true ↔ covT U V = true ∧ formLe U V = true := Bool.and_eq_true_iff

/-- It is finer than `covT`, and so than `cov`. -/
theorem covF_covT (h : covF U V = true) : covT U V = true ∧ cov U V = true :=
  ⟨(covF_iff.mp h).1,(covT_iff.mp (covF_iff.mp h).1).1⟩

theorem covF_refl_iff (U : Pat) : covF U U = true ↔ TreeBase U := by
  rw [covF_iff,covT_refl_iff]; exact ⟨fun h => h.1,fun h => ⟨h,formLe_refl U⟩⟩
theorem covF_trans (h : covF U V = true) (k : covF V W = true) : covF U W = true := by
  rw [covF_iff] at *; exact ⟨covT_trans h.1 k.1,formLe_trans h.2 k.2⟩
theorem covF_antisymm (h : covF U V = true) (k : covF V U = true) : U = V :=
  covT_antisymm (covF_iff.mp h).1 (covF_iff.mp k).1
theorem covF_rank (h : covF U V = true) (a : HasRankRaw (stem ++ U) x) (b : HasRankRaw (stem ++ V) y) : x ≤ y :=
  covT_rank (covF_iff.mp h).1 a b

/-- **A well-quasi-order on the class.** -/
theorem covF_wqo (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) : ∃ i j, i < j ∧ covF (f i) (f j) = true := by
  obtain ⟨g,hg⟩ := Tr.le_pre f h
  obtain ⟨i,j,l,q⟩ := ((subL_wqo rowLe_wqo).prod formLe_wqo) fun n => (f (g n),f (g n))
  exact ⟨g i,g j,g.strictMono l,covF_iff.mpr ⟨covT_iff.mpr ⟨hg i j l.le,q.1⟩,q.2⟩⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
