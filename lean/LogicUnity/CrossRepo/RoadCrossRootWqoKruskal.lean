import LogicUnity.CrossRepo.RoadCrossRootWqoSyn
import LogicUnity.CrossRepo.RnRespectingForestWQO
/-!
# CROSS-ROOT: the embedding of trees is a well-quasi-order

The proof uses Kruskal's theorem with the gap condition (`gTree_wqo`). A tree of the class is written as an ordered
tree whose labels for trees (0–3) are below the labels for words (4–14) and steps (15, 16). The gap condition
then says exactly that a word never goes down through a tree. No description, amount or rank of a tree is used.
All trees are covered, described or not.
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

/-! ## Finite lists -/

section
variable {A : Type*} {r : A → A → Prop} {a b c a' b' c' : A}
theorem subl1 (h : List.SublistForall₂ r [a] [a']) : r a a' := by
  cases h with
  | cons h _ => exact h
  | cons_right h => cases h
theorem subl2 (h : List.SublistForall₂ r [a,b] [a',b']) : r a a' ∧ r b b' := by
  cases h with
  | cons h k => exact ⟨h,subl1 k⟩
  | cons_right h => cases h with
    | cons _ h => cases h
    | cons_right h => cases h
theorem subl3 (h : List.SublistForall₂ r [a,b,c] [a',b',c']) : r a a' ∧ r b b' ∧ r c c' := by
  cases h with
  | cons h k => exact ⟨h,subl2 k⟩
  | cons_right h => cases h with
    | cons _ h => cases h with
      | cons _ h => cases h
      | cons_right h => cases h
    | cons_right h => cases h with
      | cons _ h => cases h
      | cons_right h => cases h
end

section
variable {k : ℕ} {Q : Type} {R : Q → Q → Prop} {x : GTree k Q} {l : Fin k} {cs : List (GTree k Q)} {q : Q}

/-- An embedding into a node goes into a child or matches the node. -/
theorem node_inv (h : GEmb R x (.node l cs)) : (∃ c ∈ cs, GEmb R x c) ∨
    ∃ ds, x = .node l ds ∧ List.SublistForall₂ (GEmb R) ds cs := by
  cases h with
  | diveLeaf m h => exact .inl ⟨_,m,h⟩
  | diveNode _ m h => exact .inl ⟨_,m,h⟩
  | matchNode h => exact .inr ⟨_,rfl,h⟩
/-- For a node the way down keeps the gap condition. -/
theorem node_inv' {l' : Fin k} {ds : List (GTree k Q)} (h : GEmb R (.node l' ds) (.node l cs)) :
    (l' ≤ l ∧ ∃ c ∈ cs, GEmb R (.node l' ds) c) ∨ l' = l ∧ List.SublistForall₂ (GEmb R) ds cs := by
  cases h with
  | diveNode g m h => exact .inl ⟨g,_,m,h⟩
  | matchNode h => exact .inr ⟨rfl,h⟩
theorem leaf_inv (h : GEmb R x (.leaf q)) : ∃ q', x = .leaf q' ∧ R q' q := by
  cases h with
  | leaf h => exact ⟨_,rfl,h⟩
theorem node_leaf {ds : List (GTree k Q)} : ¬ GEmb R (.node l ds) (.leaf q) := fun h => by cases h
end

/-! ## Small terms -/

abbrev SmT := GTree 4 ℕ
abbrev SmR : SmT → SmT → Prop := GEmb (· ≤ ·)

def encO : ONote → SmT
  | .zero => .node 0 []
  | .oadd e n r => .node 1 [encO e,.leaf n,encO r]
def encA : Compose.Tm → SmT
  | .z => .node 0 []
  | .pw e r => .node 2 [encA e,encA r]
  | .ep f r => .node 3 [encO f.1,encA r]

theorem oLe_of : ∀ {b a : ONote}, SmR (encO a) (encO b) → oLe a b = true
  | .zero, a, h => by
    cases a with
    | zero => rfl
    | oadd e n r =>
      rcases node_inv' h with ⟨_,c,m,_⟩|⟨q,_⟩
      · cases m
      · exact absurd q (by decide)
  | .oadd e n r, a, h => by
    rw [oLe.eq_def]; dsimp only
    have h' := h
    rw [encO] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e',h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · rw [oLe_of h]; rfl
      · cases a <;> exact absurd h node_leaf
      · rw [oLe_of h]; simp
    · cases a with
      | zero => simp
      | oadd e₁ n₁ r₁ =>
        obtain ⟨_,rfl⟩ := GTree.node.inj e'
        obtain ⟨h1,h2,h3⟩ := subl3 h
        have h2 : (n₁:ℕ) ≤ n := by cases h2 with | leaf h => exact h
        have h2 : n₁ ≤ n := h2
        simp [oLe_of h1,oLe_of h3,h2]

theorem tmLe_z : ∀ B : Compose.Tm, tmLe .z B = true
  | .z => rfl
  | .pw _ _ => by rw [tmLe.eq_def]; simp
  | .ep _ _ => by rw [tmLe.eq_def]; simp

/-- A term that goes into a notation is `0`. -/
theorem encA_encO : ∀ {o : ONote} {A : Compose.Tm}, SmR (encA A) (encO o) → A = .z
  | o, .z, _ => rfl
  | .zero, .pw _ _, h => by
    rcases node_inv' h with ⟨q,_⟩|⟨q,_⟩ <;> exact absurd q (by decide)
  | .zero, .ep _ _, h => by
    rcases node_inv' h with ⟨q,_⟩|⟨q,_⟩ <;> exact absurd q (by decide)
  | .oadd _ _ _, .pw _ _, h => by
    rcases node_inv' h with ⟨q,_⟩|⟨q,_⟩ <;> exact absurd q (by decide)
  | .oadd _ _ _, .ep _ _, h => by
    rcases node_inv' h with ⟨q,_⟩|⟨q,_⟩ <;> exact absurd q (by decide)

theorem tmLe_of : ∀ {B A : Compose.Tm}, SmR (encA A) (encA B) → tmLe A B = true
  | .z, A, h => by
    cases A with
    | z => rfl
    | _ => rcases node_inv' h with ⟨q,_⟩|⟨q,_⟩ <;> exact absurd q (by decide)
  | .pw e r, A, h => by
    rw [tmLe.eq_def]; dsimp only
    rw [encA] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e',h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> rw [tmLe_of h] <;> simp
    · cases A with
      | z => simp
      | pw e₁ r₁ =>
        obtain ⟨_,rfl⟩ := GTree.node.inj e'
        obtain ⟨h1,h2⟩ := subl2 h
        simp [tmLe_of h1,tmLe_of h2]
      | ep _ _ => exact absurd (GTree.node.inj e').1 (by decide)
  | .ep f r, A, h => by
    rw [encA] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e',h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · rw [encA_encO h]; exact tmLe_z _
      · rw [tmLe.eq_def]; dsimp only; rw [tmLe_of h]; rfl
    · rw [tmLe.eq_def]; dsimp only
      cases A with
      | z => simp
      | pw _ _ => exact absurd (GTree.node.inj e').1 (by decide)
      | ep f₁ r₁ =>
        obtain ⟨_,rfl⟩ := GTree.node.inj e'
        obtain ⟨h1,h2⟩ := subl2 h
        simp [oLe_of h1,tmLe_of h2]

/-! ## Leaf labels -/

/-- A tag, a Mixed source, a small term, and two numbers. -/
abbrev Lf := Fin 8 × Mixed × SmT × ℕ × ℕ
def LfR (a b : Lf) : Prop := a.1 = b.1 ∧ Mixed.Cover a.2.1 b.2.1 ∧ SmR a.2.2.1 b.2.2.1 ∧
  a.2.2.2.1 ≤ b.2.2.2.1 ∧ a.2.2.2.2 ≤ b.2.2.2.2

instance : IsPreorder Mixed Mixed.Cover where
  refl := Mixed.Cover.refl
  trans _ _ _ := Mixed.Cover.trans
instance : IsPreorder SmT SmR where
  refl := GEmb.refl fun _ => le_rfl
  trans _ _ _ := GEmb.trans (R:=fun a b : ℕ => a ≤ b) fun _ _ _ => le_trans

theorem smR_wqo : WellQuasiOrdered SmR :=
  gTree_wqo 4 wellQuasiOrdered_le (fun _ => le_rfl) fun _ _ _ => le_trans
theorem LfR.refl (a : Lf) : LfR a a := ⟨rfl,.refl _,GEmb.refl (R:=fun a b : ℕ => a ≤ b) (fun _ => le_rfl) _,le_rfl,le_rfl⟩
theorem LfR.trans (a b c : Lf) (h : LfR a b) (k : LfR b c) : LfR a c :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,GEmb.trans (R:=fun a b : ℕ => a ≤ b) (fun _ _ _ => le_trans) h.2.2.1 k.2.2.1,
    h.2.2.2.1.trans k.2.2.2.1,h.2.2.2.2.trans k.2.2.2.2⟩
theorem LfR.wqo : WellQuasiOrdered LfR :=
  (Finite.wellQuasiOrdered (@Eq (Fin 8))).prod (Mixed.wqo.prod (smR_wqo.prod
    ((wellQuasiOrdered_le (α:=ℕ)).prod (wellQuasiOrdered_le (α:=ℕ)))))

def basQ : Bas → Lf
  | .mix p => (0,p,.node 0 [],0,0)
  | .tm (some A) => (1,.seed,encA A,0,0)
  | .tm none => (2,.seed,.node 0 [],0,0)
def smQ : Option Compose.Tm → Lf
  | some A => (3,.seed,encA A,0,0)
  | none => (4,.seed,.node 0 [],0,0)
def natQ (n : ℕ) : Lf := (5,.seed,.node 0 [],n,0)
def cutQ : Option (ℕ × ℕ) → ℕ → Lf
  | some m, v => (6,.seed,.node 0 [],m.1,m.2+v)
  | none, _ => (7,.seed,.node 0 [],0,0)

theorem basQ_le {a b : Bas} (h : LfR (basQ a) (basQ b)) : a.le b = true := by
  obtain ⟨t,c,s,_,_⟩ := h
  rcases a with p|_|A <;> rcases b with q|_|B <;>
    first | (exfalso; revert t; simp [basQ]; done) | skip
  · exact Mixed.test_iff.mpr c
  · rfl
  · exact tmLe_of s
theorem smQ_le {a b : Option Compose.Tm} (h : LfR (smQ a) (smQ b)) : smLe a b = true := by
  obtain ⟨t,c,s,_,_⟩ := h
  rcases a with _|A <;> rcases b with _|B <;>
    first | (exfalso; revert t; simp [smQ]; done) | skip
  · rfl
  · exact tmLe_of s
theorem cutQ_le {m m' : Option (ℕ × ℕ)} {v v' : ℕ} (h : LfR (cutQ m v) (cutQ m' v')) :
    cutLe m v m' v' = true := by
  obtain ⟨t,_,_,a,b⟩ := h
  rcases m with _|m <;> rcases m' with _|m' <;>
    first | (exfalso; revert t; simp [cutQ]; done) | skip
  · rfl
  · have a : m.1 ≤ m'.1 := a
    have b : m.2+v ≤ m'.2+v' := b
    change (decide (m.1 < m'.1) || (decide (m.1 = m'.1) && decide (m.2+v ≤ m'.2+v'))) = true
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega

/-! ## Trees, steps and words -/

abbrev GT := GTree 17 Lf
abbrev GR : GT → GT → Prop := GEmb LfR

def opLab : Op → Fin 17
  | .opn => 1
  | .cls => 2
  | .inn => 3

mutual
/-- A tree of the class as an ordered tree. Markers are left out. -/
def encT : Tr → GT
  | .leaf U n => .leaf (basQ (leafB n U))
  | .src p => .leaf (basQ (.mix p.term))
  | .stub U => .node 0 [encT U]
  | .row o U _ w => .node (opLab o) [encT U,encW w]
  | .big o U _ _ w => .node (opLab o) [encT U,encW w]
def encS : Sp → GT
  | .eps => .node 15 []
  | .ins i p q => .node 16 [.leaf (natQ i),encT p,encT q]
def encW : Wd → GT
  | .one s => .node 4 [encS s]
  | .put s X => .node 5 [encS s,encT X]
  | .sm s X n => .node 6 [encS s,.leaf (smQ (smTm n X))]
  | .cat a b => .node 7 [encW a,encW b]
  | .cap _ a => .node 8 [encW a]
  | .inn _ a => .node 9 [encW a]
  | .ptr _ a b => .node 10 [encW a,encW b]
  | .ovr _ a X n => .node 11 [encW a,.leaf (smQ (smTm n X))]
  | .nst _ a b c => .node 12 [encW a,encW b,encW c]
  | .hi _ a N => .node 13 [.leaf (natQ N),encW a]
  | .mk _ a p v => .node 14 [.leaf (cutQ (a.dS p) v),encW a]
end

theorem opLab_lt (o : Op) : opLab o < 4 := by cases o <;> decide
theorem opLab_inj {o o' : Op} (h : opLab o = opLab o') : opLe o o' = true := by
  cases o <;> cases o' <;> first | rfl | exact absurd h (by decide)

/-- Words and steps do not go into trees. -/
theorem no_tr {l : Fin 17} {ds : List GT} (hl : 4 ≤ l) (t : Tr) : ¬ GR (.node l ds) (encT t) := by
  intro h
  have key : ∀ {l' : Fin 17} {cs : List GT}, l' < 4 → ¬ GR (.node l ds) (.node l' cs) := fun q h => by
    rcases node_inv' h with ⟨g,_⟩|⟨g,_⟩
    · exact absurd (hl.trans g) (not_le.mpr q)
    · exact absurd (hl.trans g.le) (not_le.mpr q)
  cases t with
  | leaf U n => rw [encT] at h; exact node_leaf h
  | src p => rw [encT] at h; exact node_leaf h
  | stub U => rw [encT] at h; exact key (by decide) h
  | row o _ _ _ => rw [encT] at h; exact key (opLab_lt o) h
  | big o _ _ _ _ => rw [encT] at h; exact key (opLab_lt o) h
/-- Words do not go into steps. -/
theorem no_sp {l : Fin 17} {ds : List GT} (hl : 4 ≤ l) (hl' : l < 15) (t : Sp) :
    ¬ GR (.node l ds) (encS t) := by
  intro h
  cases t with
  | eps =>
    rw [encS] at h
    rcases node_inv' h with ⟨_,c,m,_⟩|⟨g,_⟩
    · cases m
    · exact absurd g hl'.ne
  | ins i p q =>
    rw [encS] at h
    rcases node_inv' h with ⟨_,c,m,h⟩|⟨g,_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact node_leaf h
      · exact no_tr hl p h
      · exact no_tr hl q h
    · subst g; exact absurd hl' (by decide)

theorem encW_node (e : Wd) : ∃ l ds, encW e = .node l ds ∧ 4 ≤ l ∧ l < 15 := by
  cases e <;> exact ⟨_,_,by rw [encW],by decide,by decide⟩
theorem wd_no_tr (e : Wd) (t : Tr) : ¬ GR (encW e) (encT t) := by
  obtain ⟨l,ds,h,a,_⟩ := encW_node e
  rw [h]; exact no_tr a t
theorem wd_no_sp (e : Wd) (t : Sp) : ¬ GR (encW e) (encS t) := by
  obtain ⟨l,ds,h,a,b⟩ := encW_node e
  rw [h]; exact no_sp a b t
theorem wd_no_leaf (e : Wd) (q : Lf) : ¬ GR (encW e) (.leaf q) := by
  obtain ⟨l,ds,h,_⟩ := encW_node e
  rw [h]; exact node_leaf
/-- A tree does not go into a label that is no leaf of the syntax. -/
theorem tr_no_leaf (s : Tr) {q : Lf} (hq : 3 ≤ q.1) : ¬ GR (encT s) (.leaf q) := by
  have key : ∀ b : Bas, (basQ b).1 < 3 := by
    rintro (p|_|A)
    exacts [(by decide : (0:Fin 8) < 3),(by decide : (2:Fin 8) < 3),(by decide : (1:Fin 8) < 3)]
  intro h
  obtain ⟨q',e,h⟩ := leaf_inv h
  cases s with
  | leaf U n =>
    rw [encT] at e; obtain rfl := GTree.leaf.inj e
    exact absurd (h.1 ▸ key _) (not_lt.mpr hq)
  | src p =>
    rw [encT] at e; obtain rfl := GTree.leaf.inj e
    exact absurd (h.1 ▸ key _) (not_lt.mpr hq)
  | stub _ => rw [encT] at e; cases e
  | row _ _ _ _ => rw [encT] at e; cases e
  | big _ _ _ _ _ => rw [encT] at e; cases e

/-- A tree is no node with a word label. -/
theorem tr_no_wd (s : Tr) {l : Fin 17} {ds : List GT} (hl : 4 ≤ l) : encT s ≠ .node l ds := by
  intro e
  cases s with
  | leaf _ _ => rw [encT] at e; cases e
  | src _ => rw [encT] at e; cases e
  | stub _ => rw [encT] at e; exact absurd ((GTree.node.inj e).1 ▸ hl) (by decide)
  | row o _ _ _ => rw [encT] at e; exact absurd ((GTree.node.inj e).1 ▸ hl) (not_le.mpr (opLab_lt o))
  | big o _ _ _ _ => rw [encT] at e; exact absurd ((GTree.node.inj e).1 ▸ hl) (not_le.mpr (opLab_lt o))

theorem smQ_tag (a : Option Compose.Tm) : 3 ≤ (smQ a).1 := by
  cases a
  exacts [(by decide : (3:Fin 8) ≤ 4),(by decide : (3:Fin 8) ≤ 3)]
theorem cutQ_tag (m : Option (ℕ × ℕ)) (v : ℕ) : 3 ≤ (cutQ m v).1 := by
  cases m
  exacts [(by decide : (3:Fin 8) ≤ 7),(by decide : (3:Fin 8) ≤ 6)]

theorem bas_of {s : Tr} {b : Bas} (h : GR (encT s) (.leaf (basQ b))) : basLe s.bas b = true := by
  obtain ⟨q',e,h⟩ := leaf_inv h
  cases s with
  | leaf U n => rw [encT] at e; obtain rfl := GTree.leaf.inj e; exact basQ_le h
  | src p => rw [encT] at e; obtain rfl := GTree.leaf.inj e; exact basQ_le h
  | stub _ => rw [encT] at e; cases e
  | row _ _ _ _ => rw [encT] at e; cases e
  | big _ _ _ _ _ => rw [encT] at e; cases e

theorem Tr.le_step_of {s V : Tr} {o' : Op} {w' : Wd} :
    GR (encT s) (.node (opLab o') [encT V,encW w']) →
    (∀ {s : Tr}, GR (encT s) (encT V) → s.le V = true) → (GR (encT s) (encW w') → s.inW w' = true) →
    (∀ {w : Wd}, GR (encW w) (encW w') → w.le w' = true) →
    ((Tr.le s V || Tr.inW s w') || match s with
      | .row o U _ w => (opLe o o' && Tr.le U V) && Wd.le w w'
      | .big o U _ _ w => (opLe o o' && Tr.le U V) && Wd.le w w'
      | _ => false) = true := by
  intro h h1 h2 h4
  rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · rw [h1 h]; rfl
    · rw [h2 h]; simp
  · cases s with
    | leaf _ _ => rw [encT] at e; cases e
    | src _ => rw [encT] at e; cases e
    | stub _ => rw [encT] at e; exact absurd (GTree.node.inj e).1 (by cases o' <;> decide)
    | row o U t w =>
      rw [encT] at e
      obtain ⟨eo,rfl⟩ := GTree.node.inj e
      obtain ⟨a,b⟩ := subl2 h
      simp [opLab_inj eo,h1 a,h4 b]
    | big o U X t w =>
      rw [encT] at e
      obtain ⟨eo,rfl⟩ := GTree.node.inj e
      obtain ⟨a,b⟩ := subl2 h
      simp [opLab_inj eo,h1 a,h4 b]

/-- Decide a goal about two different labels. -/
macro "lab" e:term : tactic => `(tactic| exact absurd (GTree.node.inj $e).1 (by decide))

set_option maxHeartbeats 2000000 in
mutual
theorem Tr.le_of : ∀ (t : Tr) {s : Tr}, GR (encT s) (encT t) → s.le t = true
  | .leaf U n, s, h => by
    rw [Tr.le.eq_def]; dsimp only; rw [encT] at h; exact bas_of h
  | .src p, s, h => by
    rw [Tr.le.eq_def]; dsimp only
    exact bas_of (by rw [encT.eq_def (.src p)] at h; exact h)
  | .stub V, s, h => by
    rw [Tr.le.eq_def]; dsimp only
    rw [encT.eq_def (.stub V)] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · obtain rfl := List.mem_singleton.mp m
      rw [Tr.le_of V h]; rfl
    · cases s with
      | leaf _ _ => rw [encT] at e; cases e
      | src _ => rw [encT] at e; cases e
      | stub U =>
        rw [encT] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        simp [Tr.le_of V (subl1 h)]
      | row o _ _ _ => rw [encT] at e; exact absurd (GTree.node.inj e).1 (by cases o <;> decide)
      | big o _ _ _ _ => rw [encT] at e; exact absurd (GTree.node.inj e).1 (by cases o <;> decide)
  | .row o' V t' w', s, h => by
    rw [Tr.le.eq_def]; dsimp only
    rw [encT.eq_def (.row o' V t' w')] at h
    exact Tr.le_step_of h (Tr.le_of V) (Tr.inW_of w') (Wd.le_of w')
  | .big o' V X t' w', s, h => by
    rw [Tr.le.eq_def]; dsimp only
    rw [encT.eq_def (.big o' V X t' w')] at h
    exact Tr.le_step_of h (Tr.le_of V) (Tr.inW_of w') (Wd.le_of w')
theorem Tr.inS_of : ∀ (t : Sp) {s : Tr}, GR (encT s) (encS t) → s.inS t = true
  | .eps, s, h => by
    rw [encS] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · cases m
    · cases s with
      | leaf _ _ => rw [encT] at e; cases e
      | src _ => rw [encT] at e; cases e
      | stub U => rw [encT] at e; lab e
      | row o _ _ _ => rw [encT] at e; exact absurd (GTree.node.inj e).1 (by cases o <;> decide)
      | big o _ _ _ _ => rw [encT] at e; exact absurd (GTree.node.inj e).1 (by cases o <;> decide)
  | .ins i p q, s, h => by
    rw [Tr.inS]
    rw [encS] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact absurd h (tr_no_leaf s (q:=natQ i) (by decide : (3:Fin 8) ≤ 5))
      · rw [Tr.le_of p h]; rfl
      · rw [Tr.le_of q h]; simp
    · cases s with
      | leaf _ _ => rw [encT] at e; cases e
      | src _ => rw [encT] at e; cases e
      | stub U => rw [encT] at e; lab e
      | row o _ _ _ => rw [encT] at e; exact absurd (GTree.node.inj e).1 (by cases o <;> decide)
      | big o _ _ _ _ => rw [encT] at e; exact absurd (GTree.node.inj e).1 (by cases o <;> decide)
theorem Tr.inW_of : ∀ (e : Wd) {s : Tr}, GR (encT s) (encW e) → s.inW e = true
  | .one t, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · obtain rfl := List.mem_singleton.mp m
      · simp [Tr.inS_of t h]
    · exact absurd e (tr_no_wd s (by decide))
  | .put t X, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [Tr.inS_of t h]
      · simp [Tr.le_of X h]
    · exact absurd e (tr_no_wd s (by decide))
  | .sm t X n, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [Tr.inS_of t h]
      · exact absurd h (tr_no_leaf s (smQ_tag _))
    · exact absurd e (tr_no_wd s (by decide))
  | .cat a b, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [Tr.inW_of a h]
      · simp [Tr.inW_of b h]
    · exact absurd e (tr_no_wd s (by decide))
  | .cap _ a, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · obtain rfl := List.mem_singleton.mp m
      · simp [Tr.inW_of a h]
    · exact absurd e (tr_no_wd s (by decide))
  | .inn _ a, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · obtain rfl := List.mem_singleton.mp m
      · simp [Tr.inW_of a h]
    · exact absurd e (tr_no_wd s (by decide))
  | .ptr _ a b, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [Tr.inW_of a h]
      · simp [Tr.inW_of b h]
    · exact absurd e (tr_no_wd s (by decide))
  | .ovr _ a X n, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [Tr.inW_of a h]
      · exact absurd h (tr_no_leaf s (smQ_tag _))
    · exact absurd e (tr_no_wd s (by decide))
  | .nst _ a b d, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · simp [Tr.inW_of a h]
      · simp [Tr.inW_of b h]
      · simp [Tr.inW_of d h]
    · exact absurd e (tr_no_wd s (by decide))
  | .hi _ a N, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact absurd h (tr_no_leaf s ((by decide : (3:Fin 8) ≤ 5)))
      · simp [Tr.inW_of a h]
    · exact absurd e (tr_no_wd s (by decide))
  | .mk _ a p v, s, h => by
    rw [Tr.inW]
    rw [encW] at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact absurd h (tr_no_leaf s (cutQ_tag _ _))
      · simp [Tr.inW_of a h]
    · exact absurd e (tr_no_wd s (by decide))
theorem Sp.le_of : ∀ (t : Sp) {s : Sp}, GR (encS s) (encS t) → s.le t = true
  | .eps, s, h => by
    cases s with
    | eps => rw [Sp.le.eq_def]
    | ins i p q =>
      rw [encS,encS] at h
      rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
      · cases m
      · lab e
  | .ins i' p' q', s, h => by
    rw [Sp.le.eq_def]; dsimp only
    cases s with
    | eps => rfl
    | ins i p q =>
      rw [encS,encS] at h
      rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl
        · exact absurd h node_leaf
        · exact absurd h (no_tr (by decide) _)
        · exact absurd h (no_tr (by decide) _)
      · obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2,h3⟩ := subl3 h
        have h1 : i ≤ i' := by cases h1 with | leaf h => exact h.2.2.2.1
        simp [h1,Tr.le_of p' h2,Tr.le_of q' h3]
theorem Wd.le_of : ∀ (e : Wd) {d : Wd}, GR (encW d) (encW e) → d.le e = true
  | .one t', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.one t')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · obtain rfl := List.mem_singleton.mp m
      · exact absurd h (wd_no_sp d _)
    · cases d with
      | one t =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        have h1 := subl1 h
        simp [Sp.le_of t' h1]
      | _ => rw [encW] at e; lab e
  | .put t' X', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.put t' X')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact absurd h (wd_no_sp d _)
      · exact absurd h (wd_no_tr d _)
    · cases d with
      | put t X =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2⟩ := subl2 h
        simp [Sp.le_of t' h1,Tr.le_of X' h2]
      | _ => rw [encW] at e; lab e
  | .sm t' X' n', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.sm t' X' n')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact absurd h (wd_no_sp d _)
      · exact absurd h (wd_no_leaf d _)
    · cases d with
      | sm t X n =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2⟩ := subl2 h
        have h2 : smLe (smTm n X) (smTm n' X') = true := by cases h2 with | leaf h => exact smQ_le h
        simp [Sp.le_of t' h1,h2]
      | _ => rw [encW] at e; lab e
  | .cat a' b', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.cat a' b')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [Wd.le_of a' h]
      · simp [Wd.le_of b' h]
    · cases d with
      | cat a b =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2⟩ := subl2 h
        simp [Wd.le_of a' h1,Wd.le_of b' h2]
      | _ => rw [encW] at e; lab e
  | .cap t₀ a', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.cap t₀ a')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · obtain rfl := List.mem_singleton.mp m
      · simp [Wd.le_of a' h]
    · cases d with
      | cap _ a =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        have h1 := subl1 h
        simp [Wd.le_of a' h1]
      | _ => rw [encW] at e; lab e
  | .inn t₀ a', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.inn t₀ a')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · obtain rfl := List.mem_singleton.mp m
      · simp [Wd.le_of a' h]
    · cases d with
      | inn _ a =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        have h1 := subl1 h
        simp [Wd.le_of a' h1]
      | _ => rw [encW] at e; lab e
  | .ptr t₀ a' b', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.ptr t₀ a' b')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [Wd.le_of a' h]
      · simp [Wd.le_of b' h]
    · cases d with
      | ptr _ a b =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2⟩ := subl2 h
        simp [Wd.le_of a' h1,Wd.le_of b' h2]
      | _ => rw [encW] at e; lab e
  | .ovr t₀ a' X' n', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.ovr t₀ a' X' n')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · simp [Wd.le_of a' h]
      · exact absurd h (wd_no_leaf d _)
    · cases d with
      | ovr _ a X n =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2⟩ := subl2 h
        have h2 : smLe (smTm n X) (smTm n' X') = true := by cases h2 with | leaf h => exact smQ_le h
        simp [Wd.le_of a' h1,h2]
      | _ => rw [encW] at e; lab e
  | .nst t₀ a' b' c', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.nst t₀ a' b' c')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · simp [Wd.le_of a' h]
      · simp [Wd.le_of b' h]
      · simp [Wd.le_of c' h]
    · cases d with
      | nst _ a b c =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2,h3⟩ := subl3 h
        simp [Wd.le_of a' h1,Wd.le_of b' h2,Wd.le_of c' h3]
      | _ => rw [encW] at e; lab e
  | .hi t₀ a' N', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.hi t₀ a' N')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact absurd h (wd_no_leaf d _)
      · simp [Wd.le_of a' h]
    · cases d with
      | hi _ a N =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2⟩ := subl2 h
        have h1 : N ≤ N' := by cases h1 with | leaf h => exact h.2.2.2.1
        simp [h1,Wd.le_of a' h2]
      | _ => rw [encW] at e; lab e
  | .mk t₀ a' p' v', d, h => by
    rw [Wd.le.eq_def]; dsimp only
    rw [encW.eq_def (.mk t₀ a' p' v')] at h; dsimp only at h
    rcases node_inv h with ⟨c,m,h⟩|⟨ds,e,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact absurd h (wd_no_leaf d _)
      · simp [Wd.le_of a' h]
    · cases d with
      | mk _ a p v =>
        rw [encW] at e
        obtain ⟨_,rfl⟩ := GTree.node.inj e
        obtain ⟨h1,h2⟩ := subl2 h
        have h1 : cutLe (a.dS p) v (a'.dS p') v' = true := by cases h1 with | leaf h => exact cutQ_le h
        simp [h1,Wd.le_of a' h2]
      | _ => rw [encW] at e; lab e
end

/-- **The embedding is a well-quasi-order on all trees.** -/
theorem Tr.le_wqo : WellQuasiOrdered fun s t : Tr => s.le t = true := by
  intro f
  obtain ⟨i,j,l,h⟩ := gTree_wqo 17 LfR.wqo LfR.refl LfR.trans fun n => encT (f n)
  exact ⟨i,j,l,Tr.le_of _ h⟩
/-- The same for words. -/
theorem Wd.le_wqo : WellQuasiOrdered fun d e : Wd => d.le e = true := by
  intro f
  obtain ⟨i,j,l,h⟩ := gTree_wqo 17 LfR.wqo LfR.refl LfR.trans fun n => encW (f n)
  exact ⟨i,j,l,Wd.le_of _ h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tr.le_wqo
