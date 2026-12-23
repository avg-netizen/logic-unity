import LogicUnity.CrossRepo.RoadCrossRootWqoGapNest
import Mathlib.Data.ENat.Basic
/-!
# Finite ordered trees with edge labels in `ℕ ∪ {⊤}`

* `fo_wq`: if `Y` is well-quasi-ordered, so are the forests `Fo Y` with leaves in `Y`. `good_top'`: the code `top` is good.
* `Tr`: finite ordered forests with a label in `ℕ∞` at each edge. `Gp`: the rules of an embedding with gap condition. **`gp_wq`**: `Gp` is a well-quasi-order.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGap
open Fo
section
variable {Y : Type} {r : Y → Y → Prop}
/-- A forest as a list of items. -/
def toL : Fo Y → List (Item (Fo Y) Y)
  | .nil => []
  | .lf y F => .inl y :: toL F
  | .br t F => .inr (0,t) :: toL F
def sgF : Item (Fo Y) Y → Fo Y
  | .inl y => .lf y .nil
  | .inr p => .br p.2 .nil
def foSz : Fo Y → ℕ
  | .nil => 0
  | .lf _ F => foSz F+1
  | .br t F => foSz t+foSz F+1
def unL : List (Item (Fo Y) Y) → Fo Y
  | [] => .nil
  | x :: l => (sgF x).app (unL l)
theorem unL_toL : ∀ F : Fo Y, unL (toL F) = F
  | .nil => rfl
  | .lf y F => congrArg (Fo.lf y) (unL_toL F)
  | .br t F => congrArg (Fo.br t) (unL_toL F)
theorem unL_mem {x : Item (Fo Y) Y} {F : Fo Y} (h : FoR r F (sgF x)) : ∀ l, x ∈ l → FoR r F (unL l)
  | y :: l,m => by
    rcases List.mem_cons.mp m with rfl|m
    · have := h.app (.nil (unL l)) (B:=.nil); rwa [app_nil] at this
    · exact (unL_mem h l m).pre _
theorem its_hole {A : Type} : ∀ l : List A, its (.list .hole) l = l
  | [] => rfl
  | x :: l => congrArg (x :: ·) (its_hole l)
/-- **Forests with well-quasi-ordered leaves.** -/
theorem fo_wq (h : Wq r) : Wq (FoR r) := by
  refine nest (good_list good_hole) (h.on (P:=Set.univ)) (Fo Y) toL foSz (FoR r) ⟨?_,fun _ _ _ => trivial,?_⟩
  · intro a l b m
    rw [its_hole] at m
    induction a with
    | nil => cases m
    | lf y F ih => have := ih (by simpa [toL] using m); simp only [foSz]; omega
    | br t F _ ih =>
      rcases List.mem_cons.mp m with m|m
      · cases m; simp only [foSz]; omega
      · have := ih m; simp only [foSz]; omega
  · intro a b q
    have one : ∀ x y, IR (.list .hole) r toL (FoR r) x y → FoR r (sgF x) (sgF y) := by
      intro x y h
      induction h with
      | leaf q => exact .lf q (.nil _)
      | edge _ q => exact .br' q (.nil _)
      | @deep x z l' b m _ _ ih =>
        rw [its_hole] at m
        have := unL_mem ih _ m
        rw [unL_toL] at this
        exact this.into _
    replace q : List.SublistForall₂ (IR (.list .hole) r toL (FoR r)) (toL a) (toL b) := q
    rw [← unL_toL a,← unL_toL b]
    generalize toL a = x, toL b = y at q
    induction q with
    | nil => exact .nil _
    | cons q _ ih => exact (one _ _ q).app ih
    | cons_right _ ih => exact ih.pre _
theorem good_top' : Good .top := good_top fun _ _ h => fo_wq h
end

/-- Finite ordered forests; each edge has a label. -/
inductive Tr : Type
  | nil : Tr
  | cons (l : ℕ∞) (t r : Tr) : Tr
namespace Tr
def app : Tr → Tr → Tr
  | nil,G => G
  | cons l t r,G => cons l t (r.app G)
theorem app_nil (F : Tr) : F.app nil = F := by induction F with | nil => rfl | cons l t r _ h => simp [app,h]
theorem app_assoc (F G H : Tr) : (F.app G).app H = F.app (G.app H) := by induction F with | nil => rfl | cons l t r _ h => simp [app,h]
/-- The edges at the root have labels of at most `L`. -/
def Le : Tr → ℕ∞ → Prop
  | nil,_ => True
  | cons l _ r,L => l ≤ L ∧ r.Le L
theorem le_top : ∀ F : Tr, F.Le ⊤
  | nil => trivial
  | cons _ _ r => ⟨_root_.le_top,r.le_top⟩
def sz : Tr → ℕ
  | nil => 0
  | cons _ t r => t.sz+r.sz+1
end Tr
open Tr
/-- **The rules of an embedding with gap condition**: nothing; the first tree goes to the first tree and takes some of its neighbours along; some trees go into the first tree. -/
inductive Gp : Tr → Tr → Prop
  | nil (G : Tr) : Gp .nil G
  | chain {l l' : ℕ∞} {t r₁ r₂ t' r' : Tr} : l ≤ l' → r₁.Le l' → Gp (t.app r₁) t' → Gp r₂ r' → Gp (.cons l t (r₁.app r₂)) (.cons l' t' r')
  | split {l' : ℕ∞} {F₁ F₂ t r : Tr} : F₁.Le l' → Gp F₁ t → Gp F₂ r → Gp (F₁.app F₂) (.cons l' t r)
namespace Gp
theorem past {F r : Tr} (h : Gp F r) (l : ℕ∞) (t : Tr) : Gp F (.cons l t r) := Gp.split (F₁:=.nil) trivial (.nil t) h
theorem into {F t : Tr} {l : ℕ∞} (h : Gp F t) (q : F.Le l) (r : Tr) : Gp F (.cons l t r) := by
  have := Gp.split (F₂:=.nil) q h (.nil r); rwa [Tr.app_nil] at this
theorem mat {l l' : ℕ∞} {t r t' r' : Tr} (q : l ≤ l') (h : Gp t t') (h' : Gp r r') : Gp (.cons l t r) (.cons l' t' r') :=
  Gp.chain (r₁:=.nil) (r₂:=r) q trivial (by rwa [Tr.app_nil]) h'
theorem pre {F G : Tr} (h : Gp F G) (H : Tr) : Gp F (H.app G) := by
  induction H with
  | nil => exact h
  | cons l t r _ ih => exact ih.past _ _
theorem app {A B A' B' : Tr} (h : Gp A A') (h' : Gp B B') : Gp (A.app B) (A'.app B') := by
  induction h with
  | nil G => exact h'.pre G
  | chain a b c _ _ ih => rw [Tr.app,Tr.app_assoc]; exact .chain a b c ih
  | split a b _ _ ih => rw [Tr.app_assoc]; exact .split a b ih
end Gp

open Classical in
/-- The part of a forest with edges `⊤` at the root; finite labels are holes. -/
noncomputable def toF : Tr → Fo (Item Tr Empty)
  | .nil => .nil
  | .cons l t r => if l = ⊤ then .br (toF t) (toF r) else .lf (.inr (l.toNat,t)) (toF r)
def sgT : Item Tr Empty → Tr
  | .inl r => r.elim
  | .inr p => .cons (p.1 : ℕ∞) p.2 .nil
def unF : Fo (Item Tr Empty) → Tr
  | .nil => .nil
  | .lf x r => (sgT x).app (unF r)
  | .br t r => .cons ⊤ (unF t) (unF r)
theorem unF_toF : ∀ F, unF (toF F) = F
  | .nil => rfl
  | .cons l t r => by
    unfold toF
    by_cases c : l = ⊤
    · rw [if_pos c,unF,unF_toF t,unF_toF r,c]
    · rw [if_neg c,unF,unF_toF r]
      change Tr.cons ((l.toNat : ℕ) : ℕ∞) t r = _
      rw [ENat.coe_toNat c]
theorem unF_app : ∀ F G, unF (F.app G) = (unF F).app (unF G)
  | .nil,_ => rfl
  | .lf x r,G => by rw [Fo.app,unF,unF,unF_app r G,Tr.app_assoc]
  | .br t r,G => by rw [Fo.app,unF,unF,unF_app r G]; rfl
theorem unF_mem {x : Item Tr Empty} {F : Tr} (h : Gp F (sgT x)) : ∀ G : Fo (Item Tr Empty), x ∈ G.items → Gp F (unF G)
  | .lf y r,m => by
    rcases List.mem_cons.mp m with rfl|m
    · have := h.app (.nil (unF r)) (B:=.nil); rwa [Tr.app_nil] at this
    · exact (unF_mem h r m).pre _
  | .br t r,m => by
    rcases List.mem_append.mp m with m|m
    · exact (unF_mem h t m).into (Tr.le_top _) _
    · exact (unF_mem h r m).past _ _
theorem toF_sz : ∀ (F : Tr) (l : ℕ) (b : Tr), .inr (l,b) ∈ (toF F).items → b.sz < F.sz
  | .nil,_,_,m => by cases m
  | .cons l t r,l',b,m => by
    unfold toF at m
    by_cases c : l = ⊤
    · rw [if_pos c] at m
      rcases List.mem_append.mp m with m|m
      · have := toF_sz t _ _ m; simp only [Tr.sz]; omega
      · have := toF_sz r _ _ m; simp only [Tr.sz]; omega
    · rw [if_neg c] at m
      rcases List.mem_cons.mp m with m|m
      · cases m; simp only [Tr.sz]; omega
      · have := toF_sz r _ _ m; simp only [Tr.sz]; omega
/-- **Embeddings with gap condition: a well-quasi-order** on the finite ordered forests with labels in `ℕ ∪ {⊤}`. -/
theorem gp_wq : Wq Gp := by
  refine nest (R:=Empty) (rR:=fun _ _ => True) (P:=Set.univ) good_top' (fun f _ => (f 0).elim) Tr toF Tr.sz Gp ⟨toF_sz,fun _ _ _ => trivial,?_⟩
  intro a b q
  have one : ∀ x y, IR .top (fun _ _ => True) toF Gp x y → Gp (sgT x) (sgT y) := by
    intro x y h
    induction h with
    | leaf q => rename_i r _; exact r.elim
    | edge p q => exact .mat (Nat.cast_le.mpr p) q (.nil _)
    | @deep x z l' b m o _ ih =>
      have := unF_mem ih _ m
      rw [unF_toF] at this
      refine this.into ?_ _
      rcases x with x|x
      · exact x.elim
      · exact ⟨Nat.cast_le.mpr o,trivial⟩
  replace q : FoR (IR .top (fun _ _ => True) toF Gp) (toF a) (toF b) := q
  rw [← unF_toF a,← unF_toF b]
  generalize toF a = x, toF b = y at q
  induction q with
  | nil => exact .nil _
  | skip y _ ih => exact ih.pre _
  | lf q _ ih => exact (one _ _ q).app ih
  | br _ _ ih ih' =>
    rw [unF_app] at ih
    rw [unF,unF_app]
    exact .chain le_rfl (Tr.le_top _) ih ih'
  | split _ _ ih ih' => rw [unF_app]; exact .split (Tr.le_top _) ih ih'
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.gp_wq
