import LogicUnity.CrossRepo.RoadCrossRootWqoGordNode
import LogicUnity.CrossRepo.RoadCrossRootWqoGapBranch
/-!
# The gap theorem for finite ordered trees with labels in a well-order

`Fr V`: finite ordered forests with an element of `V` at each vertex; `q : V → Λ` is its label in a well-order, `D` a further relation on `V`.
Labels at the vertices of a forest are the same as labels at the edges, each edge taken with the vertex above it; edges to the ground belong to the vertices at the roots.
* `Em q D`: the rules of an embedding that keeps branches apart. **`em_wq`**: it is a well-quasi-order if `D` is one on `V`.
* `GE q D F G f`: `f` maps the vertices of `F` to those of `G`: the order, ancestors in both directions, greatest common ancestors, `D`, and **all labels after the image of the parent and up to the image of a vertex are at least its label**, from the ground on for a root.
* `em_map`: the rules give such a map. **`forest_maps`**: in every infinite sequence of forests an earlier one has such a map to a later one.
* **`kept`**: finitely many labels, which are kept.
* `gs_wq'`: `WqoGap.gs_wq` as a case.

That finite trees with labels from any well-order are well-quasi-ordered under the gap condition is a theorem of I. Kříž (Annals of Mathematics 130, 1989).
-/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGord
open WqoGap (Code Ob its rel Wq Good good_wq good_prod good_all good_list good_hole list_hole)

/-- Finite ordered forests with an element of `V` at each vertex. -/
inductive Fr (V : Type) : Type
  | nil : Fr V
  | cons (v : V) (t r : Fr V) : Fr V
namespace Fr
variable {V : Type}
/-- The vertices. -/
def Pos : Fr V → Type
  | .nil => Empty
  | .cons _ t r => Option (Pos t) ⊕ Pos r
/-- `p` is `q` or on the way from `q` to the ground. -/
def An : (F : Fr V) → Pos F → Pos F → Prop
  | .nil,p,_ => p.elim
  | .cons _ _ _,.inl none,.inl _ => True
  | .cons _ _ _,.inl (some _),.inl none => False
  | .cons _ t _,.inl (some p),.inl (some q) => An t p q
  | .cons _ _ r,.inr p,.inr q => An r p q
  | .cons _ _ _,.inl _,.inr _ => False
  | .cons _ _ _,.inr _,.inl _ => False
/-- `p` comes before `q` in preorder. -/
def Bf : (F : Fr V) → Pos F → Pos F → Prop
  | .nil,p,_ => p.elim
  | .cons _ _ _,.inl _,.inl none => False
  | .cons _ _ _,.inl none,.inl (some _) => True
  | .cons _ t _,.inl (some p),.inl (some q) => Bf t p q
  | .cons _ _ r,.inr p,.inr q => Bf r p q
  | .cons _ _ _,.inl _,.inr _ => True
  | .cons _ _ _,.inr _,.inl _ => False
def val : (F : Fr V) → Pos F → V
  | .nil,p => p.elim
  | .cons v _ _,.inl none => v
  | .cons _ t _,.inl (some p) => val t p
  | .cons _ _ r,.inr p => val r p
def sz : Fr V → ℕ
  | .nil => 0
  | .cons _ t r => sz t+sz r+1
/-- The trees of a forest: the element at the root and the forest above it. -/
def trees : Fr V → List (V × Fr V)
  | .nil => []
  | .cons v t r => (v,t) :: trees r
theorem trees_sz : ∀ (F : Fr V) (a : V × Fr V), a ∈ F.trees → a.2.sz < F.sz
  | .cons v t r,a,m => by
    rcases List.mem_cons.mp m with rfl|m
    · simp only [sz]; omega
    · have := trees_sz r a m; simp only [sz]; omega
end Fr
open Fr
variable {V : Type} {Λ : Type*} [LinearOrder Λ] {q : V → Λ} {D : V → V → Prop}

/-- **The rules**: `nil`; a tree is passed over; a tree goes root to root to a tree; a tree goes deeper into a tree whose root has a label of at least its own. -/
inductive Em (q : V → Λ) (D : V → V → Prop) : Fr V → Fr V → Prop
  | nil (G : Fr V) : Em q D .nil G
  | skip {F r : Fr V} (v : V) (t : Fr V) : Em q D F r → Em q D F (.cons v t r)
  | mat {v v' : V} {t t' r r' : Fr V} : q v ≤ q v' → D v v' → Em q D t t' → Em q D r r' → Em q D (.cons v t r) (.cons v' t' r')
  | deep {v v' : V} {t t' r r' : Fr V} : q v ≤ q v' → Em q D (.cons v t .nil) t' → Em q D r r' → Em q D (.cons v t r) (.cons v' t' r')
theorem Em.refl (h : ∀ v, D v v) : ∀ F, Em q D F F
  | .nil => .nil _
  | .cons v t r => .mat le_rfl (h v) (Em.refl h t) (Em.refl h r)
/-- One tree into another. -/
def Et (q : V → Λ) (D : V → V → Prop) (a b : V × Fr V) : Prop := Em q D (.cons a.1 a.2 .nil) (.cons b.1 b.2 .nil)
theorem Et.cases {v v' : V} {t t' : Fr V} (h : Et q D (v,t) (v',t')) : q v ≤ q v' ∧ (D v v' ∧ Em q D t t' ∨ Em q D (.cons v t .nil) t') := by
  cases h with
  | skip _ _ h => cases h
  | mat a b c _ => exact ⟨a,.inl ⟨b,c⟩⟩
  | deep a b _ => exact ⟨a,.inr b⟩
theorem em_of_trees : ∀ {F G : Fr V}, List.SublistForall₂ (Et q D) F.trees G.trees → Em q D F G := by
  intro F G h
  generalize hx : F.trees = x, hy : G.trees = y at h
  induction h generalizing F G with
  | nil => cases F with
    | nil => exact .nil _
    | cons => cases hx
  | cons h _ ih =>
    cases F with
    | nil => cases hx
    | cons v t r =>
    cases G with
    | nil => cases hy
    | cons v' t' r' =>
    cases hx; cases hy
    obtain ⟨a,⟨b,c⟩|c⟩ := h.cases
    · exact .mat a b c (ih rfl rfl)
    · exact .deep a c (ih rfl rfl)
  | cons_right _ ih =>
    cases G with
    | nil => cases hy
    | cons v' t' r' => cases hy; exact .skip _ _ (ih hx rfl)
theorem em_mem {a b : V × Fr V} (h : Et q D a b) : ∀ F : Fr V, b ∈ F.trees → Em q D (.cons a.1 a.2 .nil) F
  | .cons v t r,m => by
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨x,⟨y,z⟩|z⟩ := h.cases
      · exact .mat x y z (.nil _)
      · exact .deep x z (.nil _)
    · exact .skip _ _ (em_mem h r m)

variable [WellFoundedLT Λ]
/-- Trees are well-quasi-ordered. -/
theorem et_wq (h : Wq D) : Wq (Et q D) := by
  have refl : ∀ v, D v v := fun v => by obtain ⟨_,_,_,r⟩ := h fun _ => v; exact r
  let e : Code := .prod (.const V D Set.univ) (.list .hole)
  let nd : V × Fr V → Ob e (V × Fr V) := fun a => (⟨a.1,trivial⟩,a.2.trees)
  have hm : ∀ a, its e (nd a) = a.2.trees := fun a => (List.nil_append _).trans (list_hole _)
  refine gord (e:=e) (q:=fun a => q a.1) (node:=nd) (sz:=fun a => a.2.sz) (good_prod (good_all h) (good_list good_hole))
    ⟨fun a b m => trees_sz _ _ (by rw [← hm]; exact m),fun a => Em.refl refl _,fun a b w => (Et.cases w).1,fun a b l r => .mat l r.1 (em_of_trees r.2) (.nil _),fun a b c l m w => .deep l (em_mem w _ (by rw [← hm]; exact m)) (.nil _)⟩
/-- **Forests with labels in a well-order are well-quasi-ordered**, for embeddings with the gap condition that keep the order and the branches. -/
theorem em_wq (h : Wq D) : Wq (Em q D) := fun F => by
  obtain ⟨i,j,ij,r⟩ := good_wq (e:=.list .hole) (good_list good_hole) (et_wq (q:=q) h) fun n => (F n).trees
  exact ⟨i,j,ij,em_of_trees r⟩
omit [WellFoundedLT Λ]

/-- **An embedding with the gap condition**, as a map of the vertices. -/
structure GE (q : V → Λ) (D : V → V → Prop) (F G : Fr V) (f : Pos F → Pos G) : Prop where
  bf : ∀ a b, Bf F a b → Bf G (f a) (f b)
  an : ∀ a b, An F a b ↔ An G (f a) (f b)
  mt : ∀ a b x, An G x (f a) → An G x (f b) → ∃ c, An F c a ∧ An F c b ∧ An G x (f c)
  dc : ∀ a, D (val F a) (val G (f a))
  gp : ∀ a x, An G x (f a) → (∀ c, An F c a → c ≠ a → ¬ An G x (f c)) → q (val F a) ≤ q (val G x)
  lb : ∀ a, q (val F a) ≤ q (val G (f a))
theorem em_map {F G : Fr V} (h : Em q D F G) : ∃ f, GE q D F G f := by
  induction h with
  | nil G => exact ⟨fun p => p.elim,⟨fun p => p.elim,fun p => p.elim,fun p => p.elim,fun p => p.elim,fun p => p.elim,fun p => p.elim⟩⟩
  | skip l t _ ih =>
    obtain ⟨f,M⟩ := ih
    refine ⟨fun p => .inr (f p),⟨M.bf,M.an,?_,M.dc,?_,M.lb⟩⟩
    · rintro p q ((_|x)|x) a b
      · exact (show False from a).elim
      · exact (show False from a).elim
      · exact M.mt p q x a b
    · rintro p ((_|x)|x) a b
      · exact (show False from a).elim
      · exact (show False from a).elim
      · exact M.gp p x a b
  | @mat v v' t t' r r' a d _ _ ih ih' =>
    obtain ⟨g,M⟩ := ih; obtain ⟨h,M'⟩ := ih'
    refine ⟨fun p => match p with | .inl none => .inl none | .inl (some p) => .inl (some (g p)) | .inr p => .inr (h p),⟨?_,?_,?_,?_,?_,?_⟩⟩
    · rintro ((_|p)|p) ((_|q)|q) k <;> first | exact k.elim | trivial | exact M.bf p q k | exact M'.bf p q k
    · rintro ((_|p)|p) ((_|q)|q) <;> first | exact Iff.rfl | exact M.an p q | exact M'.an p q
    · rintro ((_|p)|p) ((_|q)|q) ((_|x)|x) k k' <;> first
        | exact k.elim
        | exact k'.elim
        | exact ⟨.inl none,trivial,trivial,trivial⟩
        | (obtain ⟨c,h1,h2,h3⟩ := M.mt p q x k k'; exact ⟨.inl (some c),h1,h2,h3⟩)
        | (obtain ⟨c,h1,h2,h3⟩ := M'.mt p q x k k'; exact ⟨.inr c,h1,h2,h3⟩)
    · rintro ((_|p)|p)
      · exact d
      · exact M.dc p
      · exact M'.dc p
    · rintro ((_|p)|p) ((_|x)|x) k H
      · exact a
      · exact k.elim
      · exact k.elim
      · exact (H (.inl none) trivial (fun h => by cases h) trivial).elim
      · exact M.gp p x k fun c h1 h2 => H (.inl (some c)) h1 fun h => h2 (by cases h; rfl)
      · exact k.elim
      · exact k.elim
      · exact k.elim
      · exact M'.gp p x k fun c h1 h2 => H (.inr c) h1 fun h => h2 (by cases h; rfl)
    · rintro ((_|p)|p)
      · exact a
      · exact M.lb p
      · exact M'.lb p
  | @deep v v' t t' r r' a _ _ ih ih' =>
    obtain ⟨g,M⟩ := ih; obtain ⟨h,M'⟩ := ih'
    refine ⟨fun p => match p with | .inl p => .inl (some (g (.inl p))) | .inr p => .inr (h p),⟨?_,?_,?_,?_,?_,?_⟩⟩
    · rintro (p|p) (q|q) k
      · exact M.bf (.inl p) (.inl q) (by rcases p with _|p <;> rcases q with _|q <;> exact k)
      · trivial
      · exact k.elim
      · exact M'.bf p q k
    · rintro (p|p) (q|q)
      · refine Iff.trans ?_ (M.an (.inl p) (.inl q))
        rcases p with _|p <;> rcases q with _|q <;> exact Iff.rfl
      · rcases p with _|p <;> exact Iff.rfl
      · exact Iff.rfl
      · exact M'.an p q
    · rintro (p|p) (q|q) ((_|x)|x) k k'
      · exact ⟨.inl none,trivial,trivial,trivial⟩
      · obtain ⟨c|c,h1,h2,h3⟩ := M.mt (.inl p) (.inl q) x k k'
        · refine ⟨.inl c,?_,?_,h3⟩
          · rcases c with _|c <;> rcases p with _|p <;> exact h1
          · rcases c with _|c <;> rcases q with _|q <;> exact h2
        · exact c.elim
      all_goals first
        | exact k.elim
        | exact k'.elim
        | (obtain ⟨c,h1,h2,h3⟩ := M'.mt p q x k k'; exact ⟨.inr c,h1,h2,h3⟩)
    · rintro ((_|p)|p)
      · exact M.dc (.inl none)
      · exact M.dc (.inl (some p))
      · exact M'.dc p
    · rintro (p|p) ((_|x)|x) k H
      · rcases p with _|p
        · exact a
        · exact (H (.inl none) trivial (fun h => by cases h) trivial).elim
      · have := M.gp (.inl p) x k fun c h1 h2 => by
          rcases c with c|c
          · exact H (.inl c) (by rcases c with _|c <;> rcases p with _|p <;> exact h1) fun h => h2 (by cases h; rfl)
          · exact c.elim
        rcases p with _|p <;> exact this
      · exact k.elim
      · exact k.elim
      · exact k.elim
      · exact M'.gp p x k fun c h1 h2 => H (.inr c) h1 fun h => h2 (by cases h; rfl)
    · rintro ((_|p)|p)
      · exact M.lb (.inl none)
      · exact M.lb (.inl (some p))
      · exact M'.lb p

/-- **The gap theorem for finite ordered forests with labels in a well-order**, for maps. -/
theorem forest_maps [WellFoundedLT Λ] (q : V → Λ) (h : Wq D) (F : ℕ → Fr V) : ∃ i j f, i < j ∧ GE q D (F i) (F j) f := by
  obtain ⟨i,j,ij,r⟩ := em_wq (q:=q) h F
  obtain ⟨f,M⟩ := em_map r
  exact ⟨i,j,f,ij,M⟩

/-- **Finitely many labels that are kept.** A tree with labels at the vertices is a label `k i` at the root and a forest `F i` above it. The root goes to the root, every label is kept, the order of the children and the
branches are kept, and every vertex strictly between the images of `u` and of its child `v` has at least the label of `v` (`GE.gp`).

This is H. Friedman's theorem on trees with `n` labels (published by S. Simpson, 1985; here after the statement in A. Freund, arXiv 2003.02714, introduction), with two additions that belong to our setting: the children are ordered and their order is kept,
and the root goes to the root. In Friedman's strong condition the root may go higher, if all labels below its image are at least its own; root to root is a special case of that. If the labels may grow instead, there is no bound on them needed (`forest_maps`);
if they have to be kept, it is false for infinitely many labels (`WqoGap.gap_eq_bad`). -/
theorem kept {L : Type} [LinearOrder L] [Finite L] (k : ℕ → L) (F : ℕ → Fr L) : ∃ i j f, i < j ∧ k i = k j ∧ GE id Eq (F i) (F j) f := by
  have eq : Wq (Eq : L → L → Prop) := fun f => by
    obtain ⟨i,j,ij,h⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases Nat.lt_or_gt_of_ne ij with w|w
    · exact ⟨i,j,w,h⟩
    · exact ⟨j,i,w,h.symm⟩
  obtain ⟨g,gm,hg⟩ := (eq.on (P:=Set.univ)).hom k fun _ => trivial
  obtain ⟨i,j,f,ij,M⟩ := forest_maps id eq fun n => F (g n)
  exact ⟨_,_,f,gm ij,hg i j ij,M⟩

/-! ## The case of `gs_wq` -/
def ofTn : WqoGap.Tn → Fr ℕ
  | .nil => .nil
  | .cons l t r => .cons l (ofTn t) (ofTn r)
theorem gs_of_em : ∀ {F G : Fr ℕ}, Em id (fun _ _ => True) F G → ∀ {A B : WqoGap.Tn}, ofTn A = F → ofTn B = G → WqoGap.Gs A B := by
  intro F G h
  induction h with
  | nil G => intro A B a _; cases A with
    | nil => exact .nil _
    | cons => cases a
  | skip v t _ ih => intro A B a b; cases B with
    | nil => cases b
    | cons => cases b; exact .skip _ _ (ih a rfl)
  | mat l _ _ _ ih ih' => intro A B a b; cases A with
    | nil => cases a
    | cons => cases B with
      | nil => cases b
      | cons => cases a; cases b; exact .mat l (ih rfl rfl) (ih' rfl rfl)
  | deep l _ _ ih ih' => intro A B a b; cases A with
    | nil => cases a
    | cons => cases B with
      | nil => cases b
      | cons => cases a; cases b; exact .deep l (ih (A:=.cons _ _ .nil) rfl rfl) (ih' rfl rfl)
/-- `WqoGap.gs_wq` as a case of `em_wq`. -/
theorem gs_wq' : Wq WqoGap.Gs := fun F => by
  obtain ⟨i,j,ij,r⟩ := em_wq (q:=(id : ℕ → ℕ)) (D:=fun _ _ => True) (fun _ => ⟨0,1,by omega,trivial⟩) fun n => ofTn (F n)
  exact ⟨i,j,ij,gs_of_em r rfl rfl⟩
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGord

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.em_wq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.forest_maps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.kept
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.gs_wq'
