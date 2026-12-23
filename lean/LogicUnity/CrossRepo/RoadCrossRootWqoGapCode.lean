import LogicUnity.CrossRepo.RoadCrossRootWqoGapSeq
import Mathlib.Data.List.Forall2
/-!
# Shapes of nodes with holes, and what is left if one shape is avoided

* `Fo Z`: finite ordered forests, a leaf `lf z` carries `z : Z`, `br t` is a tree with forest `t` above it. `FoR S`: the relation by maps that send the parent of a row to an ancestor of its image.
* `Code`: `const Q | hole | sum | prod | list | top`; `Ob e Z`: the elements with holes filled from `Z`; `rel e S`: the relation; `top` stands for `Fo`.
* `its`: the contents of the holes; `mp`: change them; `rel_mp`, `ob_lift`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

/-- Finite ordered forests with leaves in `Z`. -/
inductive Fo (Z : Type) : Type
  | nil : Fo Z
  | lf : Z → Fo Z → Fo Z
  | br : Fo Z → Fo Z → Fo Z
namespace Fo
variable {X Y Z : Type}
def app : Fo Z → Fo Z → Fo Z
  | nil,G => G
  | lf z r,G => lf z (r.app G)
  | br t r,G => br t (r.app G)
def map (f : X → Z) : Fo X → Fo Z
  | nil => nil
  | lf z r => lf (f z) (r.map f)
  | br t r => br (t.map f) (r.map f)
def items : Fo Z → List Z
  | nil => []
  | lf z r => z :: r.items
  | br t r => t.items ++ r.items
/-- The rows in order: `false` for a leaf, `true` for an inner row. -/
def flat : Fo Z → List Bool
  | nil => []
  | lf _ r => false :: r.flat
  | br t r => true :: (t.flat ++ r.flat)
theorem app_nil (F : Fo Z) : F.app nil = F := by induction F with | nil => rfl | lf z r h => simp [app,h] | br t r _ h => simp [app,h]
theorem app_assoc (F G H : Fo Z) : (F.app G).app H = F.app (G.app H) := by induction F with | nil => rfl | lf z r h => simp [app,h] | br t r _ h => simp [app,h]
theorem map_app (f : X → Z) (F G : Fo X) : (F.app G).map f = (F.map f).app (G.map f) := by induction F with | nil => rfl | lf z r h => simp [app,map,h] | br t r _ h => simp [app,map,h]
theorem items_app (F G : Fo Z) : (F.app G).items = F.items ++ G.items := by induction F with | nil => rfl | lf z r h => simp [app,items,h] | br t r _ h => simp [app,items,h]
theorem flat_app (F G : Fo Z) : (F.app G).flat = F.flat ++ G.flat := by induction F with | nil => rfl | lf z r h => simp [app,flat,h] | br t r _ h => simp [app,flat,h]
theorem map_id (F : Fo Z) : F.map id = F := by induction F with | nil => rfl | lf z r h => simp [map,h] | br t r h' h => simp [map,h,h']
theorem items_map (f : X → Z) (F : Fo X) : (F.map f).items = F.items.map f := by induction F with | nil => rfl | lf z r h => simp [map,items,h] | br t r h' h => simp [map,items,h,h']
theorem lift (f : X → Z) (p : X → Prop) (F : Fo Z) (h : ∀ z ∈ F.items, ∃ x, f x = z ∧ p x) : ∃ G : Fo X, G.map f = F ∧ ∀ x ∈ G.items, p x := by
  induction F with
  | nil => exact ⟨nil,rfl,fun _ q => by cases q⟩
  | lf z r ih =>
    obtain ⟨x,rfl,px⟩ := h z (by simp [items])
    obtain ⟨G,rfl,hG⟩ := ih fun z hz => h z (by simp [items,hz])
    exact ⟨lf x G,rfl,fun y hy => by rcases List.mem_cons.mp hy with rfl|hy; exacts [px,hG _ hy]⟩
  | br t r iht ih =>
    obtain ⟨T,rfl,hT⟩ := iht fun z hz => h z (by simp [items,hz])
    obtain ⟨G,rfl,hG⟩ := ih fun z hz => h z (by simp [items,hz])
    exact ⟨br T G,rfl,fun y hy => by rcases List.mem_append.mp hy with hy|hy; exacts [hT _ hy,hG _ hy]⟩
end Fo
open Fo
variable {X Y Z V W : Type}

/-- **The relation of forests**, for a relation `S` of the leaves. -/
inductive FoR (S : X → Z → Prop) : Fo X → Fo Z → Prop
  | nil (G : Fo Z) : FoR S .nil G
  | skip {F : Fo X} {r : Fo Z} (y : Z) : FoR S F r → FoR S F (.lf y r)
  | lf {x : X} {y : Z} {r : Fo X} {r' : Fo Z} : S x y → FoR S r r' → FoR S (.lf x r) (.lf y r')
  | br {t r₁ r₂ : Fo X} {t' r' : Fo Z} : FoR S (t.app r₁) t' → FoR S r₂ r' → FoR S (.br t (r₁.app r₂)) (.br t' r')
  | split {F₁ F₂ : Fo X} {t r : Fo Z} : FoR S F₁ t → FoR S F₂ r → FoR S (F₁.app F₂) (.br t r)
namespace FoR
variable {S : X → Z → Prop}
theorem into {F : Fo X} {t : Fo Z} (h : FoR S F t) (r : Fo Z) : FoR S F (.br t r) := by
  have := h.split (.nil r) (F₂:=.nil); rwa [app_nil] at this
theorem past {F : Fo X} {r : Fo Z} (h : FoR S F r) (t : Fo Z) : FoR S F (.br t r) := FoR.split (F₁:=.nil) (.nil t) h
theorem br' {t r : Fo X} {t' r' : Fo Z} (h : FoR S t t') (h' : FoR S r r') : FoR S (.br t r) (.br t' r') := by
  exact FoR.br (t:=t) (r₁:=.nil) (r₂:=r) (by rwa [app_nil]) h'
theorem chain {t r : Fo X} {t' : Fo Z} (h : FoR S (t.app r) t') (r' : Fo Z) : FoR S (.br t r) (.br t' r') := by
  have := FoR.br (r₂:=.nil) h (.nil r'); rwa [app_nil] at this
theorem pre {F : Fo X} {G : Fo Z} (h : FoR S F G) (H : Fo Z) : FoR S F (H.app G) := by
  induction H with
  | nil => exact h
  | lf z r ih => exact .skip _ ih
  | br t r _ ih => exact ih.past _
theorem app {A B : Fo X} {A' B' : Fo Z} (h : FoR S A A') (h' : FoR S B B') : FoR S (A.app B) (A'.app B') := by
  induction h with
  | nil G => exact h'.pre G
  | skip y _ ih => exact .skip y ih
  | lf q _ ih => exact .lf q ih
  | br q _ _ ih => rw [Fo.app,app_assoc]; exact .br q ih
  | split q _ _ ih => rw [app_assoc]; exact .split q ih
/-- Transport of the relation of the leaves, asked only for leaves that occur. -/
theorem map {S' : V → W → Prop} {f : X → V} {g : Z → W} {F : Fo X} {G : Fo Z} (h : FoR S F G) :
    (∀ x ∈ F.items, ∀ y ∈ G.items, S x y → S' (f x) (g y)) → FoR S' (F.map f) (G.map g) := by
  induction h with
  | nil G => intro _; exact .nil _
  | skip y _ ih => intro H; exact .skip _ (ih fun x hx z hz => H x hx z (by simp [items,hz]))
  | lf q _ ih => intro H; exact .lf (H _ (by simp [items]) _ (by simp [items]) q) (ih fun x hx z hz => H x (by simp [items,hx]) z (by simp [items,hz]))
  | br q _ ih ih' =>
    intro H
    rw [Fo.map,map_app]
    refine .br ?_ (ih' fun x hx z hz => H x (by simp [items,items_app,hx]) z (by simp [items,hz]))
    rw [← map_app]
    exact ih fun x hx z hz => H x (by simp only [items,items_app,List.mem_append] at hx ⊢; tauto) z (by simp [items,hz])
  | split q _ ih ih' =>
    intro H
    rw [map_app]
    exact .split (ih fun x hx z hz => H x (by simp [items_app,hx]) z (by simp [items,hz])) (ih' fun x hx z hz => H x (by simp [items_app,hx]) z (by simp [items,hz]))
end FoR

/-- **Codes for the shapes of nodes.** -/
inductive Code : Type 1
  | const (Q : Type) (r : Q → Q → Prop) (P : Set Q) : Code
  | hole : Code
  | sum : Code → Code → Code
  | prod : Code → Code → Code
  | list : Code → Code
  | top : Code
/-- The elements of a code, with holes filled from `Z`. -/
def Ob : Code → Type → Type
  | .const _ _ P,_ => {q // q ∈ P}
  | .hole,Z => Z
  | .sum a b,Z => Ob a Z ⊕ Ob b Z
  | .prod a b,Z => Ob a Z × Ob b Z
  | .list a,Z => List (Ob a Z)
  | .top,Z => Fo Z
def its : (e : Code) → Ob e Z → List Z
  | .const _ _ _,_ => []
  | .hole,z => [z]
  | .sum a _,.inl x => its a x
  | .sum _ b,.inr x => its b x
  | .prod a b,(x,y) => its a x ++ its b y
  | .list a,l => (l.map (its a)).flatten
  | .top,F => F.items
def mp (f : X → Z) : (e : Code) → Ob e X → Ob e Z
  | .const _ _ _,q => q
  | .hole,z => f z
  | .sum a _,.inl x => .inl (mp f a x)
  | .sum _ b,.inr x => .inr (mp f b x)
  | .prod a b,(x,y) => (mp f a x,mp f b y)
  | .list a,l => List.map (mp f a) l
  | .top,F => Fo.map f F
def rel (S : X → Z → Prop) : (e : Code) → Ob e X → Ob e Z → Prop
  | .const _ r _,q,q' => r q.1 q'.1
  | .hole,x,z => S x z
  | .sum a _,.inl x,.inl y => rel S a x y
  | .sum _ b,.inr x,.inr y => rel S b x y
  | .sum _ _,.inl _,.inr _ => False
  | .sum _ _,.inr _,.inl _ => False
  | .prod a b,(x,y),(x',y') => rel S a x x' ∧ rel S b y y'
  | .list a,l,l' => List.SublistForall₂ (rel S a) l l'
  | .top,F,G => FoR S F G

theorem mp_id : ∀ (e : Code) (a : Ob e Z), mp id e a = a
  | .const _ _ _,_ => rfl
  | .hole,_ => rfl
  | .sum a _,.inl x => congrArg Sum.inl (mp_id a x)
  | .sum _ b,.inr x => congrArg Sum.inr (mp_id b x)
  | .prod a b,(x,y) => congrArg₂ Prod.mk (mp_id a x) (mp_id b y)
  | .list a,l => by
    change List.map (mp id a) l = l
    rw [show mp id a = id from funext (mp_id a),List.map_id]
  | .top,F => Fo.map_id F
theorem its_mp (f : X → Z) : ∀ (e : Code) (a : Ob e X), its e (mp f e a) = (its e a).map f
  | .const _ _ _,_ => rfl
  | .hole,_ => rfl
  | .sum a _,.inl x => its_mp f a x
  | .sum _ b,.inr x => its_mp f b x
  | .prod a b,(x,y) => by simp only [mp,its,its_mp f a,its_mp f b,List.map_append]
  | .list a,l => by
    induction (l : List (Ob a X)) with
    | nil => rfl
    | cons x l ih =>
      change its a (mp f a x) ++ its (.list a) (mp f (.list a) l) = (its a x ++ its (.list a) l).map f
      rw [ih,its_mp f a x,List.map_append]
  | .top,F => Fo.items_map f F
theorem ob_lift (f : X → Z) (p : X → Prop) : ∀ (e : Code) (a : Ob e Z), (∀ z ∈ its e a, ∃ x, f x = z ∧ p x) → ∃ b : Ob e X, mp f e b = a ∧ ∀ x ∈ its e b, p x
  | .const _ _ _,q,_ => ⟨q,rfl,fun _ h => by cases h⟩
  | .hole,z,h => by
    obtain ⟨x,q,px⟩ := h z (List.mem_singleton.mpr rfl)
    exact ⟨x,q,fun y hy => by rw [List.mem_singleton.mp hy]; exact px⟩
  | .sum a _,.inl x,h => by obtain ⟨b,q,r⟩ := ob_lift f p a x h; exact ⟨.inl b,congrArg Sum.inl q,r⟩
  | .sum _ c,.inr x,h => by obtain ⟨b,q,r⟩ := ob_lift f p c x h; exact ⟨.inr b,congrArg Sum.inr q,r⟩
  | .prod a c,(x,y),h => by
    obtain ⟨b,q,r⟩ := ob_lift f p a x fun z hz => h z (List.mem_append_left _ hz)
    obtain ⟨b',q',r'⟩ := ob_lift f p c y fun z hz => h z (List.mem_append_right _ hz)
    exact ⟨(b,b'),congrArg₂ Prod.mk q q',fun z hz => (List.mem_append.mp hz).elim (r z) (r' z)⟩
  | .list a,l,h => by
    induction (l : List (Ob a Z)) with
    | nil => exact ⟨([] : List _),rfl,fun _ h => by cases h⟩
    | cons x l ih =>
      obtain ⟨b,q,r⟩ := ob_lift f p a x fun z hz => h z (List.mem_append_left _ hz)
      obtain ⟨b',q',r'⟩ := ih fun z hz => h z (List.mem_append_right _ hz)
      exact ⟨(b :: b' : List _),congrArg₂ List.cons q q',fun z hz => (List.mem_append.mp hz).elim (r z) (r' z)⟩
  | .top,F,h => Fo.lift f p F h
theorem sub_map {α β α' β' : Type} {R : α → β → Prop} {R' : α' → β' → Prop} {f : α → α'} {g : β → β'} {l : List α} {l' : List β} (h : List.SublistForall₂ R l l') :
    (∀ x ∈ l, ∀ y ∈ l', R x y → R' (f x) (g y)) → List.SublistForall₂ R' (l.map f) (l'.map g) := by
  induction h with
  | nil => intro _; exact .nil
  | cons q _ ih => intro H; exact .cons (H _ List.mem_cons_self _ List.mem_cons_self q) (ih fun x hx y hy => H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
  | cons_right _ ih => intro H; exact .cons_right (ih fun x hx y hy => H x hx y (List.mem_cons_of_mem _ hy))
theorem rel_mp {S : X → Z → Prop} {S' : V → W → Prop} {f : X → V} {g : Z → W} : ∀ (e : Code) (a : Ob e X) (b : Ob e Z),
    (∀ x ∈ its e a, ∀ y ∈ its e b, S x y → S' (f x) (g y)) → rel S e a b → rel S' e (mp f e a) (mp g e b)
  | .const _ _ _,_,_,_,h => h
  | .hole,_,_,H,h => H _ (List.mem_singleton.mpr rfl) _ (List.mem_singleton.mpr rfl) h
  | .sum a _,.inl x,.inl y,H,h => rel_mp a x y H h
  | .sum _ b,.inr x,.inr y,H,h => rel_mp b x y H h
  | .sum _ _,.inl _,.inr _,_,h => h.elim
  | .sum _ _,.inr _,.inl _,_,h => h.elim
  | .prod a b,(x,y),(x',y'),H,h => ⟨rel_mp a x x' (fun p hp q hq => H p (List.mem_append_left _ hp) q (List.mem_append_left _ hq)) h.1,
      rel_mp b y y' (fun p hp q hq => H p (List.mem_append_right _ hp) q (List.mem_append_right _ hq)) h.2⟩
  | .list a,l,l',H,h => sub_map (R:=rel S a) (R':=rel S' a) h fun x hx y hy q => rel_mp a x y (fun p hp r hr =>
      H p (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hx,hp⟩) r (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hy,hr⟩)) q
  | .top,_,_,H,h => FoR.map h H
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.rel_mp
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.ob_lift
