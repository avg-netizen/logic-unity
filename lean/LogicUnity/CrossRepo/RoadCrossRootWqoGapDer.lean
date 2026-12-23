import LogicUnity.CrossRepo.RoadCrossRootWqoGapCode
/-!
# What is left of a shape if one element is avoided

* `der e K Y`: a code that covers the elements that do not lie above `K` (it may contain others), where only a full hole counts; other holes carry elements of `Y`. **`der_cover`**: every such element comes from `der`. **`der_rel`**: the map back `bk` keeps the relation; `bk_its`: and the holes.
* **`Good e`**: every `der e K Y` is good. Closed under all codes with well-quasi-ordered constants (`good_const`, `good_sum`, `good_prod`, `good_list`), and `good_top` if `Fo Y` is well-quasi-ordered for every `Y`.
* `good_wq`: the elements of a good code are well-quasi-ordered if the contents of the holes are.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGap
open Fo
variable {X Z : Type}

/-- Forests that do not take up the word `w`. -/
def word (Y : Type) (r : Y → Y → Prop) : List Bool → Code
  | [] => .const Empty (fun _ _ => True) Set.univ
  | true :: w => .list (.sum .hole (word Y r w))
  | false :: w => .sum (.const (Fo Y) (FoR r) Set.univ)
      (.prod (.list (.prod (.const (Fo Y) (FoR r) Set.univ) (word Y r w))) (.prod (.const (Fo Y) (FoR r) Set.univ) (.prod .hole (word Y r w))))
/-- **The residue of a shape.** -/
def der (Y : Type) (r : Y → Y → Prop) : (e : Code) → Ob e X → Code
  | .const Q s P,k => .const Q s (P ∩ {q | ¬ s k.1 q})
  | .hole,_ => .const Y r Set.univ
  | .sum a b,.inl k => .sum (der Y r a k) b
  | .sum a b,.inr k => .sum a (der Y r b k)
  | .prod a b,(k,k') => .sum (.prod (der Y r a k) b) (.prod a (der Y r b k'))
  | .list a,l => List.foldr (fun k c => .sum (.list (der Y r a k)) (.prod (.list (der Y r a k)) (.prod a c))) (.const Empty (fun _ _ => True) Set.univ) l
  | .top,K => word Y r (flat K)

section
variable {Y : Type} {r : Y → Y → Prop} (i : Y → Z)
/-- The code for lists, by itself. -/
def derL (Y : Type) (r : Y → Y → Prop) (a : Code) (l : List (Ob a X)) : Code := der Y r (.list a) l

def wbk : (w : List Bool) → Ob (word Y r w) Z → Fo Z
  | [],q => q.1.elim
  | true :: w,l => List.foldr (fun (x : Z ⊕ Ob (word Y r w) Z) acc => match x with | .inl z => .lf z acc | .inr t => .br (wbk w t) acc) .nil l
  | false :: _,.inl q => q.1.map i
  | false :: w,.inr (p,l,z,t) => List.foldr (fun (x : {q : Fo Y // q ∈ Set.univ} × Ob (word Y r w) Z) acc => (x.1.1.map i).app (.br acc (wbk w x.2))) ((l.1.map i).app (.lf z (wbk w t))) p
def bkl (a : Code) (g : (k : Ob a X) → Ob (der Y r a k) Z → Ob a Z) : (l : List (Ob a X)) → Ob (derL Y r a l) Z → List (Ob a Z)
  | [],q => q.1.elim
  | k :: _,.inl x => List.map (g k) x
  | k :: l,.inr (x,y,z) => List.map (g k) x ++ y :: bkl a g l z
/-- **The map back.** -/
def bk : (e : Code) → (K : Ob e X) → Ob (der Y r e K) Z → Ob e Z
  | .const _ _ _,_,q => ⟨q.1,q.2.1⟩
  | .hole,_,y => i y.1
  | .sum a _,.inl k,.inl x => .inl (bk a k x)
  | .sum _ _,.inl _,.inr x => .inr x
  | .sum _ _,.inr _,.inl x => .inl x
  | .sum _ b,.inr k,.inr x => .inr (bk b k x)
  | .prod a _,(k,_),.inl (x,y) => (bk a k x,y)
  | .prod _ b,(_,k),.inr (x,y) => (x,bk b k y)
  | .list a,l,x => bkl a (bk a) l x
  | .top,K,x => wbk i (flat K) x
end

/-! ## The map back keeps the relation -/
section
variable {Y : Type} {r : Y → Y → Prop} {i : Y → Z} {S : Z → Z → Prop}
theorem wbk_rel (H : ∀ y y', r y y' → S (i y) (i y')) : ∀ (w : List Bool) (a b : Ob (word Y r w) Z), rel S (word Y r w) a b → FoR S (wbk i w a) (wbk i w b)
  | [],q,_,_ => q.1.elim
  | true :: w,l,l',h => by
    have ih := wbk_rel H w
    replace h : List.SublistForall₂ (rel S (.sum .hole (word Y r w))) l l' := h
    induction h with
    | nil => exact .nil _
    | @cons x y l l' q _ ih' =>
      rcases x with x|x <;> rcases y with y|y
      · exact .lf q ih'
      · exact q.elim
      · exact q.elim
      · exact .br' (ih _ _ q) ih'
    | @cons_right y l l' _ ih' =>
      rcases y with y|y
      · exact .skip _ ih'
      · exact ih'.past _
  | false :: _,.inl q,.inl q',h => FoR.map (S:=r) h fun x _ y _ => H x y
  | false :: _,.inl _,.inr _,h => h.elim
  | false :: _,.inr _,.inl _,h => h.elim
  | false :: w,.inr (p,l,z,t),.inr (p',l',z',t'),h => by
    have ih := wbk_rel H w
    obtain ⟨hp,hl,hz,ht⟩ := h
    replace hp : List.SublistForall₂ (rel S (.prod (.const (Fo Y) (FoR r) Set.univ) (word Y r w))) p p' := hp
    have base : FoR S ((l.1.map i).app (.lf z (wbk i w t))) ((l'.1.map i).app (.lf z' (wbk i w t'))) :=
      (FoR.map (S:=r) hl fun x _ y _ => H x y).app (.lf hz (ih _ _ ht))
    change FoR S (List.foldr _ _ p) (List.foldr _ _ p')
    generalize (l.1.map i).app (.lf z (wbk i w t)) = A at *
    generalize (l'.1.map i).app (.lf z' (wbk i w t')) = B at *
    induction hp with
    | nil => rename_i q; induction q with
      | nil => exact base
      | cons x q ih' => exact (ih'.into _).pre _
    | cons q _ ih' => exact (FoR.map (S:=r) q.1 fun x _ y _ => H x y).app (.br' ih' (ih _ _ q.2))
    | cons_right _ ih' => exact (ih'.into _).pre _
theorem sub_app {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β} (h : List.SublistForall₂ R l₁ m₁) (h' : List.SublistForall₂ R l₂ m₂) : List.SublistForall₂ R (l₁++l₂) (m₁++m₂) := by
  induction h with
  | nil => rename_i q; induction q with
    | nil => exact h'
    | cons x q ih => exact .cons_right ih
  | cons q _ ih => exact .cons q ih
  | cons_right _ ih => exact .cons_right ih
mutual
theorem der_rel (H : ∀ y y', r y y' → S (i y) (i y')) : ∀ (e : Code) (K : Ob e X) (a b : Ob (der Y r e K) Z), rel S (der Y r e K) a b → rel S e (bk i e K a) (bk i e K b)
  | .const _ _ _,_,_,_,h => h
  | .hole,_,y,y',h => H _ _ h
  | .sum a _,.inl k,.inl x,.inl y,h => der_rel H a k x y h
  | .sum _ _,.inl _,.inr _,.inr _,h => h
  | .sum _ _,.inl _,.inl _,.inr _,h => h.elim
  | .sum _ _,.inl _,.inr _,.inl _,h => h.elim
  | .sum _ _,.inr _,.inl _,.inl _,h => h
  | .sum _ b,.inr k,.inr x,.inr y,h => der_rel H b k x y h
  | .sum _ _,.inr _,.inl _,.inr _,h => h.elim
  | .sum _ _,.inr _,.inr _,.inl _,h => h.elim
  | .prod a _,(k,_),.inl (x,y),.inl (x',y'),h => ⟨der_rel H a k x x' h.1,h.2⟩
  | .prod _ b,(_,k),.inr (x,y),.inr (x',y'),h => ⟨h.1,der_rel H b k y y' h.2⟩
  | .prod _ _,(_,_),.inl _,.inr _,h => h.elim
  | .prod _ _,(_,_),.inr _,.inl _,h => h.elim
  | .list a,l,x,y,h => derl_rel H a l x y h
  | .top,K,x,y,h => wbk_rel H (flat K) x y h
theorem derl_rel (H : ∀ y y', r y y' → S (i y) (i y')) (a : Code) : ∀ (l : List (Ob a X)) (x y : Ob (derL Y r a l) Z), rel S (derL Y r a l) x y → List.SublistForall₂ (rel S a) (bkl a (bk i a) l x) (bkl a (bk i a) l y)
  | [],q,_,_ => q.1.elim
  | k :: _,.inl x,.inl y,h => sub_map (R:=rel S (der Y r a k)) h fun x _ y _ q => der_rel H a k x y q
  | _ :: _,.inl _,.inr _,h => h.elim
  | _ :: _,.inr _,.inl _,h => h.elim
  | k :: l,.inr (x,y,z),.inr (x',y',z'),h => sub_app (sub_map (R:=rel S (der Y r a k)) h.1 fun x _ y _ q => der_rel H a k x y q) (.cons h.2.1 (derl_rel H a l z z' h.2.2))
end
end

/-! ## The holes of the residue are holes of the element -/
section
variable {Y : Type} {r : Y → Y → Prop} (i : Y → Z)
theorem wbk_its : ∀ (w : List Bool) (a : Ob (word Y r w) Z), ∀ z ∈ its (word Y r w) a, z ∈ (wbk i w a).items
  | [],q => q.1.elim
  | true :: w,l => by
    have ih := wbk_its w
    induction (l : List (Z ⊕ Ob (word Y r w) Z)) with
    | nil => intro z h; cases h
    | cons x l ih' =>
      intro z h
      rcases List.mem_append.mp (show z ∈ its (.sum .hole (word Y r w)) x ++ its (.list (.sum .hole (word Y r w))) l from h) with h1|h1
      · rcases x with x|x
        · rw [List.mem_singleton.mp h1]; exact List.mem_cons_self
        · exact List.mem_append_left _ (ih _ _ h1)
      · clear h
        rcases x with x|x
        · exact List.mem_cons_of_mem _ (ih' _ h1)
        · exact List.mem_append_right _ (ih' _ h1)
  | false :: _,.inl _ => fun _ h => by cases h
  | false :: w,.inr (p,l,z,t) => by
    have ih := wbk_its w
    intro v h
    have base : v = z ∨ v ∈ its (word Y r w) t → v ∈ ((l.1.map i).app (.lf z (wbk i w t))).items := fun h => by
      rw [items_app]
      refine List.mem_append_right _ ?_
      rcases h with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    change v ∈ Fo.items (List.foldr _ _ p)
    replace h : v ∈ its (.list (.prod (.const (Fo Y) (FoR r) Set.univ) (word Y r w))) p ∨ v = z ∨ v ∈ its (word Y r w) t := by
      rcases List.mem_append.mp h with h|h
      · exact .inl h
      · rcases List.mem_append.mp h with h|h
        · cases h
        · rcases List.mem_append.mp h with h|h
          · exact .inr (.inl (List.mem_singleton.mp h))
          · exact .inr (.inr h)
    generalize (l.1.map i).app (.lf z (wbk i w t)) = A at *
    induction (p : List ({q : Fo Y // q ∈ Set.univ} × Ob (word Y r w) Z)) with
    | nil => exact base (h.resolve_left fun h => by cases h)
    | cons x p ih' =>
      change v ∈ ((x.1.1.map i).app (.br _ (wbk i w x.2))).items
      rw [items_app]
      refine List.mem_append_right _ ?_
      rcases h with h|h
      · rcases List.mem_append.mp (show v ∈ (its (.const (Fo Y) (FoR r) Set.univ) x.1 ++ its (word Y r w) x.2) ++ its (.list (.prod (.const (Fo Y) (FoR r) Set.univ) (word Y r w))) p from h) with h|h
        · exact List.mem_append_right _ (ih _ _ ((List.mem_append.mp h).resolve_left fun h => by cases h))
        · exact List.mem_append_left _ (ih' (.inl h))
      · exact List.mem_append_left _ (ih' (.inr h))
theorem its_map {a a' : Code} {g : Ob a Z → Ob a' Z} (H : ∀ x, ∀ z ∈ its a x, z ∈ its a' (g x)) (l : List (Ob a Z)) : ∀ z ∈ its (.list a) l, z ∈ its (.list a') (List.map g l) := by
  intro z h
  obtain ⟨_,h1,h2⟩ := List.mem_flatten.mp h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h1
  exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (List.mem_map_of_mem hx),H _ _ h2⟩
theorem its_app {a : Code} (l l' : List (Ob a Z)) : its (.list a) (l++l' : List _) = its (.list a) l ++ its (.list a) l' := by
  change ((l++l').map (its a)).flatten = _; rw [List.map_append,List.flatten_append]; rfl
mutual
theorem bk_its : ∀ (e : Code) (K : Ob e X) (a : Ob (der Y r e K) Z), ∀ z ∈ its _ a, z ∈ its e (bk i e K a)
  | .const _ _ _,_,_ => fun _ h => h
  | .hole,_,_ => fun _ h => by cases h
  | .sum a _,.inl k,.inl x => bk_its a k x
  | .sum _ _,.inl _,.inr _ => fun _ h => h
  | .sum _ _,.inr _,.inl _ => fun _ h => h
  | .sum _ b,.inr k,.inr x => bk_its b k x
  | .prod a _,(k,_),.inl (x,y) => fun z h => List.mem_append.mpr ((List.mem_append.mp h).imp (bk_its a k x z) id)
  | .prod _ b,(_,k),.inr (x,y) => fun z h => List.mem_append.mpr ((List.mem_append.mp h).imp id (bk_its b k y z))
  | .list a,l,x => bkl_its a l x
  | .top,K,x => wbk_its i (flat K) x
theorem bkl_its (a : Code) : ∀ (l : List (Ob a X)) (x : Ob (derL Y r a l) Z), ∀ z ∈ its (derL Y r a l) x, z ∈ its (.list a) (bkl a (bk i a) l x)
  | [],q => q.1.elim
  | k :: _,.inl x => its_map (a:=der Y r a k) (bk_its a k) x
  | k :: l,.inr (x,y,z) => fun v h => by
    change v ∈ its (.list a) (List.map (bk i a k) x ++ y :: bkl a (bk i a) l z : List _)
    rw [its_app]
    refine List.mem_append.mpr ((List.mem_append.mp h).imp (its_map (a:=der Y r a k) (bk_its a k) x v) fun h => ?_)
    exact List.mem_append.mpr ((List.mem_append.mp h).imp id (bkl_its a l z v))
end
end

/-! ## Every element that avoids `K` comes from the residue -/
section
variable {Y : Type} {r : Y → Y → Prop} {i : Y → Z} {full : Z → Prop}
theorem fo_low (F : Fo Z) (h : ∀ z ∈ F.items, ∃ y, i y = z) : ∃ A : Fo Y, A.map i = F := (Fo.lift i (fun _ => True) F fun z hz => (h z hz).imp fun _ q => ⟨q,trivial⟩).imp fun _ q => q.1
/-- A forest takes up the word `w`. -/
def Tk (X : Type) (full : Z → Prop) (w : List Bool) (G : Fo Z) : Prop := ∀ K : Fo X, flat K = w → FoR (fun _ z => full z) K G
theorem word_cover : ∀ (w : List Bool) (G : Fo Z), (∀ z ∈ G.items, ¬ full z → ∃ y, i y = z) → (∃ a : Ob (word Y r w) Z, wbk i w a = G) ∨ Tk X full w G
  | [],G,_ => .inr fun K h => by
    cases K with
    | nil => exact .nil _
    | lf => cases h
    | br => cases h
  | true :: w,G,H => by
    have ihw := word_cover w
    induction G with
    | nil => exact .inl ⟨([] : List _),rfl⟩
    | lf z s ih =>
      rcases ih fun z hz => H z (by simp [items,hz]) with ⟨a,q⟩|q
      · exact .inl ⟨(.inl z :: a : List (Z ⊕ Ob (word Y r w) Z)),congrArg (Fo.lf z) q⟩
      · exact .inr fun K h => .skip _ (q K h)
    | br t s _ ih =>
      rcases ihw t fun z hz => H z (by simp [items,hz]) with ⟨b,p⟩|p
      · rcases ih fun z hz => H z (by simp [items,hz]) with ⟨a,q⟩|q
        · exact .inl ⟨(.inr b :: a : List (Z ⊕ Ob (word Y r w) Z)),congrArg₂ Fo.br p q⟩
        · exact .inr fun K h => (q K h).past _
      · refine .inr fun K h => ?_
        cases K with
        | nil => cases h
        | lf => cases h
        | br u v =>
          refine FoR.chain (p _ ?_) _
          rw [flat_app]; exact (List.cons.inj h).2
  | false :: w,G,H => by
    have ihw := word_cover w
    have key : (∃ A : Fo Y, A.map i = G) ∨ ((∃ a, wbk (r:=r) i (false :: w) (.inr a) = G) ∧ ∀ x : X, FoR (fun _ z => full z) (.lf x .nil) G) ∨ Tk X full (false :: w) G := by
      have tk : ∀ {z s}, full z → Tk X full w s → Tk X full (false :: w) (.lf z s) := fun fz q K h => by
        cases K with
        | nil => cases h
        | br => cases h
        | lf x v => exact .lf fz (q v (List.cons.inj h).2)
      have pr : ∀ (B : Fo Y) (G : Fo Z), (∃ a, wbk (r:=r) i (false :: w) (.inr a) = G) → ∃ a, wbk (r:=r) i (false :: w) (.inr a) = (B.map i).app G := by
        rintro B _ ⟨⟨p,l,z,t⟩,rfl⟩
        rcases (p : List _) with _|⟨⟨l₀,r₀⟩,p⟩
        · refine ⟨(([] : List _),⟨B.app l.1,trivial⟩,z,t),?_⟩
          change ((B.app l.1).map i).app _ = (B.map i).app ((l.1.map i).app _)
          rw [Fo.map_app,app_assoc]
        · refine ⟨(((⟨B.app l₀.1,trivial⟩,r₀) :: p : List _),l,z,t),?_⟩
          change ((B.app l₀.1).map i).app _ = (B.map i).app ((l₀.1.map i).app _)
          rw [Fo.map_app,app_assoc]
      induction G with
      | nil => exact .inl ⟨.nil,rfl⟩
      | lf z s ih =>
        have ih := ih fun z hz => H z (by simp [items,hz])
        by_cases fz : full z
        · rcases ihw s fun z hz => H z (by simp [items,hz]) with ⟨b,p⟩|p
          · exact .inr (.inl ⟨⟨(([] : List _),⟨.nil,trivial⟩,z,b),congrArg (Fo.lf z) p⟩,fun x => .lf fz (.nil _)⟩)
          · exact .inr (.inr (tk fz p))
        · obtain ⟨y,rfl⟩ := H z (by simp [items]) fz
          rcases ih with ⟨A,rfl⟩|⟨a,q⟩|q
          · exact .inl ⟨.lf y A,rfl⟩
          · exact .inr (.inl ⟨pr (.lf y .nil) _ a,fun x => .skip _ (q x)⟩)
          · exact .inr (.inr fun K h => .skip _ (q K h))
      | br t s iht ih =>
        have ih := ih fun z hz => H z (by simp [items,hz])
        rcases iht fun z hz => H z (by simp [items,hz]) with ⟨A,rfl⟩|⟨⟨a,ha⟩,q⟩|q
        · rcases ih with ⟨B,rfl⟩|⟨b,q⟩|q
          · exact .inl ⟨.br A B,rfl⟩
          · exact .inr (.inl ⟨pr (.br A .nil) _ b,fun x => (q x).past _⟩)
          · exact .inr (.inr fun K h => (q K h).past _)
        · rcases ihw s fun z hz => H z (by simp [items,hz]) with ⟨b,p⟩|p
          · refine .inr (.inl ⟨⟨(((⟨.nil,trivial⟩,b) :: a.1 : List _),a.2),?_⟩,fun x => (q x).into _⟩)
            exact congrArg₂ Fo.br ha p
          · refine .inr (.inr fun K h => ?_)
            cases K with
            | nil => cases h
            | br => cases h
            | lf x v => exact (q x).split (p v (List.cons.inj h).2)
        · exact .inr (.inr fun K h => (q K h).into _)
    rcases key with ⟨A,h⟩|⟨⟨a,h⟩,_⟩|h
    · exact .inl ⟨.inl ⟨A,trivial⟩,h⟩
    · exact .inl ⟨.inr a,h⟩
    · exact .inr h
mutual
theorem der_cover : ∀ (e : Code) (K : Ob e X) (G : Ob e Z), (∀ z ∈ its e G, ¬ full z → ∃ y, i y = z) → (∃ a : Ob (der Y r e K) Z, bk i e K a = G) ∨ rel (fun _ z => full z) e K G
  | .const _ s P,k,q,_ => by
    by_cases c : s k.1 q.1
    · exact .inr c
    · exact .inl ⟨⟨q.1,q.2,c⟩,rfl⟩
  | .hole,_,z,H => by
    by_cases c : full z
    · exact .inr c
    · obtain ⟨y,h⟩ := H z (List.mem_singleton.mpr rfl) c
      exact .inl ⟨⟨y,trivial⟩,h⟩
  | .sum a _,.inl k,.inl x,H => (der_cover a k x H).imp (fun ⟨b,h⟩ => ⟨.inl b,congrArg Sum.inl h⟩) id
  | .sum _ _,.inl _,.inr x,_ => .inl ⟨.inr x,rfl⟩
  | .sum _ _,.inr _,.inl x,_ => .inl ⟨.inl x,rfl⟩
  | .sum _ b,.inr k,.inr x,H => (der_cover b k x H).imp (fun ⟨b,h⟩ => ⟨.inr b,congrArg Sum.inr h⟩) id
  | .prod a b,(k,k'),(x,y),H => by
    rcases der_cover a k x fun z hz => H z (List.mem_append_left _ hz) with ⟨c,h⟩|h
    · exact .inl ⟨.inl (c,y),congrArg (·,y) h⟩
    · rcases der_cover b k' y fun z hz => H z (List.mem_append_right _ hz) with ⟨c,h'⟩|h'
      · exact .inl ⟨.inr (x,c),congrArg (x,·) h'⟩
      · exact .inr ⟨h,h'⟩
  | .list a,l,G,H => derl_cover a l G H
  | .top,K,G,H => (word_cover (X:=X) (flat K) G H).imp id fun h => h K rfl
theorem derl_cover (a : Code) : ∀ (l : List (Ob a X)) (G : List (Ob a Z)), (∀ z ∈ its (.list a) G, ¬ full z → ∃ y, i y = z) →
    (∃ b : Ob (derL Y r a l) Z, bkl a (bk i a) l b = G) ∨ List.SublistForall₂ (rel (fun _ z => full z) a) l G
  | [],_,_ => .inr .nil
  | k :: l,G,H => by
    have ihk := der_cover a k
    have ihl := derl_cover a l
    induction G with
    | nil => exact .inl ⟨.inl ([] : List _),rfl⟩
    | cons x G ih =>
      rcases ihk x fun z hz => H z (List.mem_append_left _ hz) with ⟨c,h⟩|h
      · rcases ih fun z hz => H z (List.mem_append_right _ hz) with ⟨b,h'⟩|h'
        · rcases b with b|⟨b,y,z⟩
          · exact .inl ⟨.inl (c :: b : List _),congrArg₂ List.cons h h'⟩
          · exact .inl ⟨.inr ((c :: b : List _),y,z),congrArg₂ List.cons h h'⟩
        · exact .inr (.cons_right h')
      · rcases ihl G fun z hz => H z (List.mem_append_right _ hz) with ⟨b,h'⟩|h'
        · exact .inl ⟨.inr (([] : List _),x,b),congrArg (x :: ·) h'⟩
        · exact .inr (.cons h h')
end
end

/-! ## Good codes -/
/-- **Every residue is good.** -/
inductive Good : Code → Prop
  | mk (e : Code) (h : ∀ (X : Type) (K : Ob e X) (Y : Type) (r : Y → Y → Prop), Wq r → Good (der Y r e K)) : Good e
theorem good_const {Q : Type} {r : Q → Q → Prop} {P : Set Q} (h : WqOn r P) : Good (.const Q r P) := by
  have := h.bar
  clear h
  induction this with
  | mk P _ ih => exact .mk _ fun X K Y s _ => ih K.1 K.2
theorem good_all {Q : Type} {r : Q → Q → Prop} (h : Wq r) : Good (.const Q r Set.univ) := good_const h.on
theorem good_empty : Good (.const Empty (fun _ _ => True) Set.univ) := good_const fun f _ => (f 0).elim
theorem good_hole : Good .hole := .mk _ fun _ _ _ _ h => good_all h
theorem good_sum {a b : Code} (ha : Good a) (hb : Good b) : Good (.sum a b) := by
  induction ha generalizing b with
  | mk a ha' iha =>
    induction hb with
    | mk b hb' ihb =>
      refine .mk _ fun X K Y r h => ?_
      rcases K with k|k
      · exact iha X k Y r h (.mk b hb')
      · exact ihb X k Y r h
theorem good_prod {a b : Code} (ha : Good a) (hb : Good b) : Good (.prod a b) := by
  induction ha generalizing b with
  | mk a ha' iha =>
    induction hb with
    | mk b hb' ihb =>
      refine .mk _ fun X K Y r h => ?_
      rcases K with ⟨k,k'⟩
      exact good_sum (iha X k Y r h (.mk b hb')) (ihb X k' Y r h)
theorem good_list {a : Code} (ha : Good a) : Good (.list a) := by
  induction ha with
  | mk a ha' ih =>
    refine .mk _ fun X K Y r h => ?_
    change Good (derL Y r a K)
    induction (K : List (Ob a X)) with
    | nil => exact good_empty
    | cons k l ihl => exact good_sum (ih X k Y r h) (good_prod (ih X k Y r h) (good_prod (.mk a ha') ihl))
theorem good_word {Y : Type} {r : Y → Y → Prop} (h : Wq (FoR r)) : ∀ w, Good (word Y r w)
  | [] => good_empty
  | true :: w => good_list (good_sum good_hole (good_word h w))
  | false :: w => good_sum (good_all h) (good_prod (good_list (good_prod (good_all h) (good_word h w))) (good_prod (good_all h) (good_prod good_hole (good_word h w))))
theorem good_top (H : ∀ (Y : Type) (r : Y → Y → Prop), Wq r → Wq (FoR r)) : Good .top := .mk _ fun _ K Y r h => good_word (H Y r h) (flat K)

/-- **The elements of a good code are well-quasi-ordered if the contents of the holes are.** -/
theorem good_wq {e : Code} (he : Good e) {S : Z → Z → Prop} (hS : Wq S) : Wq (rel S e) := by
  classical
  induction he with
  | mk e _ ih =>
    intro f
    by_contra! c
    let K := f 0
    let Y := {z : Z // ∃ k ∈ its e K, ¬ S k z}
    have hY : Wq (fun y y' : Y => S y.1 y'.1) := fun g => hS fun n => (g n).1
    have hc : ∀ n, ∃ a : Ob (der Y (fun y y' : Y => S y.1 y'.1) e K) Z, bk (fun y : Y => y.1) e K a = f (n+1) := fun n => by
      refine (der_cover (full:=fun z => ∀ k ∈ its e K, S k z) e K (f (n+1)) fun z _ h => ?_).resolve_right fun h => c 0 (n+1) (by omega) ?_
      · push Not at h; exact ⟨⟨z,h⟩,rfl⟩
      · have := rel_mp (S':=S) (f:=id) (g:=id) e K _ (fun x hx y _ q => q x hx) h
        rwa [mp_id,mp_id] at this
    choose a ha using hc
    obtain ⟨m,n,mn,q⟩ := ih Z K Y _ hY a
    have := der_rel (S:=S) (i:=fun y : Y => y.1) (fun _ _ q => q) e K _ _ q
    rw [ha,ha] at this
    exact c _ _ (by omega) this
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.good_wq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.good_top
