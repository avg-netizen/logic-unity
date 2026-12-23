import Mathlib.Computability.PartrecCode
/-!
# Computability relative to a function, and a recursion theorem

`RC F I R e`: `e` is computable relative to `F` on the inputs with `I`; on the input `c` it only asks for values `F b` with `R c b`. The questions are answered from finite tables, so `RC` is closed under composition, case distinction and folds.
**`fix`**: a function that is computable relative to itself, with all questions below the input in a well-founded relation, is `Computable` in the sense of mathlib. Budgets, sizes of trees and changing parameters are all instances.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Encodable
set_option linter.unusedSectionVars false
variable {α β γ δ σ τ ρ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable σ] [Primcodable τ] [Primcodable ρ]

/-! ## Tables -/
def look (T : List (Option τ)) (b : β) : Option τ := (T[encode b]?).join
/-- The entries at allowed questions are right. -/
def Snd (F : β → τ) (R : β → Prop) (T : List (Option τ)) : Prop := ∀ b v, R b → look T b = some v → v = F b

theorem look_comp : Computable₂ (look : List (Option τ) → β → Option τ) := by
  have h : Computable₂ fun (T : List (Option τ)) (b : β) => T[encode b]? :=
    Computable₂.comp (Primrec.list_getElem?.to_comp) Computable.fst (Computable.encode.comp Computable.snd)
  refine ((Computable.option_bind (f:=fun p : List (Option τ) × β => p.1[encode p.2]?) (g:=fun _ x => x) h Computable.snd.to₂)).of_eq fun p => ?_
  show _ = (p.1[encode p.2]?).join
  cases p.1[encode p.2]? <;> rfl

/-- The value `φ` read off a table is `v`: never wrong on a table that is right at the allowed questions, and there as soon as the table is long and has finitely many allowed entries. -/
def Good (F : β → τ) (R : β → Prop) (φ : List (Option τ) → Option σ) (v : σ) : Prop :=
  (∀ T, Snd F R T → ∀ w, φ T = some w → w = v) ∧
    ∃ (S : List β) (N : ℕ), (∀ b ∈ S, R b) ∧ ∀ T, Snd F R T → N ≤ T.length → (∀ b ∈ S, look T b = some (F b)) → φ T = some v

variable {F : β → τ} {R : β → Prop}
theorem Good.pure (v : σ) : Good F R (fun _ => some v) v := ⟨fun _ _ _ h => (Option.some.inj h).symm,[],0,by simp,fun _ _ _ _ => rfl⟩
theorem Good.bind {φ : List (Option τ) → Option σ} {ψ : List (Option τ) → σ → Option ρ} {v : σ} {w : ρ} (h : Good F R φ v) (k : Good F R (fun T => ψ T v) w) :
    Good F R (fun T => (φ T).bind (ψ T)) w := by
  obtain ⟨a,S,N,s,b⟩ := h
  obtain ⟨c,S',N',s',d⟩ := k
  refine ⟨fun T t x e => ?_,S++S',max N N',fun x m => (List.mem_append.mp m).elim (s x) (s' x),fun T t n m => ?_⟩
  · obtain ⟨y,e,f⟩ := Option.bind_eq_some_iff.mp e
    obtain rfl := a T t y e
    exact c T t x f
  · show (φ T).bind (ψ T) = _
    rw [b T t (le_trans (le_max_left _ _) n) fun x h => m x (List.mem_append_left _ h)]
    exact d T t (le_trans (le_max_right _ _) n) fun x h => m x (List.mem_append_right _ h)
theorem Good.ask {b : β} (h : R b) : Good F R (fun T => look T b) (F b) := ⟨fun _ t v e => t b v h e,[b],0,by simpa using h,fun _ _ _ m => m b (by simp)⟩
theorem Good.weaken {R' : β → Prop} {φ : List (Option τ) → Option σ} {v : σ} (h : Good F R φ v) (k : ∀ b, R b → R' b) : Good F R' φ v := by
  obtain ⟨a,S,N,s,b⟩ := h
  exact ⟨fun T t => a T fun x v r => t x v (k x r),S,N,fun x m => k x (s x m),fun T t => b T fun x v r => t x v (k x r)⟩
theorem Good.foldl {A : Type} {ψ : List (Option τ) → σ → A → Option σ} {g : σ → A → σ} : ∀ (l : List A) (v : σ), (∀ v, ∀ a ∈ l, Good F R (fun T => ψ T v a) (g v a)) →
    Good F R (fun T => l.foldl (fun q a => q.bind fun v => ψ T v a) (some v)) (l.foldl g v)
  | [],v,_ => .pure v
  | a::l,v,h => by
    have key : ∀ (T : List (Option τ)) (q : Option σ) (l : List A), l.foldl (fun q a => q.bind fun v => ψ T v a) q = q.bind fun v => l.foldl (fun q a => q.bind fun v => ψ T v a) (some v) := by
      intro T q l
      cases q with
      | some v => rfl
      | none => induction l with
        | nil => rfl
        | cons a l ih => simpa using ih
    have := (h v a (by simp)).bind (ψ:=fun T v => l.foldl (fun q a => q.bind fun v => ψ T v a) (some v)) (Good.foldl l (g v a) fun v a m => h v a (by simp [m]))
    refine (congrArg (fun f => Good F R f _) (funext fun T => ?_)).mp this
    rw [List.foldl_cons,Option.bind_some]; exact (key T _ l).symm

/-! ## Computable relative to a function -/

/-- `e` is computable relative to `F` on the inputs with `I`; on the input `c` it only asks for values `F b` with `R c b`. -/
def RC (F : β → τ) (I : γ → Prop) (R : γ → β → Prop) (e : γ → σ) : Prop :=
  ∃ Φ : List (Option τ) × γ → Option σ, Computable Φ ∧ ∀ c, I c → Good F (R c) (fun T => Φ (T,c)) (e c)

variable {I : γ → Prop} {R : γ → β → Prop} {e : γ → σ}

theorem RC.of_computable (h : Computable e) : RC F I R e := ⟨fun p => some (e p.2),Computable.option_some.comp (h.comp .snd),fun c _ => Good.pure (e c)⟩
theorem RC.const (v : σ) : RC F I R (fun _ : γ => v) := .of_computable (Computable.const v)
theorem RC.id : RC F I R (fun c : γ => c) := .of_computable Computable.id
theorem RC.congr {e' : γ → σ} (h : RC F I R e') (k : ∀ c, I c → e c = e' c) : RC F I R e := h.imp fun _ h => ⟨h.1,fun c i => k c i ▸ h.2 c i⟩
theorem RC.mono {I' : γ → Prop} (h : RC F I' R e) (k : ∀ c, I c → I' c) : RC F I R e := h.imp fun _ h => ⟨h.1,fun c i => h.2 c (k c i)⟩

theorem RC.ask {b : γ → β} (h : RC F I R b) (r : ∀ c, I c → R c (b c)) : RC F I R fun c => F (b c) := by
  obtain ⟨Φ,c,g⟩ := h
  exact ⟨fun p => (Φ p).bind (look p.1),Computable.option_bind c (look_comp.comp (Computable.fst.comp .fst) .snd),fun c i => (g c i).bind (.ask (r c i))⟩

/-- Application of a computable function. -/
theorem RC.app {h : σ → ρ} (hh : Computable h) (k : RC F I R e) : RC F I R fun c => h (e c) := by
  obtain ⟨Φ,c,g⟩ := k
  exact ⟨fun p => (Φ p).map h,Computable.option_map c (hh.comp .snd),fun c i => by
    have := (g c i).bind (ψ:=fun _ v => some (h v)) (Good.pure (h (e c)))
    refine (congrArg (fun f => Good F (R c) f _) (funext fun T => ?_)).mp this
    show _ = (Φ (T,c)).map h
    cases Φ (T,c) <;> rfl⟩

theorem RC.pair {f : γ → ρ} (h : RC F I R e) (k : RC F I R f) : RC F I R fun c => (e c,f c) := by
  obtain ⟨Φ,c,g⟩ := h
  obtain ⟨Ψ,d,k⟩ := k
  refine ⟨fun p => (Φ p).bind fun x => (Ψ p).bind fun y => some (x,y),?_,fun c i => (g c i).bind ((k c i).bind (Good.pure (e c,f c)))⟩
  exact Computable.option_bind c (Computable.option_bind (d.comp .fst) (Computable.option_some.comp ((Computable.snd.comp .fst).pair .snd)).to₂).to₂

/-- Substitution: the value of `t` is added to the context. -/
theorem RC.letv {t : γ → ρ} {f : γ × ρ → σ} (h : RC F I R t) (k : RC F (fun p : γ × ρ => I p.1 ∧ p.2 = t p.1) (fun p => R p.1) f) : RC F I R fun c => f (c,t c) := by
  obtain ⟨Φ,c,g⟩ := h
  obtain ⟨Ψ,d,k⟩ := k
  exact ⟨fun p => (Φ p).bind fun x => Ψ (p.1,(p.2,x)),Computable.option_bind c (d.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))).to₂,
    fun c i => (g c i).bind (k (c,_) ⟨i,rfl⟩)⟩

theorem RC.cond {b : γ → Bool} {f g : γ → σ} (hb : RC F I R b) (hf : RC F (fun c => I c ∧ b c = true) R f) (hg : RC F (fun c => I c ∧ b c = false) R g) :
    RC F I R fun c => bif b c then f c else g c := by
  obtain ⟨Φ,c,h⟩ := hb
  obtain ⟨Φ1,c1,h1⟩ := hf
  obtain ⟨Φ2,c2,h2⟩ := hg
  refine ⟨fun p => (Φ p).bind fun x => bif x then Φ1 p else Φ2 p,Computable.option_bind c (Computable.cond .snd (c1.comp .fst) (c2.comp .fst)).to₂,fun c i => (h c i).bind ?_⟩
  dsimp only
  cases e : b c with
  | true => exact h1 c ⟨i,e⟩
  | false => exact h2 c ⟨i,e⟩

theorem RC.natCases {t : γ → ℕ} {f : γ → σ} {g : γ → ℕ → σ} (ht : RC F I R t) (hf : RC F (fun c => I c ∧ t c = 0) R f)
    (hg : RC F (fun p : γ × ℕ => I p.1 ∧ t p.1 = p.2+1) (fun p => R p.1) fun p => g p.1 p.2) : RC F I R fun c => Nat.casesOn (motive:=fun _ => σ) (t c) (f c) (g c) := by
  obtain ⟨Φ,c,h⟩ := ht
  obtain ⟨Φ1,c1,h1⟩ := hf
  obtain ⟨Φ2,c2,h2⟩ := hg
  refine ⟨fun p => (Φ p).bind fun x => Nat.casesOn (motive:=fun _ => Option σ) x (Φ1 p) fun n => Φ2 (p.1,(p.2,n)),?_,fun c i => (h c i).bind ?_⟩
  · exact Computable.option_bind c (Computable.nat_casesOn .snd (c1.comp .fst)
      (c2.comp ((Computable.fst.comp (.comp .fst .fst)).pair ((Computable.snd.comp (.comp .fst .fst)).pair .snd))).to₂).to₂
  · dsimp only
    cases e : t c with
    | zero => exact h1 c ⟨i,e⟩
    | succ n => exact h2 (c,n) ⟨i,e⟩

theorem RC.optCases {t : γ → Option ρ} {f : γ → σ} {g : γ → ρ → σ} (ht : RC F I R t) (hf : RC F (fun c => I c ∧ t c = none) R f)
    (hg : RC F (fun p : γ × ρ => I p.1 ∧ t p.1 = some p.2) (fun p => R p.1) fun p => g p.1 p.2) : RC F I R fun c => Option.casesOn (motive:=fun _ => σ) (t c) (f c) (g c) := by
  obtain ⟨Φ,c,h⟩ := ht
  obtain ⟨Φ1,c1,h1⟩ := hf
  obtain ⟨Φ2,c2,h2⟩ := hg
  refine ⟨fun p => (Φ p).bind fun x => Option.casesOn (motive:=fun _ => Option σ) x (Φ1 p) fun n => Φ2 (p.1,(p.2,n)),?_,fun c i => (h c i).bind ?_⟩
  · exact Computable.option_bind c (Computable.option_casesOn .snd (c1.comp .fst)
      (c2.comp ((Computable.fst.comp (.comp .fst .fst)).pair ((Computable.snd.comp (.comp .fst .fst)).pair .snd))).to₂).to₂
  · dsimp only
    cases e : t c with
    | none => exact h1 c ⟨i,e⟩
    | some n => exact h2 (c,n) ⟨i,e⟩

theorem RC.sumCases {t : γ → ρ ⊕ δ} {f : γ → ρ → σ} {g : γ → δ → σ} (ht : RC F I R t)
    (hf : RC F (fun p : γ × ρ => I p.1 ∧ t p.1 = .inl p.2) (fun p => R p.1) fun p => f p.1 p.2)
    (hg : RC F (fun p : γ × δ => I p.1 ∧ t p.1 = .inr p.2) (fun p => R p.1) fun p => g p.1 p.2) : RC F I R fun c => Sum.casesOn (motive:=fun _ => σ) (t c) (f c) (g c) := by
  obtain ⟨Φ,c,h⟩ := ht
  obtain ⟨Φ1,c1,h1⟩ := hf
  obtain ⟨Φ2,c2,h2⟩ := hg
  refine ⟨fun p => (Φ p).bind fun x => Sum.casesOn (motive:=fun _ => Option σ) x (fun n => Φ1 (p.1,(p.2,n))) fun n => Φ2 (p.1,(p.2,n)),?_,fun c i => (h c i).bind ?_⟩
  · exact Computable.option_bind c (Computable.sumCasesOn .snd
      (c1.comp ((Computable.fst.comp (.comp .fst .fst)).pair ((Computable.snd.comp (.comp .fst .fst)).pair .snd))).to₂
      (c2.comp ((Computable.fst.comp (.comp .fst .fst)).pair ((Computable.snd.comp (.comp .fst .fst)).pair .snd))).to₂).to₂
  · dsimp only
    cases e : t c with
    | inl n => exact h1 (c,n) ⟨i,e⟩
    | inr n => exact h2 (c,n) ⟨i,e⟩

theorem uncons_comp : Computable (fun l : List ρ => (l.head?.map fun a => (a,l.tail))) :=
  Computable.option_map Primrec.list_head?.to_comp (Computable.snd.pair (Primrec.list_tail.to_comp.comp .fst)).to₂

theorem RC.listCases {t : γ → List ρ} {f : γ → σ} {g : γ → ρ → List ρ → σ} (ht : RC F I R t) (hf : RC F (fun c => I c ∧ t c = []) R f)
    (hg : RC F (fun p : γ × ρ × List ρ => I p.1 ∧ t p.1 = p.2.1::p.2.2) (fun p => R p.1) fun p => g p.1 p.2.1 p.2.2) :
    RC F I R fun c => List.casesOn (motive:=fun _ => σ) (t c) (f c) (g c) := by
  have := RC.optCases (F:=F) (I:=I) (R:=R) (f:=f) (g:=fun c (p : ρ × List ρ) => g c p.1 p.2) (.app uncons_comp ht) (hf.mono fun c h => ⟨h.1,by revert h; cases t c <;> simp⟩)
    (hg.mono fun p h => ⟨h.1,by revert h; cases t p.1 <;> simp [Prod.ext_iff]⟩)
  refine this.congr fun c _ => ?_
  cases t c <;> rfl

/-! ## Folds -/
theorem foldl_comp {α' A S : Type} [Primcodable α'] [Primcodable A] [Primcodable S] {l : α' → List A} {b : α' → S} {g : α' → S → A → S} (hl : Computable l) (hb : Computable b)
    (hg : Computable fun p : α' × S × A => g p.1 p.2.1 p.2.2) : Computable fun c => (l c).foldl (g c) (b c) := by
  have st : Computable fun p : α' × ℕ × S => (((l p.1)[p.2.1]?).elim p.2.2 fun a => g p.1 p.2.2 a) := by
    refine (Computable.option_casesOn (Primrec.list_getElem?.to_comp.comp (hl.comp .fst) (Computable.fst.comp .snd)) (Computable.snd.comp .snd)
      (hg.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp (.comp .snd .fst)).pair .snd))).to₂).of_eq fun p => ?_
    cases (l p.1)[p.2.1]? <;> rfl
  refine (Computable.nat_rec (Primrec.list_length.to_comp.comp hl) hb st.to₂).of_eq fun c => ?_
  have key : ∀ (n : ℕ), n ≤ (l c).length → (Nat.rec (b c) (fun y IH => ((l c)[y]?).elim IH fun a => g c IH a) n : S) = ((l c).take n).foldl (g c) (b c) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro h
      show (((l c)[n]?).elim _ _) = _
      rw [ih (by omega),List.take_add_one,List.foldl_append,List.getElem?_eq_getElem (by omega)]
      rfl
  have := key _ le_rfl
  rwa [List.take_length] at this

theorem foldO {P A S : Type} [Primcodable P] [Primcodable A] [Primcodable S] {Ψ : P × S × A → Option S} (h : Computable Ψ) :
    Computable fun z : P × List A × S => z.2.1.foldl (fun q a => q.bind fun v => Ψ (z.1,(v,a))) (some z.2.2) := by
  refine foldl_comp (α':=P × List A × S) (S:=Option S) (l:=fun z => z.2.1) (b:=fun z => some z.2.2) (g:=fun z q a => q.bind fun v => Ψ (z.1,(v,a)))
    (Computable.fst.comp .snd) (Computable.option_some.comp (Computable.snd.comp .snd)) ?_
  have r : Computable₂ fun (z : (P × List A × S) × Option S × A) (v : S) => Ψ (z.1.1,(v,z.2.2)) :=
    h.comp ((Computable.fst.comp (Computable.fst.comp .fst)).pair (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp .fst))))
  exact Computable.option_bind (Computable.fst.comp .snd) r

/-- The fold as one function of the table, with the list and the start computed first. -/
theorem foldB {P A S : Type} [Primcodable P] [Primcodable A] [Primcodable S] {Ψ : P × S × A → Option S} {f : P → Option (List A)} {g : P → Option S} (h : Computable Ψ) (hf : Computable f) (hg : Computable g) :
    Computable fun p : P => (f p).bind fun x => (g p).bind fun y => x.foldl (fun q a => q.bind fun v => Ψ (p,(v,a))) (some y) := by
  have w := foldO h
  have w2 : Computable₂ fun (p : P × List A) (y : S) => p.2.foldl (fun q a => q.bind fun v => Ψ (p.1,(v,a))) (some y) :=
    have m : Computable fun p : (P × List A) × S => (p.1.1,(p.1.2,p.2)) := (Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd)
    (Computable.comp w m).of_eq fun _ => rfl
  have w3 : Computable₂ fun (p : P) (x : List A) => (g p).bind fun y => x.foldl (fun q a => q.bind fun v => Ψ (p,(v,a))) (some y) :=
    have m : Computable fun p : P × List A => g p.1 := hg.comp .fst
    Computable.option_bind m w2
  exact Computable.option_bind hf w3

theorem RC.foldl {l : γ → List ρ} {b : γ → σ} {g : γ → σ → ρ → σ} (hl : RC F I R l) (hb : RC F I R b)
    (hg : RC F (fun p : γ × σ × ρ => I p.1 ∧ p.2.2 ∈ l p.1) (fun p => R p.1) fun p => g p.1 p.2.1 p.2.2) : RC F I R fun c => (l c).foldl (g c) (b c) := by
  obtain ⟨Φ,c,h⟩ := hl
  obtain ⟨Φ1,c1,h1⟩ := hb
  obtain ⟨Φ2,c2,h2⟩ := hg
  have c3 : Computable fun z : (List (Option τ) × γ) × σ × ρ => Φ2 (z.1.1,(z.1.2,z.2)) := c2.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))
  refine ⟨_,foldB c3 c c1,fun c i => ?_⟩
  have f := Good.foldl (F:=F) (R:=R c) (ψ:=fun T v a => Φ2 (T,(c,(v,a)))) (g:=g c) (l c) (b c) fun v a m => h2 (c,(v,a)) ⟨i,m⟩
  exact (h c i).bind (ψ:=fun T x => (Φ1 (T,c)).bind fun y => x.foldl (fun q a => q.bind fun v => Φ2 (T,(c,(v,a)))) (some y))
    ((h1 c i).bind (ψ:=fun T y => (l c).foldl (fun q a => q.bind fun v => Φ2 (T,(c,(v,a)))) (some y)) f)

/-! ## The recursion theorem -/

theorem map_comp {α' A S : Type} [Primcodable α'] [Primcodable A] [Primcodable S] {l : α' → List A} {g : α' → A → S} (hl : Computable l)
    (hg : Computable fun p : α' × A => g p.1 p.2) : Computable fun c => (l c).map (g c) := by
  have := foldl_comp (g:=fun c (s : List S) a => g c a :: s) hl (Computable.const []) (Primrec.list_cons.to_comp.comp (hg.comp (.pair .fst (.comp .snd .snd))) (.comp .fst .snd))
  refine (Primrec.list_reverse.to_comp.comp this).of_eq fun c => ?_
  have key : ∀ (l : List A) (s : List S), l.foldl (fun s a => g c a :: s) s = (l.map (g c)).reverse ++ s := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons a l ih => intro s; simp [ih]
  rw [key]; simp

/-- `T_0 = []`, and `T_(k+1)` has the first `k` values computed from `T_k`. -/
def approx (Φ : List (Option τ) × β → Option τ) : ℕ → List (Option τ)
  | 0 => []
  | k+1 => (List.range k).map fun j => (decode (α:=β) j).bind fun b => Φ (approx Φ k,b)

theorem approx_comp {Φ : List (Option τ) × β → Option τ} (h : Computable Φ) : Computable (approx Φ) := by
  have st : Computable fun p : ℕ × List (Option τ) => (List.range p.1).map fun j => (decode (α:=β) j).bind fun b => Φ (p.2,b) := by
    refine map_comp (g:=fun p j => (decode (α:=β) j).bind fun b => Φ (p.2,b)) (Primrec.list_range.to_comp.comp .fst) ?_
    exact Computable.option_bind (Computable.decode.comp .snd) (h.comp ((Computable.snd.comp (.comp .fst .fst)).pair .snd)).to₂
  refine (Computable.nat_rec (f:=fun n : ℕ => n) (g:=fun _ => []) (h:=fun _ p => (List.range p.1).map fun j => (decode (α:=β) j).bind fun b => Φ (p.2,b)) .id (.const _) (st.comp .snd).to₂).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [approx,← ih]

theorem look_approx {Φ : List (Option τ) × β → Option τ} {k : ℕ} {b : β} : look (approx Φ (k+1)) b = if encode b < k then Φ (approx Φ k,b) else none := by
  rw [look,approx]
  split
  next h => simp [h]
  next h => simp [h]

/-- **The recursion theorem**: if `F` is computable relative to itself, and on the input `a` only asks for values at inputs below `a` in a well-founded relation, then `F` is computable. -/
theorem fix {F : β → τ} {r : β → β → Prop} (wf : WellFounded r) (h : RC F (fun _ => True) (fun a b => r b a) F) : Computable F := by
  obtain ⟨Φ,c,g⟩ := h
  have snd : ∀ k (R : β → Prop), Snd F R (approx Φ k) := by
    intro k
    induction k with
    | zero => intro R b v _ h; simp [look,approx] at h
    | succ k ih =>
      intro R b v _ h
      rw [look_approx] at h
      split at h
      · exact (g b trivial).1 _ (ih _) _ h
      · cases h
  have len : ∀ k, (approx Φ (k+1)).length = k := fun k => by simp [approx]
  have ex : ∀ b, ∃ K, ∀ k, K ≤ k → look (approx Φ k) b = some (F b) := by
    intro b
    induction b using wf.induction with
    | _ b ih =>
    obtain ⟨S,N,s,d⟩ := (g b trivial).2
    have : ∃ K, ∀ k, K ≤ k → ∀ x ∈ S, look (approx Φ k) x = some (F x) := by
      clear d
      induction S with
      | nil => exact ⟨0,by simp⟩
      | cons x S ihS =>
        obtain ⟨K,h⟩ := ih x (s x (by simp))
        obtain ⟨L,h'⟩ := ihS fun y m => s y (by simp [m])
        refine ⟨max K L,fun k l y m => ?_⟩
        rcases List.mem_cons.mp m with rfl|m
        · exact h k (by omega)
        · exact h' k (by omega) y m
    obtain ⟨K,h⟩ := this
    refine ⟨max (max K (encode b+1)) (N+1)+1,fun k l => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1+1 := ⟨k-2,by omega⟩
    rw [look_approx,if_pos (by omega)]
    exact d _ (snd _ _) (by rw [len]; omega) (h _ (by omega))
  have q0 : Computable fun p : β × ℕ => approx Φ p.2 := (approx_comp c).comp .snd
  have q : Computable₂ fun (b : β) (k : ℕ) => look (approx Φ k) b := Computable₂.comp (look_comp (β:=β) (τ:=τ)) q0 Computable.fst
  have p : Partrec fun b => Nat.rfindOpt fun k => look (approx Φ k) b := Partrec.rfindOpt q
  refine Partrec.of_eq_tot p fun b => ?_
  obtain ⟨K,h⟩ := ex b
  have dm := (Nat.rfindOpt_dom (f:=fun k => look (approx Φ k) b)).mpr ⟨K,F b,Option.mem_def.mpr (h K le_rfl)⟩
  have m := Part.get_mem dm
  obtain ⟨k,e⟩ := Nat.rfindOpt_spec m
  rwa [← snd k (fun _ => True) b _ trivial e]

/-- Without questions: plain computability. -/
theorem RC.plain {e : γ → σ} (h : RC (fun _ : Unit => ()) (fun _ => True) (fun _ _ => True) e) : Computable e := by
  obtain ⟨Φ,c,g⟩ := h
  have s : ∀ n R, Snd (fun _ : Unit => ()) R (some () :: List.replicate n none) := fun _ _ _ _ _ _ => rfl
  have tc : Computable fun n : ℕ => (some () :: List.replicate n none : List (Option Unit)) := by
    refine (Primrec.list_cons.to_comp.comp (Computable.const (some ())) (map_comp (l:=fun n : ℕ => List.range n) (g:=fun _ _ => (none : Option Unit)) Primrec.list_range.to_comp (Computable.const none))).of_eq fun n => ?_
    simp [List.map_const']
  have q : Computable₂ fun (x : γ) (n : ℕ) => Φ (some () :: List.replicate n none,x) := by
    show Computable fun p : γ × ℕ => Φ (some () :: List.replicate p.2 none,p.1)
    exact c.comp ((tc.comp .snd).pair .fst)
  refine Partrec.of_eq_tot (Partrec.rfindOpt q) fun x => ?_
  obtain ⟨S,N,_,d⟩ := (g x trivial).2
  have dm := (Nat.rfindOpt_dom (f:=fun n => Φ (some () :: List.replicate n none,x))).mpr ⟨N,e x,Option.mem_def.mpr (d _ (s _ _) (by simp) fun _ _ => rfl)⟩
  have m := Part.get_mem dm
  obtain ⟨k,h⟩ := Nat.rfindOpt_spec m
  rwa [← (g x trivial).1 _ (s _ _) _ h]

/-! ## Several functions in one recursion, through codes -/

/-- `f` is a part of the coded function `G`, at the inputs `j a`. -/
structure Orc (G : β → ℕ) (f : α → σ) (j : α → β) : Prop where
  comp : Computable j
  code : ∀ a, G (j a) = encode (f a)

theorem RC.orc {G : β → ℕ} {f : α → σ} {j : α → β} (o : Orc G f j) {I : γ → Prop} {R : γ → β → Prop} {b : γ → α} (h : RC G I R b) (r : ∀ c, I c → R c (j (b c))) : RC G I R fun c => f (b c) := by
  obtain ⟨Φ,c,g⟩ := RC.ask (h.app o.comp) r
  refine ⟨fun p => (Φ p).bind fun n => decode n,Computable.option_bind c (Computable.decode.comp .snd).to₂,fun x i => ?_⟩
  refine (g x i).bind (ψ:=fun _ n => decode n) ?_
  have e : decode (G (j (b x))) = some (f (b x)) := by rw [o.code,encodek]
  show Good G (R x) (fun _ => decode (G (j (b x)))) (f (b x))
  rw [e]; exact Good.pure _

theorem Orc.done {G : β → ℕ} {f : α → σ} {j : α → β} (o : Orc G f j) (h : Computable G) : Computable f :=
  Computable.option_some_iff.mp ((Computable.decode.comp (h.comp o.comp)).of_eq fun a => by rw [o.code,encodek])
theorem Orc.self (f : α → σ) : Orc (fun a => encode (f a)) f fun a => a := ⟨Computable.id,fun _ => rfl⟩

/-- `fix` for one function. -/
theorem fix_enc {f : α → σ} {r : α → α → Prop} (wf : WellFounded r) (h : RC (fun a => encode (f a)) (fun _ => True) (fun a b => r b a) f) : Computable f :=
  (Orc.self f).done (fix wf (h.app Computable.encode))
theorem fix_meas {f : α → σ} (μ : α → ℕ) (h : RC (fun a => encode (f a)) (fun _ => True) (fun a b => μ b < μ a) f) : Computable f :=
  fix_enc (r:=fun a b => μ a < μ b) (measure μ).wf h
theorem fix_lex {f : α → σ} (μ ν : α → ℕ) (h : RC (fun a => encode (f a)) (fun _ => True) (fun a b => μ b < μ a ∨ μ b = μ a ∧ ν b < ν a) f) : Computable f :=
  fix_enc (r:=fun a b => μ a < μ b ∨ μ a = μ b ∧ ν a < ν b) (Subrelation.wf (r:=InvImage (Prod.Lex (· < ·) (· < ·)) fun a => (μ a,ν a))
    (fun {a b} h => by rcases h with h|⟨e,h⟩; exacts [.left _ _ h,by show Prod.Lex _ _ (μ a,ν a) (μ b,ν b); rw [e]; exact .right _ h]) (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))) h

/-! ## Recursion relative to a function -/

theorem RC.sub {a : δ → γ} {J : δ → Prop} {Q : δ → β → Prop} (h : RC F I R e) (k : RC F J Q a) (i : ∀ d, J d → I (a d)) (r : ∀ d b, J d → R (a d) b → Q d b) : RC F J Q fun d => e (a d) := by
  obtain ⟨Φ,c,g⟩ := h
  obtain ⟨Ψ,c',g'⟩ := k
  exact ⟨fun p => (Ψ p).bind fun x => Φ (p.1,x),Computable.option_bind c' (c.comp ((Computable.fst.comp .fst).pair .snd)).to₂,
    fun d j => (g' d j).bind (ψ:=fun T x => Φ (T,x)) ((g (a d) (i d j)).weaken fun b => r d b j)⟩

/-- The part of a table of `G` that is about `F`. -/
def part (j : β → α) (T : List (Option ℕ)) : List (Option τ) := (List.range T.length).map fun n => (decode (α:=β) n).bind fun b => (look T (j b)).bind fun v => decode (α:=τ) v
theorem part_comp {j : β → α} (h : Computable j) : Computable (part (τ:=τ) j) := by
  refine map_comp (g:=fun T n => (decode (α:=β) n).bind fun b => (look T (j b)).bind fun v => decode (α:=τ) v) (Primrec.list_range.to_comp.comp Primrec.list_length.to_comp) ?_
  refine Computable.option_bind (Computable.decode.comp .snd) (Computable.option_bind (f:=fun p : (List (Option ℕ) × ℕ) × β => look p.1.1 (j p.2)) (g:=fun _ v => decode (α:=τ) v) ?_ (Computable.decode.comp .snd).to₂).to₂
  exact look_comp.comp (Computable.fst.comp .fst) (h.comp .snd)
theorem look_part {j : β → α} {T : List (Option ℕ)} {b : β} : look (part (τ:=τ) j T) b = if encode b < T.length then (look T (j b)).bind fun v => decode v else none := by
  rw [look,part]
  split
  next h => simp [h]
  next h => simp [h]

theorem mem_le_sum : ∀ {l : List ℕ} {n}, n ∈ l → n ≤ l.sum
  | a::l,n,h => by
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · have := mem_le_sum h; simp only [List.sum_cons]; omega

/-- What is computable relative to `F` is computable relative to a function that has `F` as a part. -/
theorem RC.lift {G : α → ℕ} {j : β → α} (o : Orc G F j) (h : RC F I R e) {Q : γ → α → Prop} (r : ∀ c b, I c → R c b → Q c (j b)) : RC G I Q e := by
  obtain ⟨Φ,c,g⟩ := h
  refine ⟨fun p => Φ (part j p.1,p.2),c.comp (((part_comp o.comp).comp .fst).pair .snd),fun x i => ?_⟩
  obtain ⟨a,S,N,s,d⟩ := g x i
  have snd : ∀ T, Snd G (Q x) T → Snd F (R x) (part j T) := by
    intro T t b v m l
    rw [look_part] at l
    split at l
    · obtain ⟨n,l,k⟩ := Option.bind_eq_some_iff.mp l
      rw [t _ _ (r x b i m) l,o.code,encodek] at k
      exact (Option.some.inj k).symm
    · cases l
  refine ⟨fun T t => a _ (snd T t),S.map j,max N ((S.map fun b => encode b+1).sum),fun y m => ?_,fun T t n m => d _ (snd T t) (by simp [part]; omega) fun b h => ?_⟩
  · obtain ⟨b,h,rfl⟩ := List.mem_map.mp m
    exact r x b i (s b h)
  · have : encode b+1 ≤ (S.map fun b => encode b+1).sum := mem_le_sum (List.mem_map.mpr ⟨b,h,rfl⟩)
    show look (part j T) b = _
    rw [look_part,if_pos (by omega),m (j b) (List.mem_map.mpr ⟨b,h,rfl⟩),o.code]
    simp

/-- `F` and `f` as one coded function. -/
def Two (F : β → τ) (f : δ → σ) : β ⊕ δ → ℕ
  | .inl b => encode (F b)
  | .inr d => encode (f d)
/-- The allowed questions in the recursion: those allowed for `F`, and values of `f` at smaller inputs that are allowed no more. -/
def Below (I : δ → Prop) (R : δ → β → Prop) (r : δ → δ → Prop) (d : δ) : β ⊕ δ → Prop
  | .inl b => R d b
  | .inr x => I x ∧ r x d ∧ ∀ b, R x b → R d b
/-- The questions for `F` only. -/
def Left (R : γ → β → Prop) (c : γ) : β ⊕ δ → Prop
  | .inl b => R c b
  | .inr _ => False
theorem orc_left (F : β → τ) (f : δ → σ) : Orc (Two F f) F Sum.inl := ⟨Primrec.sumInl.to_comp,fun _ => rfl⟩
theorem orc_right (F : β → τ) (f : δ → σ) : Orc (Two F f) f Sum.inr := ⟨Primrec.sumInr.to_comp,fun _ => rfl⟩
theorem RC.left (f : δ → σ) {e : γ → ρ} (h : RC F I R e) : RC (Two F f) I (Left R) e := h.lift (orc_left F f) fun _ _ _ h => h

/-- The tables of the recursion: `F` from the table `T`, `f` from the step before. -/
def appr (Φ : List (Option ℕ) × δ → Option σ) (T : List (Option τ)) : ℕ → List (Option ℕ)
  | 0 => []
  | k+1 => (List.range k).map fun n => (decode (α:=β ⊕ δ) n).bind fun q => Sum.casesOn q (fun b => (look T b).map encode) fun d => (Φ (appr Φ T k,d)).map encode
theorem appr_comp {Φ : List (Option ℕ) × δ → Option σ} (h : Computable Φ) : Computable fun p : List (Option τ) × ℕ => appr (β:=β) Φ p.1 p.2 := by
  have st : Computable fun p : (List (Option τ) × ℕ) × ℕ × List (Option ℕ) => (List.range p.2.1).map fun n => (decode (α:=β ⊕ δ) n).bind fun q =>
      Sum.casesOn (motive:=fun _ => Option ℕ) q (fun b => (look p.1.1 b).map encode) fun d => (Φ (p.2.2,d)).map encode := by
    have e1 : Computable fun p : (((List (Option τ) × ℕ) × ℕ × List (Option ℕ)) × ℕ) × (β ⊕ δ) => p.2 := .snd
    have m1 : Computable fun p : ((((List (Option τ) × ℕ) × ℕ × List (Option ℕ)) × ℕ) × (β ⊕ δ)) × β => (p.1.1.1.1.1,p.2) :=
      (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp .fst)))).pair .snd
    have e2 : Computable₂ fun (p : (((List (Option τ) × ℕ) × ℕ × List (Option ℕ)) × ℕ) × (β ⊕ δ)) (b : β) => (look p.1.1.1.1 b).map encode :=
      Computable.option_map (f:=fun p : ((((List (Option τ) × ℕ) × ℕ × List (Option ℕ)) × ℕ) × (β ⊕ δ)) × β => look p.1.1.1.1.1 p.2) (g:=fun _ v => encode v)
        ((Computable.comp look_comp m1).of_eq fun _ => rfl) (Computable.encode.comp .snd).to₂
    have m2 : Computable fun p : ((((List (Option τ) × ℕ) × ℕ × List (Option ℕ)) × ℕ) × (β ⊕ δ)) × δ => (p.1.1.1.2.2,p.2) :=
      (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp .fst)))).pair .snd
    have e3 : Computable₂ fun (p : (((List (Option τ) × ℕ) × ℕ × List (Option ℕ)) × ℕ) × (β ⊕ δ)) (d : δ) => (Φ (p.1.1.2.2,d)).map encode :=
      Computable.option_map (f:=fun p : ((((List (Option τ) × ℕ) × ℕ × List (Option ℕ)) × ℕ) × (β ⊕ δ)) × δ => Φ (p.1.1.1.2.2,p.2)) (g:=fun _ v => encode v)
        ((h.comp m2).of_eq fun _ => rfl) (Computable.encode.comp .snd).to₂
    have e4 := Computable.sumCasesOn e1 e2 e3
    have e5 : Computable fun p : ((List (Option τ) × ℕ) × ℕ × List (Option ℕ)) × ℕ => (decode p.2 : Option (β ⊕ δ)) := Computable.decode.comp .snd
    exact map_comp (l:=fun p : (List (Option τ) × ℕ) × ℕ × List (Option ℕ) => List.range p.2.1) (g:=fun p n => (decode (α:=β ⊕ δ) n).bind fun q => Sum.casesOn (motive:=fun _ => Option ℕ) q (fun b => (look p.1.1 b).map encode) fun d => (Φ (p.2.2,d)).map encode)
      (Primrec.list_range.to_comp.comp (Computable.fst.comp .snd)) (Computable.option_bind e5 (e4.of_eq fun _ => rfl).to₂)
  refine (Computable.nat_rec (f:=fun p : List (Option τ) × ℕ => p.2) (g:=fun _ => []) (h:=fun p q => (List.range q.1).map fun n => (decode (α:=β ⊕ δ) n).bind fun x =>
      Sum.casesOn (motive:=fun _ => Option ℕ) x (fun b => (look p.1 b).map encode) fun d => (Φ (q.2,d)).map encode) .snd (.const _) st.to₂).of_eq fun p => ?_
  obtain ⟨T,n⟩ := p
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => rw [appr,← ih]
theorem look_appr {Φ : List (Option ℕ) × δ → Option σ} {T : List (Option τ)} {k : ℕ} {q : β ⊕ δ} : look (appr (β:=β) Φ T (k+1)) q =
    if encode q < k then Sum.casesOn (motive:=fun _ => Option ℕ) q (fun b => (look T b).map encode) fun d => (Φ (appr (β:=β) Φ T k,d)).map encode else none := by
  rw [look,appr]
  split
  next h => simp only [List.getElem?_map,List.getElem?_range h,Option.map_some,encodek,Option.bind_some]; rfl
  next h => simp [h]

/-- **Recursion relative to `F`**: `f` asks for values of `F` and for values of itself at smaller inputs. -/
theorem fix_rel {f : δ → σ} {J : δ → Prop} {Q : δ → β → Prop} {r : δ → δ → Prop} (wf : WellFounded r) (h : RC (Two F f) J (Below J Q r) f) : RC F J Q f := by
  obtain ⟨Φ,c,g⟩ := h
  have snd : ∀ (T : List (Option τ)) k d, J d → Snd F (Q d) T → Snd (Two F f) (Below J Q r d) (appr (β:=β) Φ T k) := by
    intro T k
    induction k with
    | zero => intro d _ _ b v _ h; simp [look,appr] at h
    | succ k ih =>
      intro d j t q v m l
      rw [look_appr] at l
      split at l
      · cases q with
        | inl b =>
          obtain ⟨w,l',rfl⟩ := Option.map_eq_some_iff.mp l
          rw [t b w m l']; rfl
        | inr x =>
          obtain ⟨w,l',rfl⟩ := Option.map_eq_some_iff.mp l
          have t' : Snd F (Q x) T := fun b v n => t b v (m.2.2 b n)
          rw [(g x m.1).1 _ (ih x m.1 t') w l']; rfl
      · cases l
  have len : ∀ (T : List (Option τ)) k, (appr (β:=β) Φ T (k+1)).length = k := fun T k => by simp [appr]
  have ex : ∀ d, J d → ∃ (S : List β) (N : ℕ), (∀ b ∈ S, Q d b) ∧ ∀ T, Snd F (Q d) T → (∀ b ∈ S, look T b = some (F b)) → ∀ k, N ≤ k → Φ (appr (β:=β) Φ T k,d) = some (f d) := by
    intro d
    induction d using wf.induction with
    | _ d ih =>
    intro j
    obtain ⟨S,N,s,e⟩ := (g d j).2
    have : ∃ (S' : List β) (K : ℕ), (∀ b ∈ S', Q d b) ∧ ∀ T, Snd F (Q d) T → (∀ b ∈ S', look T b = some (F b)) → ∀ k, K ≤ k → ∀ x ∈ S, look (appr (β:=β) Φ T k) x = some (Two F f x) := by
      clear e
      induction S with
      | nil => exact ⟨[],0,by simp,by simp⟩
      | cons x S ihS =>
        obtain ⟨S1,K1,q1,h1⟩ := ihS fun y m => s y (by simp [m])
        have m := s x (by simp)
        cases x with
        | inl b =>
          refine ⟨b::S1,max K1 (encode (Sum.inl b : β ⊕ δ)+2),?_,fun T t a k l y n => ?_⟩
          · intro y n
            rcases List.mem_cons.mp n with rfl|n
            exacts [m,q1 y n]
          · rcases List.mem_cons.mp n with rfl|n
            · obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
              rw [look_appr,if_pos (by omega)]
              show (look T b).map encode = _
              rw [a b (by simp)]; rfl
            · exact h1 T t (fun b n => a b (by simp [n])) k (by omega) y n
        | inr x =>
          obtain ⟨S2,K2,q2,h2⟩ := ih x m.2.1 m.1
          refine ⟨S2++S1,max K1 (max K2 (encode (Sum.inr x : β ⊕ δ)+1)+1),?_,fun T t a k l y n => ?_⟩
          · intro y n
            rcases List.mem_append.mp n with n|n
            exacts [m.2.2 y (q2 y n),q1 y n]
          · rcases List.mem_cons.mp n with rfl|n
            · obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
              rw [look_appr,if_pos (by omega)]
              show (Φ (appr (β:=β) Φ T k,x)).map encode = _
              rw [h2 T (fun b v n => t b v (m.2.2 b n)) (fun b n => a b (by simp [n])) k (by omega)]; rfl
            · exact h1 T t (fun b n => a b (by simp [n])) k (by omega) y n
    obtain ⟨S',K,q,h⟩ := this
    refine ⟨S',max K (N+1),q,fun T t a k l => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
    exact e _ (snd T _ d j t) (by rw [len]; omega) (h T t a _ (by omega))
  refine ⟨fun p => Φ (appr (β:=β) Φ p.1 p.1.length,p.2),c.comp (((appr_comp c).comp (Computable.fst.pair (Primrec.list_length.to_comp.comp .fst))).pair .snd),fun d j => ?_⟩
  obtain ⟨S,N,s,e⟩ := ex d j
  exact ⟨fun T t => (g d j).1 _ (snd T _ d j t),S,N,s,fun T t n a => e T t a _ n⟩
theorem fix_relM {f : δ → σ} {J : δ → Prop} {Q : δ → β → Prop} (μ : δ → ℕ) (h : RC (Two F f) J (Below J Q fun a b => μ a < μ b) f) : RC F J Q f := fix_rel (measure μ).wf h
theorem fix_relL {f : δ → σ} {J : δ → Prop} {Q : δ → β → Prop} (μ ν : δ → ℕ) (h : RC (Two F f) J (Below J Q fun a b => μ a < μ b ∨ μ a = μ b ∧ ν a < ν b) f) : RC F J Q f :=
  fix_rel (r:=fun a b => μ a < μ b ∨ μ a = μ b ∧ ν a < ν b) (Subrelation.wf (r:=InvImage (Prod.Lex (· < ·) (· < ·)) fun a => (μ a,ν a))
    (fun {a b} h => by rcases h with h|⟨e,h⟩; exacts [.left _ _ h,by show Prod.Lex _ _ (μ a,ν a) (μ b,ν b); rw [e]; exact .right _ h]) (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))) h

/-! ## Mutual recursion -/
section
variable {ε κ : Type} [Primcodable ε] [Primcodable κ]
/-- Two functions as one. -/
def Jt (f : δ → σ) (g : ε → κ) : δ ⊕ ε → ℕ
  | .inl d => encode (f d)
  | .inr e => encode (g e)
theorem orc_fst {G : α → ℕ} {f : δ → σ} {g : ε → κ} {j : δ ⊕ ε → α} (o : Orc G (Jt f g) j) : Orc G f fun d => j (.inl d) :=
  ⟨o.comp.comp Primrec.sumInl.to_comp,fun d => o.code (.inl d)⟩
theorem orc_snd {G : α → ℕ} {f : δ → σ} {g : ε → κ} {j : δ ⊕ ε → α} (o : Orc G (Jt f g) j) : Orc G g fun d => j (.inr d) :=
  ⟨o.comp.comp Primrec.sumInr.to_comp,fun d => o.code (.inr d)⟩
theorem RC.decoded {f : γ → σ} (h : RC F I R fun c => encode (f c)) : RC F I R f := by
  obtain ⟨Φ,c,g⟩ := h
  refine ⟨fun p => (Φ p).bind fun n => decode n,Computable.option_bind c (Computable.decode.comp .snd).to₂,fun x i => ?_⟩
  refine (g x i).bind (ψ:=fun _ n => decode n) ?_
  show Good F (R x) (fun _ => decode (encode (f x))) (f x)
  rw [encodek]; exact Good.pure _
variable {f : δ → σ} {g : ε → κ} {I1 : δ → Prop} {I2 : ε → Prop} {R1 : δ → β → Prop} {R2 : ε → β → Prop}
theorem RC.jt {G : α → ℕ} {Q : δ ⊕ ε → α → Prop} (h1 : RC G I1 (fun d => Q (.inl d)) f) (h2 : RC G I2 (fun d => Q (.inr d)) g) : RC G (Sum.elim I1 I2) Q (Jt f g) := by
  refine RC.congr (e':=fun c => Sum.casesOn (motive:=fun _ => ℕ) c (fun d => encode (f d)) fun e => encode (g e)) ?_ fun c _ => by cases c <;> rfl
  refine RC.sumCases .id ?_ ?_
  · refine (h1.app Computable.encode).sub (.of_computable .snd) ?_ ?_
    · rintro ⟨c,d⟩ ⟨i,e⟩; dsimp only at e; subst e; exact i
    · rintro ⟨c,d⟩ b ⟨i,e⟩ h; dsimp only at e; subst e; exact h
  · refine (h2.app Computable.encode).sub (.of_computable .snd) ?_ ?_
    · rintro ⟨c,d⟩ ⟨i,e⟩; dsimp only at e; subst e; exact i
    · rintro ⟨c,d⟩ b ⟨i,e⟩ h; dsimp only at e; subst e; exact h
/-- Mutual recursion of two functions, with one measure. -/
theorem fix_two (μ1 : δ → ℕ) (μ2 : ε → ℕ)
    (h1 : RC (Two F (Jt f g)) I1 (fun d => Below (Sum.elim I1 I2) (Sum.elim R1 R2) (fun a b => Sum.elim μ1 μ2 a < Sum.elim μ1 μ2 b) (.inl d)) f)
    (h2 : RC (Two F (Jt f g)) I2 (fun d => Below (Sum.elim I1 I2) (Sum.elim R1 R2) (fun a b => Sum.elim μ1 μ2 a < Sum.elim μ1 μ2 b) (.inr d)) g) :
    RC F I1 R1 f ∧ RC F I2 R2 g := by
  have h := fix_relM (F:=F) (f:=Jt f g) (J:=Sum.elim I1 I2) (Q:=Sum.elim R1 R2) (Sum.elim μ1 μ2) (RC.jt h1 h2)
  exact ⟨RC.decoded (h.sub (a:=fun d => Sum.inl d) (.of_computable Primrec.sumInl.to_comp) (fun _ i => i) fun _ _ _ r => r),
    RC.decoded (h.sub (a:=fun d => Sum.inr d) (.of_computable Primrec.sumInr.to_comp) (fun _ i => i) fun _ _ _ r => r)⟩
variable {ζ χ : Type} [Primcodable ζ] [Primcodable χ] {k : ζ → χ} {I3 : ζ → Prop} {R3 : ζ → β → Prop}
/-- Mutual recursion of three functions. -/
theorem fix_three (μ1 : δ → ℕ) (μ2 : ε → ℕ) (μ3 : ζ → ℕ)
    (h1 : RC (Two F (Jt f (Jt g k))) I1 (fun d => Below (Sum.elim I1 (Sum.elim I2 I3)) (Sum.elim R1 (Sum.elim R2 R3)) (fun a b => Sum.elim μ1 (Sum.elim μ2 μ3) a < Sum.elim μ1 (Sum.elim μ2 μ3) b) (.inl d)) f)
    (h2 : RC (Two F (Jt f (Jt g k))) I2 (fun d => Below (Sum.elim I1 (Sum.elim I2 I3)) (Sum.elim R1 (Sum.elim R2 R3)) (fun a b => Sum.elim μ1 (Sum.elim μ2 μ3) a < Sum.elim μ1 (Sum.elim μ2 μ3) b) (.inr (.inl d))) g)
    (h3 : RC (Two F (Jt f (Jt g k))) I3 (fun d => Below (Sum.elim I1 (Sum.elim I2 I3)) (Sum.elim R1 (Sum.elim R2 R3)) (fun a b => Sum.elim μ1 (Sum.elim μ2 μ3) a < Sum.elim μ1 (Sum.elim μ2 μ3) b) (.inr (.inr d))) k) :
    RC F I1 R1 f ∧ RC F I2 R2 g ∧ RC F I3 R3 k := by
  have h23 : RC (Two F (Jt f (Jt g k))) (Sum.elim I2 I3) (fun d => Below (Sum.elim I1 (Sum.elim I2 I3)) (Sum.elim R1 (Sum.elim R2 R3)) (fun a b => Sum.elim μ1 (Sum.elim μ2 μ3) a < Sum.elim μ1 (Sum.elim μ2 μ3) b) (Sum.inr d)) (Jt g k) := RC.jt h2 h3
  have h := fix_relM (F:=F) (f:=Jt f (Jt g k)) (J:=Sum.elim I1 (Sum.elim I2 I3)) (Q:=Sum.elim R1 (Sum.elim R2 R3)) (Sum.elim μ1 (Sum.elim μ2 μ3)) (RC.jt h1 h23)
  have r1 : Computable fun d : ε => (Sum.inr (Sum.inl d) : δ ⊕ (ε ⊕ ζ)) := Primrec.sumInr.to_comp.comp Primrec.sumInl.to_comp
  have r2 : Computable fun d : ζ => (Sum.inr (Sum.inr d) : δ ⊕ (ε ⊕ ζ)) := Primrec.sumInr.to_comp.comp Primrec.sumInr.to_comp
  exact ⟨RC.decoded (h.sub (a:=fun d => Sum.inl d) (.of_computable Primrec.sumInl.to_comp) (fun _ i => i) fun _ _ _ r => r),
    RC.decoded (h.sub (a:=fun d => Sum.inr (Sum.inl d)) (.of_computable r1) (fun _ i => i) fun _ _ _ r => r),
    RC.decoded (h.sub (a:=fun d => Sum.inr (Sum.inr d)) (.of_computable r2) (fun _ i => i) fun _ _ _ r => r)⟩
end
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
