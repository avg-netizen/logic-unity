import Mathlib.Computability.PartrecCode
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open Encodable
set_option linter.unusedSectionVars false
variable {α β γ δ σ τ ρ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable σ] [Primcodable τ] [Primcodable ρ]

/-! ## Tables -/
def look (T : List (Option τ)) (b : β) : Option τ := (T[encode b]?).join
def Snd (F : β → τ) (T : List (Option τ)) : Prop := ∀ b v, look T b = some v → v = F b

theorem look_comp : Computable₂ (look : List (Option τ) → β → Option τ) := by
  have h : Computable₂ fun (T : List (Option τ)) (b : β) => T[encode b]? :=
    Computable₂.comp (Primrec.list_getElem?.to_comp) Computable.fst (Computable.encode.comp Computable.snd)
  refine ((Computable.option_bind (f:=fun p : List (Option τ) × β => p.1[encode p.2]?) (g:=fun _ x => x) h Computable.snd.to₂)).of_eq fun p => ?_
  show _ = (p.1[encode p.2]?).join
  cases p.1[encode p.2]? <;> rfl

/-- The value `φ` read off a table is `v`: never wrong on a sound table, and right once finitely many allowed entries are there. -/
def Good (F : β → τ) (R : β → Prop) (φ : List (Option τ) → Option σ) (v : σ) : Prop :=
  (∀ T, Snd F T → ∀ w, φ T = some w → w = v) ∧ ∃ S : List β, (∀ b ∈ S, R b) ∧ ∀ T, Snd F T → (∀ b ∈ S, look T b = some (F b)) → φ T = some v

variable {F : β → τ} {R : β → Prop}
theorem Good.pure (v : σ) : Good F R (fun _ => some v) v := ⟨fun _ _ _ h => (Option.some.inj h).symm,[],by simp,fun _ _ _ => rfl⟩
theorem Good.bind {φ : List (Option τ) → Option σ} {ψ : List (Option τ) → σ → Option ρ} {v : σ} {w : ρ} (h : Good F R φ v) (k : Good F R (fun T => ψ T v) w) :
    Good F R (fun T => (φ T).bind (ψ T)) w := by
  obtain ⟨a,S,s,b⟩ := h
  obtain ⟨c,S',s',d⟩ := k
  refine ⟨fun T t x e => ?_,S++S',fun x m => (List.mem_append.mp m).elim (s x) (s' x),fun T t m => ?_⟩
  · obtain ⟨y,e,f⟩ := Option.bind_eq_some_iff.mp e
    obtain rfl := a T t y e
    exact c T t x f
  · show (φ T).bind (ψ T) = _
    rw [b T t fun x h => m x (List.mem_append_left _ h)]
    exact d T t fun x h => m x (List.mem_append_right _ h)
theorem Good.ask {b : β} (h : R b) : Good F R (fun T => look T b) (F b) := ⟨fun _ t v e => t b v e,[b],by simpa using h,fun _ _ m => m b (by simp)⟩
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
  have snd : ∀ k, Snd F (approx Φ k) := by
    intro k
    induction k with
    | zero => intro b v h; simp [look,approx] at h
    | succ k ih =>
      intro b v h
      rw [look_approx] at h
      split at h
      · exact (g b trivial).1 _ ih _ h
      · cases h
  have ex : ∀ b, ∃ K, ∀ k, K ≤ k → look (approx Φ k) b = some (F b) := by
    intro b
    induction b using wf.induction with
    | _ b ih =>
    obtain ⟨S,s,d⟩ := (g b trivial).2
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
    refine ⟨max K (encode b+1)+1,fun k l => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    rw [look_approx,if_pos (by omega)]
    exact d _ (snd k) (h k (by omega))
  have q0 : Computable fun p : β × ℕ => approx Φ p.2 := (approx_comp c).comp .snd
  have q : Computable₂ fun (b : β) (k : ℕ) => look (approx Φ k) b := Computable₂.comp (look_comp (β:=β) (τ:=τ)) q0 Computable.fst
  have p : Partrec fun b => Nat.rfindOpt fun k => look (approx Φ k) b := Partrec.rfindOpt q
  refine Partrec.of_eq_tot p fun b => ?_
  obtain ⟨K,h⟩ := ex b
  have dm := (Nat.rfindOpt_dom (f:=fun k => look (approx Φ k) b)).mpr ⟨K,F b,Option.mem_def.mpr (h K le_rfl)⟩
  have m := Part.get_mem dm
  obtain ⟨k,e⟩ := Nat.rfindOpt_spec m
  rwa [← snd k b _ e]

/-- Without questions: plain computability. -/
theorem RC.plain {e : γ → σ} (h : RC (fun _ : Unit => ()) (fun _ => True) (fun _ _ => True) e) : Computable e := by
  obtain ⟨Φ,c,g⟩ := h
  have s : Snd (fun _ : Unit => ()) [some ()] := fun _ _ _ => rfl
  have : ∀ x, Φ ([some ()],x) = some (e x) := fun x => (g x trivial).2.choose_spec.2 _ s fun _ _ => rfl
  exact Computable.option_some_iff.mp ((c.comp ((Computable.const [some ()]).pair Computable.id)).of_eq this)
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
