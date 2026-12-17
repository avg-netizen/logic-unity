import LogicUnity.CrossRepo.DotConeForestRules

/-! Scoping is preserved by moves and limits. `Ctx` is the syntactic shadow of
`Placed`: every captured frame's list is scoped by a set of levels below its own
level, contained in the current set, and naming its owner's cap. -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.Lanes.AstraA3 (Zone)

/-- The levels a lifted list may name. -/
def shiftSet (c δ : ℕ) (B : ℕ → Prop) : ℕ → Prop :=
  fun r => (r < c ∧ B r) ∨ (c + δ ≤ r ∧ B (r - δ))

namespace Term

theorem lift_ok (s : Term z) {c δ : ℕ} {B : ℕ → Prop} {n : ℕ} (hs : s.Ok B n) (hcn : c ≤ n)
    (hz : z = .forest ∨ z = .body → c < n) : (s.lift c δ).Ok (shiftSet c δ B) (n+δ) := by
  induction s generalizing B n with
  | nil | kf | donors => trivial
  | @node z i k hi hk =>
    exact ⟨hi hs.1 hcn hz,hk hs.2 hcn (fun h => (under_inner z h).elim)⟩
  | unit i l hi hl =>
    refine ⟨hi hs.1 hcn (by simp),?_⟩
    have := hl hs.2 (by omega) (fun _ => by omega)
    rwa [show n+1+δ = n+δ+1 by omega] at this
  | mark l b hl hb =>
    have hc := hz (.inl rfl)
    refine ⟨hl hs.1 hcn hz,?_⟩
    refine Ok.mono (hb hs.2 hcn (fun _ => hc)) ?_
    intro r hr
    rcases hr with ⟨h1,h2 | h2⟩ | ⟨h1,h2 | h2⟩
    · exact .inl (.inl ⟨h1,h2⟩)
    · omega
    · exact .inl (.inr ⟨h1,h2⟩)
    · right; omega
  | copy b k hb hk => exact ⟨hb hs.1 hcn hz,hk hs.2 hcn (by simp)⟩
  | @req z x i k hi hk =>
    refine ⟨?_,hi hs.2.1 hcn hz,hk hs.2.2 hcn (by simp)⟩
    split
    · exact .inl ⟨by assumption,hs.1⟩
    · exact .inr ⟨by omega,by simpa using hs.1⟩
  | om i hi => exact hi hs hcn hz

/-- A list captured at its own level and named only below it lifts into any set
containing what it names. -/
theorem lift_top_ok (s : Items) {c δ : ℕ} {B A : ℕ → Prop} (hs : s.Ok B c) (hB : ∀ x, B x → x < c ∧ A x) :
    (s.lift c δ).Ok A (c+δ) := by
  refine Ok.mono (s.lift_ok hs le_rfl (by simp)) ?_
  intro r hr
  rcases hr with ⟨_,h⟩ | ⟨h1,h2⟩
  · exact (hB r h).2
  · have := (hB _ h2).1; omega

theorem X_ok {f : Form} {i : Term z} {k : Items} {A : ℕ → Prop} {n : ℕ}
    (hz : z = .items ∨ z = .forest ∨ z = .body) (hi : i.Ok A n) (hk : k.Ok A n)
    (hf : ∀ x, f = some x → A x) : (X f i k).Ok A n := by
  rcases hz with rfl | rfl | rfl <;> cases f <;> first
    | exact ⟨hi,hk⟩ | exact ⟨hf _ rfl,hi,hk⟩

end Term

/-- Syntactic context of a position. -/
structure Ctx (z : Zone) (fs : List Cap) (own : Form) (A : ℕ → Prop) : Prop where
  lt : ∀ r, A r → r < fs.length
  top : z = .roots ∨ z = .kids → fs = []
  inner : z = .forest ∨ z = .body → fs ≠ []
  own : z = .items → ∀ x, own = some x → A x
  body : z = .body → A (fs.length - 1)
  frames : ∀ r (h : r < fs.length), ∃ B : ℕ → Prop, (fs[r]'h).list.Ok B r ∧
    (∀ x, B x → x < r ∧ A x) ∧ (∀ x, (fs[r]'h).form = some x → B x)

namespace Ctx
variable {fs : List Cap} {own : Form} {A : ℕ → Prop}

theorem root : Ctx .roots [] none (fun _ => False) :=
  ⟨fun _ h => h.elim,fun _ => rfl,by simp,by simp,by simp,fun r h => by simp at h⟩

theorem mono_frames (hc : Ctx z fs own A) {A' : ℕ → Prop} (h : ∀ r, A r → A' r) :
    ∀ r (h : r < fs.length), ∃ B : ℕ → Prop, (fs[r]'h).list.Ok B r ∧
      (∀ x, B x → x < r ∧ A' x) ∧ (∀ x, (fs[r]'h).form = some x → B x) := by
  intro r hr
  obtain ⟨B,h1,h2,h3⟩ := hc.frames r hr
  exact ⟨B,h1,fun x hx => ⟨(h2 x hx).1,h _ (h2 x hx).2⟩,h3⟩

theorem inner_zone (hc : Ctx z fs own A) (hne : fs ≠ []) : z = .items ∨ z = .forest ∨ z = .body := by
  cases z with
  | roots => exact (hne (hc.top (.inl rfl))).elim
  | kids => exact (hne (hc.top (.inr rfl))).elim
  | items => exact .inl rfl
  | forest => exact .inr (.inl rfl)
  | body => exact .inr (.inr rfl)

theorem node (hc : Ctx z fs own A) : Ctx z.under fs none A := by
  refine ⟨hc.lt,fun h => ?_,fun h => (Term.under_inner z h).elim,by simp,
    fun h => (Term.under_inner z (.inr h)).elim,hc.frames⟩
  cases z <;> simp_all [Zone.under]
  exact hc.top (.inl rfl)

theorem req (hc : Ctx z fs own A) {c : ℕ} (hA : A c) : Ctx .items fs (some c) A :=
  ⟨hc.lt,by simp,by simp,fun _ x hx => by cases hx; exact hA,by simp,hc.frames⟩

theorem unit (hc : Ctx .items fs own A) {i : Items} (hi : i.Ok A fs.length) :
    Ctx .forest (fs ++ [⟨own,i⟩]) own A := by
  refine ⟨fun r hr => by have := hc.lt r hr; simp; omega,by simp,by simp,by simp,by simp,?_⟩
  intro r hr
  by_cases h : r < fs.length
  · rw [List.getElem_append_left h]; exact hc.frames r h
  · have e : r = fs.length := by simp at hr; omega
    subst e
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self,List.getElem_cons_zero]
    exact ⟨A,hi,fun x hx => ⟨hc.lt x hx,hx⟩,fun x hx => hc.own rfl x hx⟩

theorem mark (hc : Ctx .forest fs own A) : Ctx .body fs own (fun r => A r ∨ r+1 = fs.length) := by
  have hne := hc.inner (.inl rfl)
  have hpos : 0 < fs.length := List.length_pos_of_ne_nil hne
  refine ⟨fun r hr => ?_,by simp,fun _ => hne,by simp,fun _ => .inr (by omega),
    hc.mono_frames (fun r h => .inl h)⟩
  rcases hr with hr | hr
  · exact hc.lt r hr
  · omega

theorem copy (hc : Ctx .body fs own A) : Ctx .items fs (some (fs.length-1)) A :=
  ⟨hc.lt,by simp,by simp,fun _ x hx => by cases hx; exact hc.body rfl,by simp,hc.frames⟩

end Ctx

namespace Term

/-- Moves preserve scoping. -/
theorem Move.ok {fs : List Cap} {own : Form} {t u : Term z} (h : Move fs own t u)
    {A : ℕ → Prop} (hc : Ctx z fs own A) (ht : t.Ok A fs.length) : u.Ok A fs.length := by
  induction h generalizing A with
  | node h ih => exact ⟨ht.1,ih hc.node ht.2⟩
  | req h ih => exact ⟨ht.1,ht.2.1,ih (hc.req ht.1) ht.2.2⟩
  | @unit fs own i l l' h ih =>
    have := ih (hc.unit ht.1) (by simpa using ht.2)
    exact ⟨ht.1,by simpa using this⟩
  | mark h ih => exact ⟨ht.1,ih hc.mark ht.2⟩
  | deep h ih => exact ⟨ht.1,ih hc.copy ht.2⟩
  | unit0 => exact X_ok (.inl rfl) ht.1 ht.1 (hc.own rfl)
  | @mark0 gs F own l =>
    obtain ⟨B,hB1,hB2,hB3⟩ := hc.frames gs.length (by simp)
    simp only [List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero] at hB1 hB2 hB3
    refine X_ok (.inr (.inl rfl)) ht.1 ?_ (fun x hx => (hB2 x (hB3 x hx)).2)
    simpa using F.list.lift_top_ok (δ := 1) hB1 hB2
  | @copy gs F own b =>
    obtain ⟨B,hB1,hB2,hB3⟩ := hc.frames gs.length (by simp)
    simp only [List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero] at hB1 hB2 hB3
    refine X_ok (.inr (.inr rfl)) ht.1 ?_ (fun x hx => (hB2 x (hB3 x hx)).2)
    simpa using F.list.lift_top_ok (δ := 1) hB1 hB2
  | @reqLeaf z fs own c i hr =>
    obtain ⟨B,hB1,hB2,hB3⟩ := hc.frames c hr
    refine X_ok (hc.inner_zone (List.ne_nil_of_length_pos (by omega))) ht.2.1 ?_
      (fun x hx => (hB2 x (hB3 x hx)).2)
    have := (fs[c]'hr).list.lift_top_ok (δ := fs.length - c) hB1 hB2
    rwa [show c + (fs.length - c) = fs.length by omega] at this
  | @om fs own i =>
    refine ⟨ht,trivial,trivial,X_ok (.inl rfl) trivial ?_ (fun x hx => .inl (hc.own rfl x hx))⟩
    refine Ok.mono (i.lift_top_ok (δ := 1) ht (fun x hx => ⟨hc.lt x hx,hx⟩)) ?_
    exact fun r hr => .inl hr
  | @kf gs F own =>
    obtain ⟨B,hB1,hB2,hB3⟩ := hc.frames gs.length (by simp)
    simp only [List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero] at hB1 hB2 hB3
    refine ⟨trivial,trivial,X_ok (.inl rfl) trivial ?_ (fun x hx => .inl (hB2 x (hB3 x hx)).2)⟩
    refine Ok.mono (by simpa using F.list.lift_top_ok (δ := 1) hB1 hB2) ?_
    exact fun r hr => .inl hr

  | donors n =>
    have P (B : ℕ → Prop) (k : ℕ) : (pending (n+1)).Ok B k := by cases n <;> trivial
    exact ⟨P _ _,trivial,trivial,P _ _⟩

theorem rep_ok (step : Term z → Term z) {A : ℕ → Prop} {n : ℕ}
    (hs : ∀ j : Term z, j.Ok A n → (step j).Ok A n) (i : Term z) (hi : i.Ok A n) :
    ∀ k, (rep step k i).Ok A n
  | 0 => hi
  | k+1 => by rw [rep_succ]; exact hs _ (rep_ok step hs i hi k)

/-- Limits preserve scoping. -/
theorem Lim.ok {t : Term z} {f : ℕ → Term z} (h : Lim t f) {A : ℕ → Prop} {n : ℕ}
    (ht : t.Ok A n) : ∀ m, (f m).Ok A n := by
  induction h generalizing A n with
  | node h ih => exact fun m => ⟨ht.1,ih ht.2 m⟩
  | req h ih => exact fun m => ⟨ht.1,ht.2.1,ih ht.2.2 m⟩
  | unit h ih => exact fun m => ⟨ht.1,ih ht.2 m⟩
  | mark h ih => exact fun m => ⟨ht.1,ih ht.2 m⟩
  | deep h ih => exact fun m => ⟨ht.1,ih ht.2 m⟩
  | nodeLeaf i k => exact fun m => rep_ok (fun j => .node j k) (fun j hj => ⟨hj,ht.2.1⟩) i ht.1 _
  | reqLeaf c i k => exact fun m => rep_ok (A := A) (n := n) (fun j => .req c j k) (fun j hj => by simp only [Term.Ok]; exact ⟨ht.1,hj,ht.2.2.1⟩) i ht.2.1 _
  | unitLeaf i l => exact fun m => rep_ok (fun j => .unit j l) (fun j hj => ⟨hj,ht.2.1⟩) i ht.1 _
  | markLeaf l b => exact fun m => rep_ok (fun j => .mark j b) (fun j hj => ⟨hj,ht.2.1⟩) l ht.1 _
  | copyLeaf b k => exact fun m => rep_ok (fun x => .copy x k) (fun j hj => ⟨hj,ht.2.1⟩) b ht.1 _

end Term
end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.Term.Move.ok
#print axioms LogicUnity.CrossRepo.DotConeForest.Term.Lim.ok


/-! The termination measure of moves (generated from the `delay` of `DeepItemsSyntax`).
The delay of the active chain counts the moves before a limit or a leaf. An empty list
under a request-form owner with cap `c` is exposed: its delay is that of frame `c`'s
list plus one. Frame delays are computed from the captured lists (`delays`). -/
namespace LogicUnity.CrossRepo.DotConeForest
open LogicUnity.Lanes.AstraA3 (Zone)

namespace Term

def delay : Term z → List ℕ → Form → ℕ
  | .nil, ds, own => match own with
    | none => 0
    | some c => ds.getD c 0 + 1
  | .node _ k, ds, _ => k.delay ds none
  | .req c _ k, ds, _ => k.delay ds (some c)
  | .unit i l, ds, own => match l with
    | .nil => i.delay ds own + 1
    | _ => l.delay (ds ++ [i.delay ds own]) own
  | .mark _ b, ds, own => match b with
    | .nil => ds.getD (ds.length-1) 0 + 1
    | _ => b.delay ds own
  | .copy _ k, ds, _ => k.delay ds (some (ds.length-1))
  | .om i, ds, own => i.delay ds own + 1
  | .kf, ds, _ => ds.getD (ds.length-1) 0 + 1
  | .donors n, ds, _ => ds.getD (ds.length-1) 0 + 1 + 2*(n+1)

theorem delay_unit {i : Items} {l : Forest} (h : l ≠ .nil) (ds : List ℕ) (own : Form) :
    (unit i l).delay ds own = l.delay (ds ++ [i.delay ds own]) own := by
  cases l <;> simp_all [delay]

theorem delay_mark {l : Forest} {b : Body} (h : b ≠ .nil) (ds : List ℕ) (own : Form) :
    (mark l b).delay ds own = b.delay ds own := by
  cases b <;> simp_all [delay]

theorem lift_ne_nil {t : Term z} {a δ : ℕ} (h : t ≠ .nil) : t.lift a δ ≠ .nil := by
  cases t <;> simp_all [lift]

theorem X_delay {f : Form} {i : Term z} {k : Items} (hz : z = .items ∨ z = .forest ∨ z = .body)
    (ds : List ℕ) (own : Form) : (X f i k).delay ds own = k.delay ds f := by
  rcases hz with rfl | rfl | rfl <;> cases f <;> rfl

theorem X_ne_nil {f : Form} {i : Term z} {k : Items} (hz : z = .items ∨ z = .forest ∨ z = .body) :
    X f i k ≠ .nil := by
  rcases hz with rfl | rfl | rfl <;> cases f <;> simp [X]

end Term

/-- The comparison of delay lists, as `Rel` compares frame stacks. -/
structure DRel (a δ : ℕ) (A : ℕ → Prop) (ds ds' : List ℕ) : Prop where
  am : a ≤ ds.length
  len : ds'.length = ds.length + δ
  inA : ∀ r, A r → r < ds.length
  outer : ∀ r, A r → r < a → ds'.getD r 0 = ds.getD r 0
  inner : ∀ r, a ≤ r → r < ds.length → ds'.getD (r+δ) 0 = ds.getD r 0

theorem getD_append_left' {ds : List ℕ} (f : List ℕ) {r : ℕ} (h : r < ds.length) :
    (ds ++ f).getD r 0 = ds.getD r 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem getD_concat' (ds : List ℕ) (x : ℕ) : (ds ++ [x]).getD ds.length 0 = x := by
  simp [List.getD_eq_getElem?_getD]

namespace DRel
variable {a δ : ℕ} {A : ℕ → Prop} {ds ds' : List ℕ}

theorem push (h : DRel a δ A ds ds') (x : ℕ) : DRel a δ A (ds ++ [x]) (ds' ++ [x]) where
  am := by have := h.am; simp; omega
  len := by simp [h.len]; omega
  inA r hr := by have := h.inA r hr; simp; omega
  outer r hr hra := by
    rw [getD_append_left' _ (h.inA r hr),getD_append_left' _ (by have := h.inA r hr; rw [h.len]; omega)]
    exact h.outer r hr hra
  inner r har hr := by
    simp only [List.length_append,List.length_singleton] at hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · rw [getD_append_left' _ hr,getD_append_left' _ (by rw [h.len]; omega)]
      exact h.inner r har hr
    · rw [getD_concat',show ds.length+δ = ds'.length by rw [h.len],getD_concat']

theorem top (h : DRel a δ A ds ds') (ha : a < ds.length) :
    DRel a δ (fun r => A r ∨ r+1 = ds.length) ds ds' where
  am := h.am
  len := h.len
  inA r hr := by rcases hr with hr | hr; exact h.inA r hr; omega
  outer r hr hra := by rcases hr with hr | hr; exact h.outer r hr hra; omega
  inner := h.inner

end DRel

def liftF (a δ : ℕ) : Form → Form
  | none => none
  | some x => some (if x < a then x else x+δ)

theorem Term.delay_lift (t : Term z) {a δ : ℕ} {A : ℕ → Prop} {ds ds' : List ℕ} {own : Form}
    (ht : t.Ok A ds.length) (h : DRel a δ A ds ds') (hz : z = .forest ∨ z = .body → a < ds.length)
    (hown : ∀ x, own = some x → x < ds.length ∧ (x < a → A x)) :
    (t.lift a δ).delay ds' (liftF a δ own) = t.delay ds own := by
  induction t generalizing A ds ds' own with
  | nil =>
    cases own with
    | none => rfl
    | some x =>
      obtain ⟨h1,h2⟩ := hown x rfl
      simp only [lift,liftF,delay]
      split
      · rw [h.outer x (h2 (by assumption)) (by assumption)]
      · rw [h.inner x (by omega) h1]
  | @node z i k hi hk =>
    exact hk ht.2 h (fun hz' => (under_inner z hz').elim) (own := none) (fun x hx => by cases hx)
  | @req z c i k hi hk =>
    have := hk ht.2.2 h (by simp) (own := some c)
      (fun x hx => by cases hx; exact ⟨h.inA c ht.1,fun _ => ht.1⟩)
    simpa [lift,delay,liftF] using this
  | unit i l hi hl =>
    have ei := hi ht.1 h (by simp) hown
    by_cases hl0 : l = .nil
    · subst hl0; simp only [lift,delay]; rw [ei]
    · rw [show (unit i l).lift a δ = unit (i.lift a δ) (l.lift a δ) from rfl,
        delay_unit (lift_ne_nil hl0),delay_unit hl0,ei]
      have hl' : l.Ok A (ds ++ [i.delay ds own]).length := by simpa using ht.2
      have := hl hl' (h.push _) (fun _ => by have := h.am; simp; omega)
        (fun x hx => ⟨by have := (hown x hx).1; simp; omega,(hown x hx).2⟩)
      have e : (liftF a δ own) = liftF a δ own := rfl
      rwa [e] at this
  | mark l b hl hb =>
    have ha := hz (.inl rfl)
    by_cases hb0 : b = .nil
    · subst hb0
      simp only [lift,delay]
      rw [h.len,show ds.length+δ-1 = ds.length-1+δ by omega,h.inner _ (by omega) (by omega)]
    · rw [show (mark l b).lift a δ = mark (l.lift a δ) (b.lift a δ) from rfl,
        delay_mark (lift_ne_nil hb0),delay_mark hb0]
      exact hb ht.2 (h.top ha) (fun _ => ha) (fun x hx => ⟨(hown x hx).1,fun hxa => .inl ((hown x hx).2 hxa)⟩)
  | copy b k hb hk =>
    have ha := hz (.inr rfl)
    have := hk ht.2 h (by simp) (own := some (ds.length-1))
      (fun x hx => by cases hx; exact ⟨by omega,fun _ => by omega⟩)
    simp only [lift,delay]
    rw [h.len,show ds.length+δ-1 = ds.length-1+δ by omega]
    simpa [liftF,show ¬ ds.length - 1 < a by omega] using this
  | om i hi =>
    simp only [lift,delay]; rw [hi ht h hz hown]
  | kf =>
    have ha := hz (.inl rfl)
    simp only [lift,delay]
    rw [h.len,show ds.length+δ-1 = ds.length-1+δ by omega,h.inner _ (by omega) (by omega)]

  | donors n =>
    have ha := hz (.inl rfl)
    simp only [lift,delay]
    rw [h.len,show ds.length+δ-1 = ds.length-1+δ by omega,h.inner _ (by omega) (by omega)]

/-- The delays of the captured frames. -/
def delays (fs : List Cap) : List ℕ := fs.foldl (fun ds F => ds ++ [F.list.delay ds F.form]) []

theorem delays_concat (fs : List Cap) (F : Cap) :
    delays (fs ++ [F]) = delays fs ++ [F.list.delay (delays fs) F.form] := by
  simp [delays,List.foldl_append]

theorem length_delays (fs : List Cap) : (delays fs).length = fs.length := by
  induction fs using List.reverseRecOn with
  | nil => rfl
  | append_singleton fs F ih => simp [delays_concat,ih]

theorem delays_take (fs : List Cap) (c : ℕ) : (delays fs).take c = delays (fs.take c) := by
  induction fs using List.reverseRecOn generalizing c with
  | nil => simp [delays]
  | append_singleton fs F ih =>
    rw [delays_concat]
    by_cases h : c ≤ fs.length
    · rw [List.take_append_of_le_length (by rw [length_delays]; exact h),
        List.take_append_of_le_length h,ih]
    · rw [List.take_of_length_le (by simp [length_delays]; omega),
        List.take_of_length_le (by simp; omega),delays_concat]

theorem delays_getD (fs : List Cap) (c : ℕ) (h : c < fs.length) :
    (delays fs).getD c 0 = (fs[c]'h).list.delay (delays (fs.take c)) (fs[c]'h).form := by
  induction fs using List.reverseRecOn generalizing c with
  | nil => simp at h
  | append_singleton fs F ih =>
    rw [delays_concat]
    by_cases hc : c < fs.length
    · rw [getD_append_left' _ (by rw [length_delays]; exact hc),ih c hc,
        List.getElem_append_left hc,List.take_append_of_le_length hc.le]
    · have e : c = fs.length := by simp at h; omega
      subst e
      have e1 : (fs ++ [F])[fs.length]'h = F := by simp
      have e2 : (fs ++ [F]).take fs.length = fs := by simp
      have := getD_concat' (delays fs) (F.list.delay (delays fs) F.form)
      rw [length_delays] at this
      simpa [e1,e2] using this

theorem getD_take' (l : List ℕ) {r x : ℕ} (h : x < r) : (l.take r).getD x 0 = l.getD x 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt h]

/-- The material of frame `r` hung at the current depth has the delay of that frame. -/
theorem cap_delay {fs : List Cap} {own : Form} {A : ℕ → Prop} (hc : Ctx z fs own A) (r : ℕ)
    (hr : r < fs.length) :
    ((fs[r]'hr).list.lift r (fs.length - r)).delay (delays fs) (fs[r]'hr).form =
      (delays fs).getD r 0 := by
  obtain ⟨B,hB1,hB2,hB3⟩ := hc.frames r hr
  have hlt : (delays (fs.take r)).length = r := by simp [length_delays]; omega
  have e := (fs[r]'hr).list.delay_lift (a := r) (δ := fs.length - r) (ds := delays (fs.take r))
    (ds' := delays fs) (own := (fs[r]'hr).form) (by rwa [hlt])
    ⟨by omega,by rw [hlt,length_delays]; omega,fun x hx => by rw [hlt]; exact (hB2 x hx).1,
      fun x hx hxr => by rw [← delays_take,getD_take' _ hxr],fun x h1 h2 => by omega⟩ (by simp)
    (fun x hx => ⟨by rw [hlt]; exact (hB2 x (hB3 x hx)).1,fun _ => hB3 x hx⟩)
  have hf : liftF r (fs.length - r) (fs[r]'hr).form = (fs[r]'hr).form := by
    cases hF : (fs[r]'hr).form with
    | none => rfl
    | some x => have := (hB2 x (hB3 x hF)).1; simp [liftF,this]
  rw [hf] at e
  rw [e,delays_getD fs r hr]

theorem cap_delay_last {gs : List Cap} {F : Cap} {own : Form} {A : ℕ → Prop}
    (hc : Ctx z (gs ++ [F]) own A) :
    (F.list.lift gs.length 1).delay (delays (gs ++ [F])) F.form =
      (delays (gs ++ [F])).getD ((delays (gs ++ [F])).length - 1) 0 := by
  have := cap_delay hc gs.length (by simp)
  simp only [List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero,
    List.length_append,List.length_singleton,Nat.add_sub_cancel_left] at this
  rw [this,length_delays]; simp

namespace Term

theorem Move.ne_nil {fs : List Cap} {own : Form} {t u : Term z} (h : Move fs own t u)
    (hz : z = .items ∨ z = .forest ∨ z = .body) : u ≠ .nil := by
  cases h <;> first | exact X_ne_nil hz | simp

/-- Each move lowers the delay by one. -/
theorem Move.decreases {fs : List Cap} {own : Form} {t u : Term z} (h : Move fs own t u)
    {A : ℕ → Prop} (hc : Ctx z fs own A) (ht : t.Ok A fs.length) :
    u.delay (delays fs) own + 1 = t.delay (delays fs) own := by
  induction h generalizing A with
  | node h ih => exact ih hc.node ht.2
  | req h ih => exact ih (hc.req ht.1) ht.2.2
  | @unit fs own i l l' h ih =>
    rw [delay_unit (h.ne_nil (.inr (.inl rfl))),delay_unit h.nonempty]
    have := ih (hc.unit ht.1) (by simpa using ht.2)
    rwa [delays_concat] at this
  | @mark fs own l b b' h ih =>
    rw [delay_mark (h.ne_nil (.inr (.inr rfl))),delay_mark h.nonempty]
    exact ih hc.mark ht.2
  | @deep fs own b k k' h ih =>
    have := ih hc.copy ht.2
    simp only [delay]; rwa [length_delays]
  | @unit0 fs own i =>
    rw [X_delay (.inl rfl)]; rfl
  | @mark0 gs F own l =>
    obtain ⟨B,hB1,hB2,hB3⟩ := hc.frames gs.length (by simp)
    simp only [List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero] at hB1 hB2 hB3
    rw [X_delay (.inr (.inl rfl)),delays_concat]
    have hl := (delays gs).length
    have e := F.list.delay_lift (a := gs.length) (δ := 1) (ds := delays gs)
      (ds' := delays gs ++ [F.list.delay (delays gs) F.form]) (own := F.form)
      (by rwa [length_delays]) ⟨by simp [length_delays],by simp,
        fun r hr => by rw [length_delays]; exact (hB2 r hr).1,
        fun r hr _ => getD_append_left' _ (by rw [length_delays]; exact (hB2 r hr).1),
        fun r h1 h2 => by rw [length_delays] at h2; omega⟩ (by simp)
      (fun x hx => ⟨by rw [length_delays]; exact (hB2 x (hB3 x hx)).1,fun _ => hB3 x hx⟩)
    have hf : liftF gs.length 1 F.form = F.form := by
      cases hF : F.form with
      | none => rfl
      | some x => have := (hB2 x (hB3 x hF)).1; simp [liftF,this]
    rw [hf] at e
    rw [e]; simp only [delay]
    rw [show (delays gs ++ [F.list.delay (delays gs) F.form]).length - 1 = (delays gs).length by simp,
      getD_concat']
  | @copy gs F own b =>
    rw [X_delay (.inr (.inr rfl)),cap_delay_last hc]; rfl
  | @reqLeaf z fs own c i hr =>
    rw [X_delay (hc.inner_zone (List.ne_nil_of_length_pos (by omega))),cap_delay hc c hr]; rfl
  | @om fs own i =>
    rw [delay_unit (by simp),delay_mark (by simp)]
    simp only [delay]
    rw [X_delay (.inl rfl)]
    have hown : ∀ x, own = some x → x < (delays fs).length ∧ (x < fs.length → A x) :=
      fun x hx => ⟨by rw [length_delays]; exact hc.lt x (hc.own rfl x hx),fun _ => hc.own rfl x hx⟩
    have e := i.delay_lift (a := fs.length) (δ := 1) (ds := delays fs)
      (ds' := delays fs ++ [i.delay (delays fs) own]) (own := own) (by rwa [length_delays])
      ⟨by simp [length_delays],by simp,fun r hr => by rw [length_delays]; exact hc.lt r hr,
        fun r hr _ => getD_append_left' _ (by rw [length_delays]; exact hc.lt r hr),
        fun r h1 h2 => by rw [length_delays] at h2; omega⟩ (by simp) hown
    have hf : liftF fs.length 1 own = own := by
      cases hF : own with
      | none => rfl
      | some x => have := hc.lt x (hc.own rfl x hF); simp [liftF,this]
    rw [hf] at e
    rw [e]
  | @kf gs F own =>
    rw [delay_mark (by simp)]
    simp only [delay]
    rw [X_delay (.inl rfl),cap_delay_last hc]

  | @donors fs own n =>
    let ds := delays fs
    change (Term.mark (pending (n+1)) (.copy .nil (.unit .nil (pending (n+1))))).delay ds own + 1 =
      (Term.donors n).delay ds own
    rw [delay_mark (by simp)]
    let v := ds.getD (ds.length-1) 0 + 1
    have len : (ds++[v]).length-1=ds.length := by simp
    have get : (ds++[v]).getD ds.length 0=v := by
      rw [getD_concat']
    cases n with
    | zero => simp only [pending,delay,show ds.getD (ds.length-1) 0 + 1=v from rfl,len,get] <;> omega
    | succ n => simp only [pending,delay,show ds.getD (ds.length-1) 0 + 1=v from rfl,len,get] <;> omega

end Term
end LogicUnity.CrossRepo.DotConeForest


/-! The exact rank theorem of the request grammar, relative to a valuation
(generated from `DeepItemsRank`). Any valuation of scoped root terms satisfying the
four local laws (empty, leaf, move, limit) is the raw rank. The rank is unique, so
at most one lawful valuation exists on scoped terms. Exhibiting one is the value
conjecture of A-R994 section 4; it is not done here. -/
namespace LogicUnity.CrossRepo.DotConeForest
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (emptyRegs Approaches)

/-- No frame level is in scope at the roots. -/
def Top : ℕ → Prop := fun _ => False

/-- The local laws that pin a valuation of root terms to the raw rank. -/
structure Lawful (V : Roots → Ordinal.{0}) : Prop where
  nil : V .nil = 0
  leaf : ∀ i : Roots, i.Ok Top 0 → V (.node i .nil) = V i + 1
  move : ∀ t u : Roots, Term.Move [] none t u → t.Ok Top 0 → V u = V t
  lim : ∀ (t : Roots) (f : ℕ → Roots), Term.Lim t f → t.Ok Top 0 →
    Approaches (fun m => V (f m)) (V t)

/-- Evaluation after any stable ranked prefix. -/
theorem rank_append {V : Roots → Ordinal.{0}} (hV : Lawful V) {R : Pat} {β : Ordinal.{0}}
    (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) β)
    (t : Roots) (ht : t.Ok Top 0) : HasRankRaw ((Cursor.mk R emptyRegs []).read t) (β+V t) := by
  let c : Cursor := ⟨R,emptyRegs,[]⟩
  have hb : c.Bounded := by
    have h3 := c.start_ge
    refine ⟨?_,by simp [c]⟩
    change 0 < c.start ∧ 0 < c.start ∧ 0 < c.start ∧ 0 < c.start
    omega
  have hc : Placed .roots [] none Top c :=
    ⟨⟨hb,by simp [c],by simp,fun _ => rfl,by simp,by simp,by simp⟩,rfl,
      fun r h => by simp at h,fun _ h => h.elim,by simp,by simp,by simp⟩
  have hctx : Ctx .roots [] none Top := Ctx.root
  suffices H : ∀ α : Ordinal.{0}, ∀ n : ℕ, ∀ t : Roots, t.Ok Top 0 → V t = α →
      t.delay [] none = n → HasRankRaw (c.read t) (β+V t) from H _ _ _ ht rfl rfl
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ihα =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro x hx hv hd
      rcases Term.classify (fs := []) (own := none) x hx (fun r h => h.elim) (by simp) with
        rfl | ⟨i,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
      · rw [Cursor.read_nil,hV.nil,add_zero]; exact hr
      · have hi : i.Ok Top 0 := hx.1
        have val := hV.leaf i hi
        have lt : V i < α := hv ▸ val ▸ lt_add_one _
        have rank := ihα _ lt _ i hi rfl rfl
        rw [val,← add_assoc,Cursor.read_leaf]
        apply HasRankRaw.succ
        · change Raw.case (base ++ c.extra i.word ++ [nodeRow 0 _]) = _
          rw [case_node,if_pos rfl]
        · rwa [List.dropLast_concat]
      · obtain ⟨k,_,hM⟩ := hm.raw hc hx hs
        have eq := hV.move x u hm hx
        have less : u.delay [] none < n := by
          have e := hm.decreases hctx hx
          simp only [delays,List.foldl_nil] at e
          omega
        have rank := ihn _ less u (hm.ok hctx hx) (eq.trans hv) rfl
        rw [← eq]; exact rank_of_moves hM rank
      · obtain ⟨hk,hE⟩ := hl.raw c hb
        have conv := hV.lim x f hl hx
        have total := conv.map (isNormal_add_right β)
        rw [← total.2]
        exact .lim _ _ hk (fun m => hE (m+1))
          (fun m => ihα _ (hv ▸ conv.1 (m+1)) _ _ (hl.ok hx (m+1)) rfl rfl)

/-- **Exact rank theorem, relative to a lawful valuation.** -/
theorem Term.rank {V : Roots → Ordinal.{0}} (hV : Lawful V) (t : Roots) (ht : t.Ok Top 0) :
    HasRankRaw t.rows (V t) := by
  have H := rank_append hV (R := []) (β := 0) (stable_of_local (by decide)) (.zero rfl) t ht
  simpa [Term.rows,Cursor.read,Cursor.extra,Cursor.start,Cursor.front,base] using H

theorem Term.rank_iff {V : Roots → Ordinal.{0}} (hV : Lawful V) (t : Roots) (ht : t.Ok Top 0)
    (α : Ordinal.{0}) : HasRankRaw t.rows α ↔ α = V t :=
  ⟨fun h => hasRankRaw_unique h (t.rank hV ht),fun h => h ▸ t.rank hV ht⟩

/-- Two lawful valuations agree on every scoped root term. -/
theorem Lawful.unique {V W : Roots → Ordinal.{0}} (hV : Lawful V) (hW : Lawful W) (t : Roots)
    (ht : t.Ok Top 0) : V t = W t :=
  hasRankRaw_unique (t.rank hV ht) (t.rank hW ht)

end LogicUnity.CrossRepo.DotConeForest

#print axioms LogicUnity.CrossRepo.DotConeForest.Term.rank
#print axioms LogicUnity.CrossRepo.DotConeForest.Lawful.unique

#print axioms LogicUnity.CrossRepo.DotConeForest.Term.Move.decreases
