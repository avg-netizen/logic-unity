import LogicUnity.CrossRepo.DeepRequestsSyntax

/-! Scoping is preserved by moves and limits. `Ctx` is the syntactic shadow of
`Placed`: every captured frame's list is scoped by a set of levels below its own
level, contained in the current set, and naming its owner's cap. -/
namespace LogicUnity.CrossRepo.DeepRequests
open LogicUnity.Lanes.AstraA3 (Zone)

/-- The levels a lifted list may name. -/
def shiftSet (c δ : ℕ) (B : ℕ → Prop) : ℕ → Prop :=
  fun r => (r < c ∧ B r) ∨ (c + δ ≤ r ∧ B (r - δ))

namespace Term

theorem lift_ok (s : Term z) {c δ : ℕ} {B : ℕ → Prop} {n : ℕ} (hs : s.Ok B n) (hcn : c ≤ n)
    (hz : z = .forest ∨ z = .body → c < n) : (s.lift c δ).Ok (shiftSet c δ B) (n+δ) := by
  induction s generalizing B n with
  | nil | kf => trivial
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
end LogicUnity.CrossRepo.DeepRequests

#print axioms LogicUnity.CrossRepo.DeepRequests.Term.Move.ok
#print axioms LogicUnity.CrossRepo.DeepRequests.Term.Lim.ok
