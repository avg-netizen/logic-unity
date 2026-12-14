import LogicUnity.CrossRepo.DeepRequestsScope

/-! The termination measure of moves (generated from the `delay` of `DeepItemsSyntax`).
The delay of the active chain counts the moves before a limit or a leaf. An empty list
under a request-form owner with cap `c` is exposed: its delay is that of frame `c`'s
list plus one. Frame delays are computed from the captured lists (`delays`). -/
namespace LogicUnity.CrossRepo.DeepRequests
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

end Term
end LogicUnity.CrossRepo.DeepRequests
