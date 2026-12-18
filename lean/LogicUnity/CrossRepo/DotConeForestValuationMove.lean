import LogicUnity.CrossRepo.DotConeForestValuationValue

/-! The move law of the A-R994 valuation `ev` (note `I1-GAIN2-BOUND-draft.md`).

* `ev_lift`: lift invariance. Raising the request levels `≥ c` by `δ` and reading against
  a frame stack shifted the same way (`FRel`) leaves `ev` unchanged, for every term.
* `Cons fs ρ`: the frame stack `ρ` carries the actual values of the captured frames `fs`
  (frame `r` is the value of its list at its owner's base, `fbase`), and owner forms
  point outward.
* `Move.ev_agree`: every move of the grammar preserves `ev` at the actual frame values:
  plain lists at their owner's base, forests and bodies at the point that is the
  enclosing unit's value. All eleven move rules, every zone.
* `ev_move_root`: hence at the roots a move preserves `(ev t []).val 0` exactly. -/
namespace LogicUnity.CrossRepo.DotConeForestValuationMove
open Ordinal
open LogicUnity.CrossRepo.DeepRequestsValue (Val look)
open LogicUnity.CrossRepo.DotConeForestValue
open LogicUnity.CrossRepo.DotConeForest (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA (O action)
open LogicUnity.TrackA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (iter_one)
open LogicUnity.CrossRepo.DeepStem

structure FRel (c δ : ℕ) (ρ ρ' : List O) : Prop where
  len : ρ'.length = ρ.length + δ
  cle : c ≤ ρ.length
  outer : ∀ r, r < c → look ρ' r = look ρ r
  inner : ∀ r, c ≤ r → look ρ' (r+δ) = look ρ r

theorem look_left {ρ : List O} (f : List O) {r : ℕ} (h : r < ρ.length) :
    look (ρ ++ f) r = look ρ r := by
  simp [look,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem look_right (ρ : List O) (f : List O) {r : ℕ} (h : ρ.length ≤ r) :
    look (ρ ++ f) r = look f (r - ρ.length) := by
  simp [look,List.getD_eq_getElem?_getD,List.getElem?_append_right h]

theorem FRel.lift {c δ : ℕ} {ρ ρ' : List O} (h : FRel c δ ρ ρ') (r : ℕ) :
    look ρ' (if r < c then r else r + δ) = look ρ r := by
  split_ifs with hr
  · exact h.outer r hr
  · exact h.inner r (not_lt.1 hr)

theorem FRel.push {c δ : ℕ} {ρ ρ' : List O} (h : FRel c δ ρ ρ') (s : O) :
    FRel c δ (ρ ++ [s]) (ρ' ++ [s]) where
  len := by simp [h.len]; omega
  cle := by have := h.cle; simp; omega
  outer r hr := by
    have := h.cle
    rw [look_left (ρ := ρ') _ (by rw [h.len]; omega),look_left (ρ := ρ) _ (by omega)]
    exact h.outer r hr
  inner r hr := by
    rcases lt_or_ge r ρ.length with hl | hl
    · rw [look_left (ρ := ρ') _ (by rw [h.len]; omega),look_left (ρ := ρ) _ hl]
      exact h.inner r hr
    · rw [look_right ρ' _ (by rw [h.len]; omega),look_right ρ _ hl,h.len]
      congr 1
      omega

theorem FRel.refl (ρ : List O) : FRel ρ.length 0 ρ ρ where
  len := rfl
  cle := le_rfl
  outer _ _ := rfl
  inner _ _ := rfl

/-- **Lift invariance of `ev`.** Raising the request levels `≥ c` by `δ` and reading
against a stack that relates by the same shift gives the same valuation. -/
theorem ev_lift {c δ : ℕ} : ∀ {z} (t : Term z) {ρ ρ' : List O}, FRel c δ ρ ρ' →
    ev (t.lift c δ) ρ' = ev t ρ := by
  intro z t
  induction t with
  | @nil z => intro ρ ρ' _; cases z <;> rfl
  | @node z i k ihi ihk =>
    intro ρ ρ' h
    have hk : ∀ s, ev (k.lift c δ) (ρ'++[s]) = ev k (ρ++[s]) := fun s => ihk (h.push s)
    cases z <;> simp only [Term.lift,ev,ihi h,ihk h,hk]
  | unit i l ihi ihl => intro ρ ρ' h; simp only [Term.lift,ev,ihi h,ihl h]
  | mark l b ihl ihb => intro ρ ρ' h; simp only [Term.lift,ev,ihl h,ihb h]
  | copy b k ihb ihk =>
    intro ρ ρ' h
    have hk : ∀ s, ev (k.lift c δ) (ρ'++[s]) = ev k (ρ++[s]) := fun s => ihk (h.push s)
    simp only [Term.lift,ev,ihb h,hk]
  | @req z r i k ihi ihk =>
    intro ρ ρ' h
    have hk : ∀ s, ev (k.lift c δ) (ρ'++[s]) = ev k (ρ++[s]) := fun s => ihk (h.push s)
    have hl : ∀ s, look (ρ'++[s]) (if r < c then r else r + δ) = look (ρ++[s]) r :=
      fun s => (h.push s).lift r
    cases z <;> simp only [Term.lift,ev,ihi h,ihk h,hk,hl,h.lift r]
  | om i ihi => intro ρ ρ' h; simp only [Term.lift,ev,ihi h]
  | kf => intro ρ ρ' _; rfl
  | donors => intro ρ ρ' _; rfl


/-! ### Frame stacks that carry the actual frame values -/

def fbase : Form → List O → O
  | none, _ => 0
  | some c, ρ => look ρ c

def FormLt (f : Form) (n : ℕ) : Prop := ∀ c, f = some c → c < n

structure Cons (fs : List Cap) (ρ : List O) : Prop where
  len : ρ.length = fs.length
  val : ∀ r (h : r < fs.length),
    look ρ r = (ev (fs[r]).list (ρ.take r)).val (fbase (fs[r]).form (ρ.take r))
  form : ∀ r (h : r < fs.length), FormLt (fs[r]).form r

theorem look_take {ρ : List O} {c r : ℕ} (h : r < c) : look (ρ.take c) r = look ρ r := by
  simp [look,List.getD_eq_getElem?_getD,h]

theorem look_snoc (ρ : List O) (s : O) : look (ρ ++ [s]) ρ.length = s := by
  rw [look_right _ _ le_rfl]; simp [look]

theorem look_beyond {ρ : List O} {r : ℕ} (h : ρ.length ≤ r) : look ρ r = 0 := by
  simp [look,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem fbase_take {f : Form} {c : ℕ} (hf : FormLt f c) (ρ : List O) :
    fbase f (ρ.take c) = fbase f ρ := by
  cases f with
  | none => rfl
  | some c' => exact look_take (hf c' rfl)

theorem fbase_snoc {f : Form} {ρ : List O} (hf : FormLt f ρ.length) (s : O) :
    fbase f (ρ ++ [s]) = fbase f ρ := by
  cases f with
  | none => rfl
  | some c' => exact look_left _ (hf c' rfl)

theorem FRel.take {ρ : List O} {c : ℕ} (hc : c ≤ ρ.length) :
    FRel c (ρ.length - c) (ρ.take c) ρ where
  len := by simp; omega
  cle := by simp; omega
  outer r hr := (look_take hr).symm
  inner r hr := by
    rw [look_beyond (by omega),look_beyond (by simp; omega)]

/-- The material of frame `c`, lifted to the current depth, read at its owner's base, is
the frame's value. -/
theorem mat_val {fs : List Cap} {ρ : List O} (hc : Cons fs ρ) {c : ℕ} (h : c < fs.length) :
    (ev ((fs[c]).list.lift c (fs.length - c)) ρ).val (fbase (fs[c]).form ρ) = look ρ c := by
  have hl : c ≤ ρ.length := by rw [hc.len]; omega
  have fr : FRel c (fs.length - c) (ρ.take c) ρ := by rw [← hc.len]; exact FRel.take hl
  rw [ev_lift _ fr,← fbase_take (hc.form c h) ρ,← hc.val c h]

theorem mat_val_snoc {gs : List Cap} {F : Cap} {ρ : List O} (hc : Cons (gs ++ [F]) ρ) :
    (ev (F.list.lift gs.length 1) ρ).val (fbase F.form ρ) = look ρ gs.length := by
  have h := mat_val hc (c := gs.length) (by simp)
  simpa using h

theorem Cons.push {fs : List Cap} {ρ : List O} (hc : Cons fs ρ) {own : Form}
    (ho : FormLt own fs.length) (i : Items) :
    Cons (fs ++ [⟨own,i⟩]) (ρ ++ [(ev i ρ).val (fbase own ρ)]) where
  len := by simp [hc.len]
  val r h := by
    rcases lt_or_ge r fs.length with hr | hr
    · rw [List.getElem_append_left hr,look_left _ (by rw [hc.len]; exact hr),
        List.take_append_of_le_length (by rw [hc.len]; exact hr.le)]
      exact hc.val r hr
    · have e : r = fs.length := by simp at h; omega
      subst e
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self,List.getElem_cons_zero]
      rw [← hc.len,look_snoc,List.take_left' rfl]
  form r h := by
    rcases lt_or_ge r fs.length with hr | hr
    · rw [List.getElem_append_left hr]; exact hc.form r hr
    · have e : r = fs.length := by simp at h; omega
      subst e
      rw [List.getElem_append_right (by omega)]
      simpa using ho

/-! ### The move law -/

open LogicUnity.Lanes.AstraA3 (Zone)

/-- What a move preserves, by zone: plain lists agree at their owner's base; forests and
bodies agree at the point that is the value of the enclosing unit's frame. -/
def MAgree (fs : List Cap) (own : Form) : {z : Zone} → Term z → Term z → Prop
  | .roots, t, u => ∀ ρ, Cons fs ρ → (ev t ρ).val (fbase own ρ) = (ev u ρ).val (fbase own ρ)
  | .kids, t, u => ∀ ρ, Cons fs ρ → (ev t ρ).val (fbase own ρ) = (ev u ρ).val (fbase own ρ)
  | .items, t, u => ∀ ρ, Cons fs ρ → (ev t ρ).val (fbase own ρ) = (ev u ρ).val (fbase own ρ)
  | .forest, t, u => ∀ ρ s, Cons fs (ρ ++ [s]) → (ev t ρ).op s = (ev u ρ).op s
  | .body, t, u => ∀ ρ s, Cons fs (ρ ++ [s]) → ∀ g, (ev t ρ).act g s = (ev u ρ).act g s

theorem Cons.snoc_len {fs : List Cap} {ρ : List O} {s : O} (hc : Cons fs (ρ ++ [s])) :
    fs.length = ρ.length + 1 := by have := hc.len; simp at this; omega

/-- **The move law of `ev`, at actual frame values.** -/
theorem Move.ev_agree {fs : List Cap} {own : Form} {t u : Term z} (h : Term.Move fs own t u)
    {A : ℕ → Prop} (ht : t.Ok A fs.length) (hA : ∀ r, A r → r < fs.length)
    (ho : FormLt own fs.length) (hz : z = .roots ∨ z = .kids → fs = []) :
    MAgree fs own t u := by
  induction h generalizing A with
  | @node z fs own i k k' h ih =>
    have hk := ih ht.2 hA (fun _ h => by cases h)
      (fun h' => hz (by cases z <;> simp_all [Zone.under]))
    cases z with
    | roots =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact congrArg (fun y => (ev i ρ).val (fbase own ρ) + ω^y) e
    | kids =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact congrArg (fun y => (ev i ρ).val (fbase own ρ) + ω^y) e
    | items =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact congrArg (fun y => (ev i ρ).val (fbase own ρ) + ω^y) e
    | forest =>
      intro ρ s hc; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e; simp only [ev]
      exact congrArg (fun y => Hier (ev i ρ).op (ω^y) s) e
    | body =>
      intro ρ s hc g; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e
      simp only [Val.act,ev]
      exact congrArg (fun y => it (ev i ρ).stem (ω^((ev i ρ).val s + ω^y)) g s) e
  | @req z fs own c i k k' h ih =>
    have hk := ih ht.2.2 hA (fun _ h => by cases h; exact hA _ ht.1) (fun h' => by cases h' <;> simp_all)
    cases z with
    | roots =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact congrArg (fun y => (ev i ρ).val (fbase own ρ) + ω^y) e
    | kids =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact congrArg (fun y => (ev i ρ).val (fbase own ρ) + ω^y) e
    | items =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact congrArg (fun y => (ev i ρ).val (fbase own ρ) + ω^y) e
    | forest =>
      intro ρ s hc; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e; simp only [ev]
      exact congrArg (fun y => Hier (ev i ρ).op (ω^y) s) e
    | body =>
      intro ρ s hc g; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e
      simp only [Val.act,ev]
      exact congrArg (fun y => it (ev i ρ).stem (ω^((ev i ρ).val s + ω^y)) g s) e
  | @unit fs own i l l' h ih =>
    have hl := ih (A := A) (by simpa using ht.2) (fun r hr => by have := hA r hr; simp; omega)
      (fun c hc => by have := ho c hc; simp; omega) (by simp)
    intro ρ hc
    have e := hl ρ _ (hc.push ho i)
    simp only [ev,e]
  | @mark fs own l b b' h ih =>
    have hb := ih (A := fun r => A r ∨ r+1 = fs.length) ht.2
      (fun r hr => by rcases hr with hr | hr; exact hA r hr; omega) ho (by simp)
    intro ρ s hc
    simp only [ev,hb ρ s hc]
  | @deep fs own b k k' h ih =>
    intro ρ s hc g
    have hlen := hc.snoc_len
    have hk := ih ht.2 hA (fun c hc' => by cases hc'; omega) (by simp)
    have e := hk (ρ ++ [s]) hc
    have hs : look (ρ ++ [s]) (fs.length - 1) = s := by
      rw [show fs.length - 1 = ρ.length by omega]; exact look_snoc ρ s
    simp only [fbase,hs] at e
    rw [Val.act_zero _ rfl,Val.act_zero _ rfl]
    exact congrArg (fun y => deepStem (y - s) (ev b ρ).stem ((ev b ρ).val s) g s) e
  | @unit0 fs own i =>
    intro ρ hc
    cases own with
    | none => rfl
    | some c => rfl
  | @mark0 gs F own l =>
    intro ρ s hc
    have hm := mat_val_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    change (ev (Term.nil : Body) ρ).act (ev l ρ).op s = _
    rw [Val.act_zero _ rfl]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change Delta (ev l ρ).op s = Hier (ev l ρ).op (ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val 0)) s
      exact (congrArg (fun y => Hier (ev l ρ).op (ω^y) s) hm).symm
    · simp only [fbase] at hm
      change Delta (ev l ρ).op s = Hier (ev l ρ).op
        (ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c))) s
      exact (congrArg (fun y => Hier (ev l ρ).op (ω^y) s) hm).symm
  | @copy gs F own b =>
    intro ρ s hc g
    have hm := mat_val_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    rw [Val.act_zero _ rfl]
    change deepStem (s - s) (ev b ρ).stem ((ev b ρ).val s) g s = _
    rw [Ordinal.sub_self,deepStem_zero]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change it (ev b ρ).stem (ω^((ev b ρ).val s + ω^s)) g s = it (ev b ρ).stem
        (ω^((ev b ρ).val s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val 0))) g s
      exact (congrArg (fun y => it (ev b ρ).stem (ω^((ev b ρ).val s + ω^y)) g s) hm).symm
    · simp only [fbase] at hm
      change it (ev b ρ).stem (ω^((ev b ρ).val s + ω^s)) g s = it (ev b ρ).stem
        (ω^((ev b ρ).val s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c)))) g s
      exact (congrArg (fun y => it (ev b ρ).stem (ω^((ev b ρ).val s + ω^y)) g s) hm).symm
  | @reqLeaf z fs own c i hc' =>
    cases z with
    | roots => exact absurd hc' (by rw [hz (.inl rfl)]; simp)
    | kids => exact absurd hc' (by rw [hz (.inr rfl)]; simp)
    | items =>
      intro ρ hcs
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change (ev i ρ).val (fbase own ρ) + ω^(look ρ c) =
          (ev i ρ).val (fbase own ρ) +
          ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) ρ).val 0)
        exact (congrArg (fun y => (ev i ρ).val (fbase own ρ) + ω^y) hm).symm
      · rw [hF] at hm; simp only [fbase] at hm
        change (ev i ρ).val (fbase own ρ) + ω^(look ρ c) =
          (ev i ρ).val (fbase own ρ) +
          ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) ρ).val (look ρ c'))
        exact (congrArg (fun y => (ev i ρ).val (fbase own ρ) + ω^y) hm).symm
    | forest =>
      intro ρ s hcs
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change Hier (ev i ρ).op (ω^(look (ρ ++ [s]) c)) s =
          Hier (ev i ρ).op
          (ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val 0)) s
        exact (congrArg (fun y => Hier (ev i ρ).op (ω^y) s) hm).symm
      · rw [hF] at hm; simp only [fbase] at hm
        change Hier (ev i ρ).op (ω^(look (ρ ++ [s]) c)) s =
          Hier (ev i ρ).op
          (ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val (look (ρ ++ [s]) c'))) s
        exact (congrArg (fun y => Hier (ev i ρ).op (ω^y) s) hm).symm
    | body =>
      intro ρ s hcs g
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change it (ev i ρ).stem (ω^((ev i ρ).val s + ω^(look (ρ ++ [s]) c))) g s =
          it (ev i ρ).stem (ω^((ev i ρ).val s +
          ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val 0))) g s
        exact (congrArg (fun y => it (ev i ρ).stem (ω^((ev i ρ).val s + ω^y)) g s) hm).symm
      · rw [hF] at hm; simp only [fbase] at hm
        change it (ev i ρ).stem (ω^((ev i ρ).val s + ω^(look (ρ ++ [s]) c))) g s =
          it (ev i ρ).stem (ω^((ev i ρ).val s +
          ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val (look (ρ ++ [s]) c')))) g s
        exact (congrArg (fun y => it (ev i ρ).stem (ω^((ev i ρ).val s + ω^y)) g s) hm).symm
  | @om fs own i =>
    intro ρ hc
    have hc2 := hc.push ho i
    have hm := mat_val_snoc hc2
    have hs : look (ρ ++ [(ev i ρ).val (fbase own ρ)]) fs.length = (ev i ρ).val (fbase own ρ) :=
      hc.len ▸ look_snoc ρ _
    rw [hs] at hm
    cases own with
    | none =>
      simp only [fbase] at hm
      change deepStem (ω^((ev i ρ).val 0)) Delta 0 (action 0) ((ev i ρ).val 0) =
        (ev (Term.copy .nil (Term.X none .nil (i.lift fs.length 1))) ρ).act (action 0) ((ev i ρ).val 0)
      rw [Val.act_zero _ rfl]
      generalize (ev i ρ).val 0 = y at hm ⊢
      change _ = deepStem ((y + ω^((ev (i.lift fs.length 1) (ρ ++ [y])).val 0)) - y) Delta 0 (action 0) y
      have e2 : (y + ω^((ev (i.lift fs.length 1) (ρ ++ [y])).val 0)) - y = ω^y := by
        rw [hm]; exact Ordinal.add_sub_cancel _ _
      exact (congrArg (fun a => deepStem a Delta 0 (action 0) y) e2).symm
    | some c =>
      simp only [fbase] at hm
      have hcl : c < ρ.length := by rw [hc.len]; exact ho c rfl
      rw [look_left _ hcl] at hm
      change deepStem (ω^((ev i ρ).val (look ρ c))) Delta 0 (action 0) ((ev i ρ).val (look ρ c)) =
        (ev (Term.copy .nil (Term.X (some c) .nil (i.lift fs.length 1))) ρ).act (action 0)
          ((ev i ρ).val (look ρ c))
      rw [Val.act_zero _ rfl]
      change _ = deepStem (((ev i ρ).val (look ρ c) + ω^((ev (i.lift fs.length 1)
        (ρ ++ [(ev i ρ).val (look ρ c)])).val (look (ρ ++ [(ev i ρ).val (look ρ c)]) c))) -
          (ev i ρ).val (look ρ c)) Delta 0 (action 0) ((ev i ρ).val (look ρ c))
      rw [look_left _ hcl]
      generalize (ev i ρ).val (look ρ c) = y at hm ⊢
      have e2 : (y + ω^((ev (i.lift fs.length 1) (ρ ++ [y])).val (look ρ c))) - y = ω^y := by
        rw [hm]; exact Ordinal.add_sub_cancel _ _
      exact (congrArg (fun a => deepStem a Delta 0 (action 0) y) e2).symm
  | @kf gs F own =>
    intro ρ s hc
    have hm := mat_val_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    change deepStem (ω^s) Delta 0 (action 0) s =
      (ev (Term.copy .nil (Term.X F.form .nil (F.list.lift gs.length 1))) ρ).act (action 0) s
    rw [Val.act_zero _ rfl]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change _ = deepStem ((s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val 0)) - s) Delta 0 (action 0) s
      have e2 : (s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val 0)) - s = ω^s := by
        rw [hm]; exact Ordinal.add_sub_cancel _ _
      exact (congrArg (fun a => deepStem a Delta 0 (action 0) s) e2).symm
    · simp only [fbase] at hm
      change _ = deepStem ((s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c))) - s)
        Delta 0 (action 0) s
      have e2 : (s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c))) - s = ω^s := by
        rw [hm]; exact Ordinal.add_sub_cancel _ _
      exact (congrArg (fun a => deepStem a Delta 0 (action 0) s) e2).symm

  | donors n => intro ρ s _; exact donorMacro n ρ s

/-- **The move law of `ev` at the roots (equality).** -/
theorem ev_move_root {t u : Roots} (h : Term.Move [] none t u) (ht : t.Ok LogicUnity.CrossRepo.DotConeForest.Top 0) :
    (ev t []).val 0 = (ev u []).val 0 :=
  Move.ev_agree h ht (fun _ h => h.elim) (fun _ h => by cases h) (fun _ => rfl) []
    ⟨rfl,fun r h => by simp at h,fun r h => by simp at h⟩


end LogicUnity.CrossRepo.DotConeForestValuationMove

#print axioms LogicUnity.CrossRepo.DotConeForestValuationMove.ev_lift
#print axioms LogicUnity.CrossRepo.DotConeForestValuationMove.Move.ev_agree
#print axioms LogicUnity.CrossRepo.DotConeForestValuationMove.ev_move_root
