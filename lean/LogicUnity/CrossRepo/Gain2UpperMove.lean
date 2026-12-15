import LogicUnity.CrossRepo.DeepRequestsLimitInv
import LogicUnity.CrossRepo.DeepRequestsBoundMove

/-! The off-point move inequality for the A-R994 valuation `ev` (note
`notes/drafts/I1-GAIN2-UPPER-draft.md`, target 1 of A-R1011's list).

`Move.ev_agree` (A-R1002) says a move preserves `ev` *at the actual frame values*
(`Cons`: frame `r` is exactly the value of its own list). A point-functional copy-head
stem reads its list at inner points `t` above the actual value, where a move does change
the value (a request leaf turns `ω^t` into `ω^s₀`). This file proves the one-sided law at
such frames.

* `SCons fs ρ` (*super-consistent* frames): the stack has the right length, owner forms
  point outward, and every frame **dominates** the value of its own list read against
  the frames outside it: `(ev fs[r].list (ρ.take r)).val (fbase …) ≤ look ρ r`.
  Actual frames are super-consistent (`Cons.scons`); raising the innermost frame keeps
  super-consistency (`SCons.raise_last`).
* `Move.ev_le`: **every move of the grammar does not increase `ev` at super-consistent
  frames**, in every zone and for all eleven rules: plain lists at their owner's base,
  forests at the point that is the innermost frame, bodies at that point against every
  expansive operator. Three rules are strict decreases in general (`mark0`, `copy`,
  `reqLeaf`, `kf` read the material's value `≤` the frame where the parent read the
  frame itself); the others are congruences or exact.
* `incr_move_le`: hence the increment of a copy head does not increase under a move of
  its list, at every point `t` that dominates the actual frame value.
* `offpoint_needed`: the hypothesis cannot be dropped: below the actual frame value a
  request leaf move increases the value (`1 < ω`). -/
namespace LogicUnity.CrossRepo.Gain2Upper

open Ordinal LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound LogicUnity.CrossRepo.DeepRequestsLimit
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)

/-! ### Super-consistent frames -/

/-- Frames that dominate the values of their own lists. -/
structure SCons (fs : List Cap) (ρ : List O) : Prop where
  len : ρ.length = fs.length
  val : ∀ r (h : r < fs.length),
    (ev (fs[r]).list (ρ.take r)).val (fbase (fs[r]).form (ρ.take r)) ≤ look ρ r
  form : ∀ r (h : r < fs.length), FormLt (fs[r]).form r

theorem Cons.scons {fs : List Cap} {ρ : List O} (h : Cons fs ρ) : SCons fs ρ :=
  ⟨h.len,fun r h' => (h.val r h').ge,h.form⟩

theorem SCons.snoc_len {fs : List Cap} {ρ : List O} {s : O} (hc : SCons fs (ρ ++ [s])) :
    fs.length = ρ.length + 1 := by have := hc.len; simp at this; omega

/-- Raising the innermost frame keeps super-consistency. -/
theorem SCons.raise_last {fs : List Cap} {ρ : List O} {s t : O} (hc : SCons fs (ρ ++ [s]))
    (hst : s ≤ t) : SCons fs (ρ ++ [t]) where
  len := by simp [← hc.snoc_len]
  val r h := by
    have hl := hc.snoc_len
    rcases lt_or_ge r ρ.length with hr | hr
    · have e1 : (ρ ++ [t]).take r = (ρ ++ [s]).take r := by
        rw [List.take_append_of_le_length hr.le,List.take_append_of_le_length hr.le]
      rw [e1,look_left _ hr]
      have := hc.val r h
      rwa [look_left _ hr] at this
    · have e : r = ρ.length := by omega
      subst e
      have e1 : (ρ ++ [t]).take ρ.length = (ρ ++ [s]).take ρ.length := by simp
      rw [e1,look_snoc]
      have := hc.val ρ.length h
      rw [look_snoc] at this
      exact this.trans hst
  form := hc.form

theorem SCons.push {fs : List Cap} {ρ : List O} (hc : SCons fs ρ) {own : Form}
    (ho : FormLt own fs.length) (i : Items) :
    SCons (fs ++ [⟨own,i⟩]) (ρ ++ [(ev i ρ).val (fbase own ρ)]) where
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

/-- The material of frame `c`, lifted to the current depth and read at its owner's base,
is at most the frame. -/
theorem mat_le {fs : List Cap} {ρ : List O} (hc : SCons fs ρ) {c : ℕ} (h : c < fs.length) :
    (ev ((fs[c]).list.lift c (fs.length - c)) ρ).val (fbase (fs[c]).form ρ) ≤ look ρ c := by
  have hl : c ≤ ρ.length := by rw [hc.len]; omega
  have fr : FRel c (fs.length - c) (ρ.take c) ρ := by rw [← hc.len]; exact FRel.take hl
  rw [ev_lift _ fr,← fbase_take (hc.form c h) ρ]
  exact hc.val c h

theorem mat_le_snoc {gs : List Cap} {F : Cap} {ρ : List O} (hc : SCons (gs ++ [F]) ρ) :
    (ev (F.list.lift gs.length 1) ρ).val (fbase F.form ρ) ≤ look ρ gs.length := by
  have h := mat_le hc (c := gs.length) (by simp)
  simpa using h

/-- Reading a list one frame deeper after lifting by one gives its value (no consistency
needed). -/
theorem lift_snoc_val {ρ : List O} {own : Form} (ho : FormLt own ρ.length) (i : Items) (y : O) :
    (ev (i.lift ρ.length 1) (ρ ++ [y])).val (fbase own (ρ ++ [y])) = (ev i ρ).val (fbase own ρ) := by
  have fr : FRel ρ.length 1 ρ (ρ ++ [y]) := by
    have := FRel.take (ρ := ρ ++ [y]) (c := ρ.length) (by simp)
    simpa using this
  rw [ev_lift _ fr,fbase_snoc ho]

/-! ### The move inequality -/

/-- What a move does not increase, by zone, at super-consistent frames. -/
def MLe (fs : List Cap) (own : Form) : {z : Zone} → Term z → Term z → Prop
  | .roots, t, u => ∀ ρ, SCons fs ρ → (ev u ρ).val (fbase own ρ) ≤ (ev t ρ).val (fbase own ρ)
  | .kids, t, u => ∀ ρ, SCons fs ρ → (ev u ρ).val (fbase own ρ) ≤ (ev t ρ).val (fbase own ρ)
  | .items, t, u => ∀ ρ, SCons fs ρ → (ev u ρ).val (fbase own ρ) ≤ (ev t ρ).val (fbase own ρ)
  | .forest, t, u => ∀ ρ s, SCons fs (ρ ++ [s]) → (ev u ρ).op s ≤ (ev t ρ).op s
  | .body, t, u => ∀ ρ s, SCons fs (ρ ++ [s]) → ∀ g, Exp g → (ev u ρ).act g s ≤ (ev t ρ).act g s

private theorem opow_mono {a b : O} (h : a ≤ b) : ω^a ≤ ω^b := opow_le_opow_right omega0_pos h

private theorem body_raises (b : Body) (ρ : List O) : Raises (ev b ρ).stem :=
  ((inv_body b).1 ρ).2.1

private theorem forest_exp (l : Forest) (ρ : List O) : ∀ x, x < (ev l ρ).op x :=
  ((inv_forest l).1 ρ).1.1

/-- **The off-point move inequality for `ev`.** At frames that dominate the values of
their own lists, no move of the grammar increases the value, in any zone. -/
theorem Move.ev_le {fs : List Cap} {own : Form} {t u : Term z} (h : Term.Move fs own t u)
    {A : ℕ → Prop} (ht : t.Ok A fs.length) (hA : ∀ r, A r → r < fs.length)
    (ho : FormLt own fs.length) (hz : z = .roots ∨ z = .kids → fs = []) :
    MLe fs own t u := by
  induction h generalizing A with
  | @node z fs own i k k' h ih =>
    have hk := ih ht.2 hA (fun _ h => by cases h)
      (fun h' => hz (by cases z <;> simp_all [Zone.under]))
    cases z with
    | roots =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact add_le_add le_rfl (opow_mono e)
    | kids =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact add_le_add le_rfl (opow_mono e)
    | items =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact add_le_add le_rfl (opow_mono e)
    | forest =>
      intro ρ s hc; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e; simp only [ev]
      exact Hier_idx_mono (forest_exp i ρ) s (opow_mono e)
    | body =>
      intro ρ s hc g hg; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e
      simp only [Val.act,ev]
      exact (it_strict (body_raises i ρ) hg s).monotone
        (opow_mono (add_le_add le_rfl (opow_mono e)))
  | @req z fs own c i k k' h ih =>
    have hk := ih ht.2.2 hA (fun _ h => by cases h; exact hA _ ht.1) (fun h' => by cases h' <;> simp_all)
    cases z with
    | roots =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact add_le_add le_rfl (opow_mono e)
    | kids =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact add_le_add le_rfl (opow_mono e)
    | items =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [ev]
      exact add_le_add le_rfl (opow_mono e)
    | forest =>
      intro ρ s hc; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e; simp only [ev]
      exact Hier_idx_mono (forest_exp i ρ) s (opow_mono e)
    | body =>
      intro ρ s hc g hg; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e
      simp only [Val.act,ev]
      exact (it_strict (body_raises i ρ) hg s).monotone
        (opow_mono (add_le_add le_rfl (opow_mono e)))
  | @unit fs own i l l' h ih =>
    have hl := ih (A := A) (by simpa using ht.2) (fun r hr => by have := hA r hr; simp; omega)
      (fun c hc => by have := ho c hc; simp; omega) (by simp)
    intro ρ hc
    have e := hl ρ _ (hc.push ho i)
    simp only [ev]
    exact e
  | @mark fs own l b b' h ih =>
    have hb := ih (A := fun r => A r ∨ r+1 = fs.length) ht.2
      (fun r hr => by rcases hr with hr | hr; exact hA r hr; omega) ho (by simp)
    intro ρ s hc
    simp only [ev]
    exact hb ρ s hc _ (forest_exp l ρ)
  | @deep fs own b k k' h ih =>
    intro ρ s hc g hg
    have hlen := hc.snoc_len
    have hk := ih ht.2 hA (fun c hc' => by cases hc'; omega) (by simp)
    have e := hk (ρ ++ [s]) hc
    have hs : look (ρ ++ [s]) (fs.length - 1) = s := by
      rw [show fs.length - 1 = ρ.length by omega]; exact look_snoc ρ s
    simp only [fbase,hs] at e
    rw [Val.act_zero _ rfl,Val.act_zero _ rfl]
    exact stem_mono (body_raises b ρ) _ hg s _ (sub_mono e s)
  | @unit0 fs own i =>
    intro ρ hc
    cases own with
    | none => exact le_rfl
    | some c => exact le_rfl
  | @mark0 gs F own l =>
    intro ρ s hc
    have hm := mat_le_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    change _ ≤ (ev (Term.nil : Body) ρ).act (ev l ρ).op s
    rw [Val.act_zero _ rfl]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change Hier (ev l ρ).op (ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val 0)) s ≤ Delta (ev l ρ).op s
      exact Hier_idx_mono (forest_exp l ρ) s (opow_mono hm)
    · simp only [fbase] at hm
      change Hier (ev l ρ).op
        (ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c))) s ≤ Delta (ev l ρ).op s
      exact Hier_idx_mono (forest_exp l ρ) s (opow_mono hm)
  | @copy gs F own b =>
    intro ρ s hc g hg
    have hm := mat_le_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    rw [Val.act_zero (ev (Term.copy b .nil) ρ) rfl]
    change _ ≤ deepStem (s - s) (ev b ρ).stem ((ev b ρ).val s) g s
    rw [Ordinal.sub_self,deepStem_zero]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change it (ev b ρ).stem
        (ω^((ev b ρ).val s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val 0))) g s ≤
        it (ev b ρ).stem (ω^((ev b ρ).val s + ω^s)) g s
      exact (it_strict (body_raises b ρ) hg s).monotone
        (opow_mono (add_le_add le_rfl (opow_mono hm)))
    · simp only [fbase] at hm
      change it (ev b ρ).stem (ω^((ev b ρ).val s +
        ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c)))) g s ≤
        it (ev b ρ).stem (ω^((ev b ρ).val s + ω^s)) g s
      exact (it_strict (body_raises b ρ) hg s).monotone
        (opow_mono (add_le_add le_rfl (opow_mono hm)))
  | @reqLeaf z fs own c i hc' =>
    cases z with
    | roots => exact absurd hc' (by rw [hz (.inl rfl)]; simp)
    | kids => exact absurd hc' (by rw [hz (.inr rfl)]; simp)
    | items =>
      intro ρ hcs
      have hm := mat_le hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change (ev i ρ).val (fbase own ρ) +
          ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) ρ).val 0) ≤
          (ev i ρ).val (fbase own ρ) + ω^(look ρ c)
        exact add_le_add le_rfl (opow_mono hm)
      · rw [hF] at hm; simp only [fbase] at hm
        change (ev i ρ).val (fbase own ρ) +
          ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) ρ).val (look ρ c')) ≤
          (ev i ρ).val (fbase own ρ) + ω^(look ρ c)
        exact add_le_add le_rfl (opow_mono hm)
    | forest =>
      intro ρ s hcs
      have hm := mat_le hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change Hier (ev i ρ).op
          (ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val 0)) s ≤
          Hier (ev i ρ).op (ω^(look (ρ ++ [s]) c)) s
        exact Hier_idx_mono (forest_exp i ρ) s (opow_mono hm)
      · rw [hF] at hm; simp only [fbase] at hm
        change Hier (ev i ρ).op
          (ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val
            (look (ρ ++ [s]) c'))) s ≤
          Hier (ev i ρ).op (ω^(look (ρ ++ [s]) c)) s
        exact Hier_idx_mono (forest_exp i ρ) s (opow_mono hm)
    | body =>
      intro ρ s hcs g hg
      have hm := mat_le hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change it (ev i ρ).stem (ω^((ev i ρ).val s +
          ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val 0))) g s ≤
          it (ev i ρ).stem (ω^((ev i ρ).val s + ω^(look (ρ ++ [s]) c))) g s
        exact (it_strict (body_raises i ρ) hg s).monotone
          (opow_mono (add_le_add le_rfl (opow_mono hm)))
      · rw [hF] at hm; simp only [fbase] at hm
        change it (ev i ρ).stem (ω^((ev i ρ).val s +
          ω^((ev ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val
            (look (ρ ++ [s]) c')))) g s ≤
          it (ev i ρ).stem (ω^((ev i ρ).val s + ω^(look (ρ ++ [s]) c))) g s
        exact (it_strict (body_raises i ρ) hg s).monotone
          (opow_mono (add_le_add le_rfl (opow_mono hm)))
  | @om fs own i =>
    intro ρ hc
    have hlen : ρ.length = fs.length := hc.len
    have hm := lift_snoc_val (ρ := ρ) (own := own) (by rw [hlen]; exact ho) i
      ((ev i ρ).val (fbase own ρ))
    rw [hlen] at hm
    cases own with
    | none =>
      simp only [fbase] at hm
      change (ev (Term.copy .nil (Term.X none .nil (i.lift fs.length 1))) ρ).act (action 0)
        ((ev i ρ).val 0) ≤ deepStem (ω^((ev i ρ).val 0)) Delta 0 (action 0) ((ev i ρ).val 0)
      rw [Val.act_zero _ rfl]
      generalize (ev i ρ).val 0 = y at hm ⊢
      change deepStem ((y + ω^((ev (i.lift fs.length 1) (ρ ++ [y])).val 0)) - y) Delta 0
        (action 0) y ≤ _
      rw [hm,Ordinal.add_sub_cancel]
    | some c =>
      simp only [fbase] at hm
      have hcl : c < ρ.length := by rw [hc.len]; exact ho c rfl
      rw [look_left _ hcl] at hm
      change (ev (Term.copy .nil (Term.X (some c) .nil (i.lift fs.length 1))) ρ).act (action 0)
          ((ev i ρ).val (look ρ c)) ≤
        deepStem (ω^((ev i ρ).val (look ρ c))) Delta 0 (action 0) ((ev i ρ).val (look ρ c))
      rw [Val.act_zero _ rfl]
      change deepStem (((ev i ρ).val (look ρ c) + ω^((ev (i.lift fs.length 1)
        (ρ ++ [(ev i ρ).val (look ρ c)])).val (look (ρ ++ [(ev i ρ).val (look ρ c)]) c))) -
          (ev i ρ).val (look ρ c)) Delta 0 (action 0) ((ev i ρ).val (look ρ c)) ≤ _
      rw [look_left _ hcl]
      generalize (ev i ρ).val (look ρ c) = y at hm ⊢
      rw [hm,Ordinal.add_sub_cancel]
  | @kf gs F own =>
    intro ρ s hc
    have hm := mat_le_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    change (ev (Term.copy .nil (Term.X F.form .nil (F.list.lift gs.length 1))) ρ).act (action 0) s ≤
      deepStem (ω^s) Delta 0 (action 0) s
    rw [Val.act_zero _ rfl]
    have hD : Raises Delta := raises_B 0
    have hg : Exp (action 0) := (calibrates 0).expansive
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change deepStem ((s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val 0)) - s) Delta 0
        (action 0) s ≤ _
      rw [Ordinal.add_sub_cancel]
      exact stem_mono hD 0 hg s _ (opow_mono hm)
    · simp only [fbase] at hm
      change deepStem ((s + ω^((ev (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c))) - s)
        Delta 0 (action 0) s ≤ _
      rw [Ordinal.add_sub_cancel]
      exact stem_mono hD 0 hg s _ (opow_mono hm)

/-- **Copy-head increments do not increase under a move of the list**, at every point
`t` whose frame stack is super-consistent, in particular at every `t` above the actual
value of the innermost frame (`SCons.raise_last`). -/
theorem incr_move_le {fs : List Cap} {k k' : Items}
    (h : Term.Move fs (some (fs.length - 1)) k k') {A : ℕ → Prop} (hk : k.Ok A fs.length)
    (hA : ∀ r, A r → r < fs.length) {ρ : List O} {t : O} (hc : SCons fs (ρ ++ [t])) :
    incr k' ρ t ≤ incr k ρ t := by
  have hlen := hc.snoc_len
  have e := Move.ev_le h hk hA (fun c hc' => by cases hc'; omega) (by simp) (ρ ++ [t]) hc
  have hs : look (ρ ++ [t]) (fs.length - 1) = t := by
    rw [show fs.length - 1 = ρ.length by omega]; exact look_snoc ρ t
  simp only [fbase,hs] at e
  exact sub_mono e t

/-- The same, from the actual value `s₀` of the innermost frame upward. -/
theorem incr_move_le_above {fs : List Cap} {k k' : Items}
    (h : Term.Move fs (some (fs.length - 1)) k k') {A : ℕ → Prop} (hk : k.Ok A fs.length)
    (hA : ∀ r, A r → r < fs.length) {ρ : List O} {s₀ t : O} (hc : Cons fs (ρ ++ [s₀]))
    (hst : s₀ ≤ t) : incr k' ρ t ≤ incr k ρ t :=
  incr_move_le h hk hA ((Cons.scons hc).raise_last hst)

/-! ### The hypothesis is needed -/

/-- Below the actual frame value a move can increase the value: with one frame whose
list `node nil nil` has value `1`, read at the frame value `0`, the exposed request
`req 0 nil nil` (value `ω^0 = 1`) moves to the material (value `ω^1 = ω`). -/
theorem offpoint_needed :
    let fs : List Cap := [⟨none,.node .nil .nil⟩]
    Term.Move fs none (.req 0 (.nil : Items) .nil)
        (Term.X none (.nil : Items) ((Term.node .nil .nil : Items).lift 0 1)) ∧
      (ev (.req 0 (.nil : Items) .nil) [0]).val 0 <
        (ev (Term.X none (.nil : Items) ((Term.node .nil .nil : Items).lift 0 1)) [0]).val 0 := by
  refine ⟨?_,?_⟩
  · exact Term.Move.reqLeaf (fs := [⟨none,.node .nil .nil⟩]) (c := 0) (i := .nil) (by simp)
  · change (0 : O) + ω^(look [0] 0) < 0 + ω^((0 : O) + ω^((0 : O)))
    simp [look]

/-! ### Consequence for point-functional copy-head chains -/

/-- Point-functional chains are monotone in the increment function from a threshold:
if `A' ≤ A` at every point `≥ σ`, the chain over `A'` stays below the chain over `A`
from `σ` on (every inner head is read at its own point `≥ σ`). -/
theorem pchain_le_of_le {A A' V : O → O} {S S' : Transformer} {σ : O} (hS : TGood S)
    (hr : Raises S) (hr' : Raises S') (hR : TRefl S) (le : TLe σ S S') (hA' : Monotone A')
    (hV : Monotone V) (hAA : ∀ x, σ ≤ x → A' x ≤ A x) :
    ∀ n, TLe σ (pchain A' S V n) (pchain A S' V n)
  | 0 => fun g h hg hh gh x hx => deepStem_le (hAA x hx) hS hr hr' le le_rfl g h hg hh gh x hx
  | n+1 => by
    rw [pchain_succ,pchain_succ]
    exact fun g h hg hh gh x hx => deepStem_le (hAA x hx) (pchain_regular hS hr hR hA' hV n).1
      (pchain_raises A' hr V n) (pchain_raises A hr' V n)
      (pchain_le_of_le hS hr hr' hR le hA' hV hAA n) le_rfl g h hg hh gh x hx

/-- **Moves of a copy head's list do not increase its point-functional chains** (the
values of the copy-leaf children, with every inner head read at its own point), from the
actual value `s₀` of the innermost frame upward. This is the move half of A-R1011's
point-functional stem: any stem built monotonically from the increments at points
`≥ s₀` inherits it. -/
theorem pchain_move_le {fs : List Cap} {k k' : Items}
    (h : Term.Move fs (some (fs.length - 1)) k k') {A : ℕ → Prop} (hk : k.Ok A fs.length)
    (hA : ∀ r, A r → r < fs.length) {ρ : List O} {s₀ : O} (hc : Cons fs (ρ ++ [s₀]))
    (b : Body) (n : ℕ) :
    TLe s₀ (pchain (incr k' ρ) (ev b ρ).stem (ev b ρ).val n)
      (pchain (incr k ρ) (ev b ρ).stem (ev b ρ).val n) :=
  pchain_le_of_le ((inv_body b).1 ρ).2.2.1 ((inv_body b).1 ρ).2.1 ((inv_body b).1 ρ).2.1
    ((inv_body b).refl ρ) ((inv_body b).refl ρ s₀) (incr_monotone k' ρ) ((inv_body b).1 ρ).1
    (fun _ hx => incr_move_le_above h hk hA hc hx) n

end LogicUnity.CrossRepo.Gain2Upper

#print axioms LogicUnity.CrossRepo.Gain2Upper.Move.ev_le
#print axioms LogicUnity.CrossRepo.Gain2Upper.incr_move_le
#print axioms LogicUnity.CrossRepo.Gain2Upper.incr_move_le_above
#print axioms LogicUnity.CrossRepo.Gain2Upper.offpoint_needed
#print axioms LogicUnity.CrossRepo.Gain2Upper.pchain_move_le
