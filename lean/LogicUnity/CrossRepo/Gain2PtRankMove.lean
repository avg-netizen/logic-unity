import LogicUnity.CrossRepo.Gain2PtRankValue

/-! **The move law of `evp`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTRANK-draft.md`).

The proof of A-R994's `Move.ev_agree` carries over: every move preserves `evp` at the
actual frame values (`Cons`, now read with `evp`). The only new ingredients are

* `Move.pfx_eq`: a move never changes the prefix of an Items list (moves act under the
  prefix; `reqLeaf` and `unit0` keep it), so the extra per-point reading of a copy head is
  untouched by moves in its list;
* `pre_zero_le`: the pairs `om`, `kf` create copy heads with the empty prefix, whose
  per-point reading `ptStem 0 = deepStem 1` is absorbed by the head's own reading
  `deepStem (ω^s)`.

`evp_move_root`: at the roots a move preserves `(evp t []).val 0` exactly. -/
namespace LogicUnity.CrossRepo.Gain2PtRankValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act Val.act_zero look pStem pchain
  pchain_const)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.CrossRepo.DeepRequestsBound (FRel fbase FormLt look_left look_right look_take
  look_snoc look_beyond fbase_take fbase_snoc)
open LogicUnity.CrossRepo.Gain2HeadCountOmega (ptStem)

private abbrev O := Ordinal.{0}

/-! ### Frame stacks carrying the actual `evp` frame values -/

structure Cons (fs : List Cap) (ρ : List O) : Prop where
  len : ρ.length = fs.length
  val : ∀ r (h : r < fs.length),
    look ρ r = (evp (fs[r]).list (ρ.take r)).val (fbase (fs[r]).form (ρ.take r))
  form : ∀ r (h : r < fs.length), FormLt (fs[r]).form r

theorem mat_val {fs : List Cap} {ρ : List O} (hc : Cons fs ρ) {c : ℕ} (h : c < fs.length) :
    (evp ((fs[c]).list.lift c (fs.length - c)) ρ).val (fbase (fs[c]).form ρ) = look ρ c := by
  have hl : c ≤ ρ.length := by rw [hc.len]; omega
  have fr : FRel c (fs.length - c) (ρ.take c) ρ := by rw [← hc.len]; exact FRel.take hl
  rw [evp_lift _ fr,← fbase_take (hc.form c h) ρ,← hc.val c h]

theorem mat_val_snoc {gs : List Cap} {F : Cap} {ρ : List O} (hc : Cons (gs ++ [F]) ρ) :
    (evp (F.list.lift gs.length 1) ρ).val (fbase F.form ρ) = look ρ gs.length := by
  have h := mat_val hc (c := gs.length) (by simp)
  simpa using h

theorem Cons.push {fs : List Cap} {ρ : List O} (hc : Cons fs ρ) {own : Form}
    (ho : FormLt own fs.length) (i : Items) :
    Cons (fs ++ [⟨own,i⟩]) (ρ ++ [(evp i ρ).val (fbase own ρ)]) where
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

theorem Cons.snoc_len {fs : List Cap} {ρ : List O} {s : O} (hc : Cons fs (ρ ++ [s])) :
    fs.length = ρ.length + 1 := by have := hc.len; simp at this; omega

/-! ### Prefixes under moves -/

theorem pfx_X (f : Form) (i L : Items) : pfx (Term.X f i L) = some i := by
  cases f <;> rfl

theorem X_forest_ne (f : Form) (i : Forest) (L : Items) : (Term.X f i L : Forest) ≠ .nil := by
  cases f <;> simp [Term.X]

theorem forest_move_ne {fs : List Cap} {own : Form} {l l' : Forest}
    (h : Term.Move fs own l l') : l' ≠ .nil := by
  cases h with
  | node _ => simp
  | req _ => simp
  | mark _ => simp
  | mark0 => exact X_forest_ne _ _ _
  | reqLeaf _ => exact X_forest_ne _ _ _
  | kf => simp

theorem pfx_unit_ne (i : Items) {l : Forest} (h : l ≠ .nil) : pfx (.unit i l) = none := by
  cases l with
  | nil => exact absurd rfl h
  | _ => rfl

/-- **A move never changes the prefix of a list.** -/
theorem Move.pfx_eq {fs : List Cap} {own : Form} {k k' : Items} (h : Term.Move fs own k k') :
    pfx k = pfx k' := by
  cases h with
  | node _ => rfl
  | req _ => rfl
  | unit h' => rw [pfx_unit_ne _ h'.nonempty, pfx_unit_ne _ (forest_move_ne h')]
  | unit0 => exact (pfx_X _ _ _).symm
  | reqLeaf _ => exact (pfx_X _ _ _).symm
  | om => rfl

theorem incrp_nil (ρ : List O) : incrp .nil ρ = fun _ => 0 :=
  funext fun x => Ordinal.sub_self x

theorem preA_X_nil (f : Form) (L : Items) (ρ : List O) :
    preA (Term.X f .nil L) ρ = some (fun _ => 0) := by
  rw [preA, pfx_X, Option.map_some, incrp_nil]

/-- The per-point reading of a head with the empty prefix over `Delta` is `deepStem 1`. -/
theorem pre_zero_le {g : Op} (hg : Exp g) {a : O} (ha : 1 ≤ a) (s : O) :
    preStem (some (fun _ => 0)) Delta (fun _ => 0) g s ≤ deepStem a Delta 0 g s := by
  change (⨆ n : ℕ, pchain (fun _ => 0) Delta (fun _ => 0) n g s) ≤ _
  simp only [pchain_const]
  rw [← deepStem_succ 0 Delta 0 g s, zero_add]
  exact stem_mono (raises_B 0) 0 hg s a ha

/-! ### The move law -/

def MAgree (fs : List Cap) (own : Form) : {z : Zone} → Term z → Term z → Prop
  | .roots, t, u => ∀ ρ, Cons fs ρ → (evp t ρ).val (fbase own ρ) = (evp u ρ).val (fbase own ρ)
  | .kids, t, u => ∀ ρ, Cons fs ρ → (evp t ρ).val (fbase own ρ) = (evp u ρ).val (fbase own ρ)
  | .items, t, u => ∀ ρ, Cons fs ρ → (evp t ρ).val (fbase own ρ) = (evp u ρ).val (fbase own ρ)
  | .forest, t, u => ∀ ρ s, Cons fs (ρ ++ [s]) → (evp t ρ).op s = (evp u ρ).op s
  | .body, t, u => ∀ ρ s, Cons fs (ρ ++ [s]) → ∀ g, (evp t ρ).act g s = (evp u ρ).act g s

/-- **The move law of `evp`, at actual frame values.** -/
theorem Move.evp_agree {fs : List Cap} {own : Form} {t u : Term z} (h : Term.Move fs own t u)
    {A : ℕ → Prop} (ht : t.Ok A fs.length) (hA : ∀ r, A r → r < fs.length)
    (ho : FormLt own fs.length) (hz : z = .roots ∨ z = .kids → fs = []) :
    MAgree fs own t u := by
  induction h generalizing A with
  | @node z fs own i k k' h ih =>
    have hk := ih ht.2 hA (fun _ h => by cases h)
      (fun h' => hz (by cases z <;> simp_all [Zone.under]))
    cases z with
    | roots =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [evp]
      exact congrArg (fun y => (evp i ρ).val (fbase own ρ) + ω^y) e
    | kids =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [evp]
      exact congrArg (fun y => (evp i ρ).val (fbase own ρ) + ω^y) e
    | items =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [evp]
      exact congrArg (fun y => (evp i ρ).val (fbase own ρ) + ω^y) e
    | forest =>
      intro ρ s hc; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e; simp only [evp]
      exact congrArg (fun y => Hier (evp i ρ).op (ω^y) s) e
    | body =>
      intro ρ s hc g; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e
      simp only [Val.act,evp]
      exact congrArg (fun y => it (evp i ρ).stem (ω^((evp i ρ).val s + ω^y)) g s) e
  | @req z fs own c i k k' h ih =>
    have hk := ih ht.2.2 hA (fun _ h => by cases h; exact hA _ ht.1) (fun h' => by cases h' <;> simp_all)
    cases z with
    | roots =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [evp]
      exact congrArg (fun y => (evp i ρ).val (fbase own ρ) + ω^y) e
    | kids =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [evp]
      exact congrArg (fun y => (evp i ρ).val (fbase own ρ) + ω^y) e
    | items =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [evp]
      exact congrArg (fun y => (evp i ρ).val (fbase own ρ) + ω^y) e
    | forest =>
      intro ρ s hc; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e; simp only [evp]
      exact congrArg (fun y => Hier (evp i ρ).op (ω^y) s) e
    | body =>
      intro ρ s hc g; have e := hk (ρ ++ [s]) hc; simp only [fbase] at e
      simp only [Val.act,evp]
      exact congrArg (fun y => it (evp i ρ).stem (ω^((evp i ρ).val s + ω^y)) g s) e
  | @unit fs own i l l' h ih =>
    have hl := ih (A := A) (by simpa using ht.2) (fun r hr => by have := hA r hr; simp; omega)
      (fun c hc => by have := ho c hc; simp; omega) (by simp)
    intro ρ hc
    have e := hl ρ _ (hc.push ho i)
    simp only [evp,e]
  | @mark fs own l b b' h ih =>
    have hb := ih (A := fun r => A r ∨ r+1 = fs.length) ht.2
      (fun r hr => by rcases hr with hr | hr; exact hA r hr; omega) ho (by simp)
    intro ρ s hc
    simp only [evp,hb ρ s hc]
  | @deep fs own b k k' h ih =>
    intro ρ s hc g
    have hlen := hc.snoc_len
    have hk := ih ht.2 hA (fun c hc' => by cases hc'; omega) (by simp)
    have e := hk (ρ ++ [s]) hc
    have hs : look (ρ ++ [s]) (fs.length - 1) = s := by
      rw [show fs.length - 1 = ρ.length by omega]; exact look_snoc ρ s
    simp only [fbase,hs] at e
    rw [copy_act, copy_act, preA, preA, Move.pfx_eq h]
    change max (deepStem ((evp k (ρ++[s])).val s - s) _ _ g s) _ =
      max (deepStem ((evp k' (ρ++[s])).val s - s) _ _ g s) _
    rw [e]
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
    change (evp (Term.nil : Body) ρ).act (evp l ρ).op s = _
    rw [Val.act_zero _ rfl]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change Delta (evp l ρ).op s = Hier (evp l ρ).op (ω^((evp (L.lift gs.length 1) (ρ ++ [s])).val 0)) s
      exact (congrArg (fun y => Hier (evp l ρ).op (ω^y) s) hm).symm
    · simp only [fbase] at hm
      change Delta (evp l ρ).op s = Hier (evp l ρ).op
        (ω^((evp (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c))) s
      exact (congrArg (fun y => Hier (evp l ρ).op (ω^y) s) hm).symm
  | @copy gs F own b =>
    intro ρ s hc g
    have hm := mat_val_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    rw [copy_act_none b ρ rfl]
    change deepStem (s - s) (evp b ρ).stem ((evp b ρ).val s) g s = _
    rw [Ordinal.sub_self,deepStem_zero]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change it (evp b ρ).stem (ω^((evp b ρ).val s + ω^s)) g s = it (evp b ρ).stem
        (ω^((evp b ρ).val s + ω^((evp (L.lift gs.length 1) (ρ ++ [s])).val 0))) g s
      exact (congrArg (fun y => it (evp b ρ).stem (ω^((evp b ρ).val s + ω^y)) g s) hm).symm
    · simp only [fbase] at hm
      change it (evp b ρ).stem (ω^((evp b ρ).val s + ω^s)) g s = it (evp b ρ).stem
        (ω^((evp b ρ).val s + ω^((evp (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c)))) g s
      exact (congrArg (fun y => it (evp b ρ).stem (ω^((evp b ρ).val s + ω^y)) g s) hm).symm
  | @reqLeaf z fs own c i hc' =>
    cases z with
    | roots => exact absurd hc' (by rw [hz (.inl rfl)]; simp)
    | kids => exact absurd hc' (by rw [hz (.inr rfl)]; simp)
    | items =>
      intro ρ hcs
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change (evp i ρ).val (fbase own ρ) + ω^(look ρ c) =
          (evp i ρ).val (fbase own ρ) +
          ω^((evp ((fs[c]'hc').list.lift c (fs.length - c)) ρ).val 0)
        exact (congrArg (fun y => (evp i ρ).val (fbase own ρ) + ω^y) hm).symm
      · rw [hF] at hm; simp only [fbase] at hm
        change (evp i ρ).val (fbase own ρ) + ω^(look ρ c) =
          (evp i ρ).val (fbase own ρ) +
          ω^((evp ((fs[c]'hc').list.lift c (fs.length - c)) ρ).val (look ρ c'))
        exact (congrArg (fun y => (evp i ρ).val (fbase own ρ) + ω^y) hm).symm
    | forest =>
      intro ρ s hcs
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change Hier (evp i ρ).op (ω^(look (ρ ++ [s]) c)) s =
          Hier (evp i ρ).op
          (ω^((evp ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val 0)) s
        exact (congrArg (fun y => Hier (evp i ρ).op (ω^y) s) hm).symm
      · rw [hF] at hm; simp only [fbase] at hm
        change Hier (evp i ρ).op (ω^(look (ρ ++ [s]) c)) s =
          Hier (evp i ρ).op
          (ω^((evp ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val (look (ρ ++ [s]) c'))) s
        exact (congrArg (fun y => Hier (evp i ρ).op (ω^y) s) hm).symm
    | body =>
      intro ρ s hcs g
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change it (evp i ρ).stem (ω^((evp i ρ).val s + ω^(look (ρ ++ [s]) c))) g s =
          it (evp i ρ).stem (ω^((evp i ρ).val s +
          ω^((evp ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val 0))) g s
        exact (congrArg (fun y => it (evp i ρ).stem (ω^((evp i ρ).val s + ω^y)) g s) hm).symm
      · rw [hF] at hm; simp only [fbase] at hm
        change it (evp i ρ).stem (ω^((evp i ρ).val s + ω^(look (ρ ++ [s]) c))) g s =
          it (evp i ρ).stem (ω^((evp i ρ).val s +
          ω^((evp ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val (look (ρ ++ [s]) c')))) g s
        exact (congrArg (fun y => it (evp i ρ).stem (ω^((evp i ρ).val s + ω^y)) g s) hm).symm
  | @om fs own i =>
    intro ρ hc
    have hc2 := hc.push ho i
    have hm := mat_val_snoc hc2
    have hs : look (ρ ++ [(evp i ρ).val (fbase own ρ)]) fs.length = (evp i ρ).val (fbase own ρ) :=
      hc.len ▸ look_snoc ρ _
    rw [hs] at hm
    cases own with
    | none =>
      simp only [fbase] at hm
      change deepStem (ω^((evp i ρ).val 0)) Delta 0 (action 0) ((evp i ρ).val 0) =
        (evp (Term.copy .nil (Term.X none .nil (i.lift fs.length 1))) ρ).act (action 0) ((evp i ρ).val 0)
      rw [copy_act, preA_X_nil]
      generalize (evp i ρ).val 0 = y at hm ⊢
      have hb := pre_zero_le (calibrates 0).expansive (Order.one_le_iff_pos.2 (opow_pos y omega0_pos)) y
      change _ = max (deepStem ((y + ω^((evp (i.lift fs.length 1) (ρ ++ [y])).val 0)) - y)
        Delta 0 (action 0) y) (preStem (some (fun _ => 0)) Delta (fun _ => 0) (action 0) y)
      have e2 : (y + ω^((evp (i.lift fs.length 1) (ρ ++ [y])).val 0)) - y = ω^y := by
        rw [hm]; exact Ordinal.add_sub_cancel _ _
      rw [e2, max_eq_left hb]
    | some c =>
      simp only [fbase] at hm
      have hcl : c < ρ.length := by rw [hc.len]; exact ho c rfl
      rw [look_left _ hcl] at hm
      change deepStem (ω^((evp i ρ).val (look ρ c))) Delta 0 (action 0) ((evp i ρ).val (look ρ c)) =
        (evp (Term.copy .nil (Term.X (some c) .nil (i.lift fs.length 1))) ρ).act (action 0)
          ((evp i ρ).val (look ρ c))
      rw [copy_act, preA_X_nil]
      change _ = max (deepStem (((evp i ρ).val (look ρ c) + ω^((evp (i.lift fs.length 1)
        (ρ ++ [(evp i ρ).val (look ρ c)])).val (look (ρ ++ [(evp i ρ).val (look ρ c)]) c))) -
          (evp i ρ).val (look ρ c)) Delta 0 (action 0) ((evp i ρ).val (look ρ c)))
        (preStem (some (fun _ => 0)) Delta (fun _ => 0) (action 0) ((evp i ρ).val (look ρ c)))
      rw [look_left _ hcl]
      generalize (evp i ρ).val (look ρ c) = y at hm ⊢
      have hb := pre_zero_le (calibrates 0).expansive (Order.one_le_iff_pos.2 (opow_pos y omega0_pos)) y
      have e2 : (y + ω^((evp (i.lift fs.length 1) (ρ ++ [y])).val (look ρ c))) - y = ω^y := by
        rw [hm]; exact Ordinal.add_sub_cancel _ _
      rw [e2, max_eq_left hb]
  | @kf gs F own =>
    intro ρ s hc
    have hm := mat_val_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    change deepStem (ω^s) Delta 0 (action 0) s =
      (evp (Term.copy .nil (Term.X F.form .nil (F.list.lift gs.length 1))) ρ).act (action 0) s
    rw [copy_act, preA_X_nil]
    have hb := pre_zero_le (calibrates 0).expansive (Order.one_le_iff_pos.2 (opow_pos s omega0_pos)) s
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change _ = max (deepStem ((s + ω^((evp (L.lift gs.length 1) (ρ ++ [s])).val 0)) - s)
        Delta 0 (action 0) s) (preStem (some (fun _ => 0)) Delta (fun _ => 0) (action 0) s)
      have e2 : (s + ω^((evp (L.lift gs.length 1) (ρ ++ [s])).val 0)) - s = ω^s := by
        rw [hm]; exact Ordinal.add_sub_cancel _ _
      rw [e2, max_eq_left hb]
    · simp only [fbase] at hm
      change _ = max (deepStem ((s + ω^((evp (L.lift gs.length 1) (ρ ++ [s])).val
        (look (ρ ++ [s]) c))) - s) Delta 0 (action 0) s)
        (preStem (some (fun _ => 0)) Delta (fun _ => 0) (action 0) s)
      have e2 : (s + ω^((evp (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c))) - s = ω^s := by
        rw [hm]; exact Ordinal.add_sub_cancel _ _
      rw [e2, max_eq_left hb]

/-- **The move law of `evp` at the roots (equality).** -/
theorem evp_move_root {t u : Roots} (h : Term.Move [] none t u)
    (ht : t.Ok LogicUnity.CrossRepo.DeepRequests.Top 0) :
    (evp t []).val 0 = (evp u []).val 0 :=
  Move.evp_agree h ht (fun _ h => h.elim) (fun _ h => by cases h) (fun _ => rfl) []
    ⟨rfl,fun r h => by simp at h,fun r h => by simp at h⟩

end LogicUnity.CrossRepo.Gain2PtRankValue

#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.evp_lift
#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.Move.pfx_eq
#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.Move.evp_agree
#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.evp_move_root
