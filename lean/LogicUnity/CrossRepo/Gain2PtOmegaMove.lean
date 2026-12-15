import LogicUnity.CrossRepo.Gain2PtOmegaInv

/-! **The move law of `evq`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTOMEGA-draft.md`).

Moves do not decrease `evq` at the actual frame values (`Cons`, read with `evq`). The law
is an inequality (`MvLe`), not an equality as for `ev`/`evp`: a move can create an extra
reading (`unit0` turns the unread list `unit i nil` into `node i i`; the pairs `om`, `kf`
create copy heads over a list `node nil L`). Sub-lawfulness only needs the inequality.

The extra reading of a list depends on its prefix `i` (inert: moves act under it) and on
the trailing count `ω^v`, `v` the value of the last children at the actual frames, which
moves do not decrease. So the Items part of the law also compares the extra readings
(`MvLe`, Items clause), and the copy clause uses it (`deep`). The invariant replacing
A-R1029's "the prefix is unchanged" is: **the prefix is unchanged and the trailing count
does not drop at actual frames.**

`evq_move_root`: at the roots a move does not decrease `(evq t []).val 0`. -/
namespace LogicUnity.CrossRepo.Gain2PtOmegaValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act Val.act_zero look pStem)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.CrossRepo.DeepRequestsBound (Good FRel fbase FormLt look_left look_right
  look_take look_snoc look_beyond fbase_take fbase_snoc)
open LogicUnity.CrossRepo.DeepRequestsLimit (hier_normal sub_mono)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep

private abbrev O := Ordinal.{0}

/-! ### Frame stacks carrying the actual `evq` frame values -/

structure Cons (fs : List Cap) (ρ : List O) : Prop where
  len : ρ.length = fs.length
  val : ∀ r (h : r < fs.length),
    look ρ r = (evq (fs[r]).list (ρ.take r)).val (fbase (fs[r]).form (ρ.take r))
  form : ∀ r (h : r < fs.length), FormLt (fs[r]).form r

theorem mat_val {fs : List Cap} {ρ : List O} (hc : Cons fs ρ) {c : ℕ} (h : c < fs.length) :
    (evq ((fs[c]).list.lift c (fs.length - c)) ρ).val (fbase (fs[c]).form ρ) = look ρ c := by
  have hl : c ≤ ρ.length := by rw [hc.len]; omega
  have fr : FRel c (fs.length - c) (ρ.take c) ρ := by
    rw [← hc.len]; exact LogicUnity.CrossRepo.DeepRequestsBound.FRel.take hl
  rw [evq_lift _ fr,← fbase_take (hc.form c h) ρ,← hc.val c h]

theorem mat_val_snoc {gs : List Cap} {F : Cap} {ρ : List O} (hc : Cons (gs ++ [F]) ρ) :
    (evq (F.list.lift gs.length 1) ρ).val (fbase F.form ρ) = look ρ gs.length := by
  have h := mat_val hc (c := gs.length) (by simp)
  simpa using h

theorem Cons.push {fs : List Cap} {ρ : List O} (hc : Cons fs ρ) {own : Form}
    (ho : FormLt own fs.length) (i : Items) :
    Cons (fs ++ [⟨own,i⟩]) (ρ ++ [(evq i ρ).val (fbase own ρ)]) where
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

/-! ### The move law -/

def MvLe (fs : List Cap) (own : Form) : {z : Zone} → Term z → Term z → Prop
  | .roots, t, u => ∀ ρ, Cons fs ρ → (evq t ρ).val (fbase own ρ) ≤ (evq u ρ).val (fbase own ρ)
  | .kids, t, u => ∀ ρ, Cons fs ρ → (evq t ρ).val (fbase own ρ) ≤ (evq u ρ).val (fbase own ρ)
  | .items, t, u => ∀ ρ, Cons fs ρ → (evq t ρ).val (fbase own ρ) ≤ (evq u ρ).val (fbase own ρ) ∧
      ∀ ρ0 s, ρ = ρ0 ++ [s] → ∀ Y V, RS Y → Monotone V → ∀ g, Good g →
        exq t ρ0 Y V g s ≤ exq u ρ0 Y V g s
  | .forest, t, u => ∀ ρ s, Cons fs (ρ ++ [s]) → (evq t ρ).op s ≤ (evq u ρ).op s
  | .body, t, u => ∀ ρ s, Cons fs (ρ ++ [s]) → ∀ g, Good g → (evq t ρ).act g s ≤ (evq u ρ).act g s

theorem body_mono (b : Body) (ρ : List O) {g : Op} (hg : Good g) (s : O) {y y' : O} (h : y ≤ y') :
    it (evq b ρ).stem (ω^((evq b ρ).val s + ω^y)) g s ≤
      it (evq b ρ).stem (ω^((evq b ρ).val s + ω^y')) g s :=
  (it_strict (exps b ρ) hg.1 s).monotone
    (opow_le_opow_right omega0_pos (add_le_add le_rfl (opow_le_opow_right omega0_pos h)))

theorem forest_mono (l : Forest) (ρ : List O) (s : O) {y y' : O} (h : y ≤ y') :
    Hier (evq l ρ).op (ω^y) s ≤ Hier (evq l ρ).op (ω^y') s :=
  (hier_normal (exps l ρ) s).monotone (opow_le_opow_right omega0_pos h)

theorem exq_trail (i : Items) (ρ0 : List O) {Y : Transformer} {V : O → O} (hY : RS Y)
    (hV : Monotone V) {g : Op} (hg : Good g) (s : O) {y y' : O} (h : y ≤ y') :
    pdeep (ω^y) (hq i ρ0) Y V g s ≤ pdeep (ω^y') (hq i ρ0) Y V g s :=
  pdeep_mono (hq_reg i ρ0) hY hV hg.1 s _ (opow_le_opow_right omega0_pos h)

/-- **The move law of `evq`, at actual frame values.** -/
theorem Move.evq_le {fs : List Cap} {own : Form} {t u : Term z} (h : Term.Move fs own t u)
    {A : ℕ → Prop} (ht : t.Ok A fs.length) (hA : ∀ r, A r → r < fs.length)
    (ho : FormLt own fs.length) (hz : z = .roots ∨ z = .kids → fs = []) :
    MvLe fs own t u := by
  induction h generalizing A with
  | @node z fs own i k k' h ih =>
    have hk := ih ht.2 hA (fun _ h => by cases h)
      (fun h' => hz (by cases z <;> simp_all [Zone.under]))
    cases z with
    | roots =>
      intro ρ hc; have e := hk ρ hc; simp only [fbase] at e; simp only [evq]
      exact add_le_add le_rfl (opow_le_opow_right omega0_pos e)
    | kids =>
      intro ρ hc; have e := (hk ρ hc).1; simp only [fbase] at e; simp only [evq]
      exact add_le_add le_rfl (opow_le_opow_right omega0_pos e)
    | items =>
      intro ρ hc; have e := (hk ρ hc).1; simp only [fbase] at e
      refine ⟨?_, fun ρ0 s hρ Y V hY hV g hg => ?_⟩
      · simp only [evq]; exact add_le_add le_rfl (opow_le_opow_right omega0_pos e)
      · subst hρ; exact exq_trail i ρ0 hY hV hg s e
    | forest =>
      intro ρ s hc; have e := (hk (ρ ++ [s]) hc).1; simp only [fbase] at e; simp only [evq]
      exact forest_mono i ρ s e
    | body =>
      intro ρ s hc g hg; have e := (hk (ρ ++ [s]) hc).1; simp only [fbase] at e
      simp only [Val.act,evq]
      exact body_mono i ρ hg s e
  | @req z fs own c i k k' h ih =>
    have hk := ih ht.2.2 hA (fun _ h => by cases h; exact hA _ ht.1) (fun h' => by cases h' <;> simp_all)
    cases z with
    | roots =>
      intro ρ hc; have e := (hk ρ hc).1; simp only [fbase] at e; simp only [evq]
      exact add_le_add le_rfl (opow_le_opow_right omega0_pos e)
    | kids =>
      intro ρ hc; have e := (hk ρ hc).1; simp only [fbase] at e; simp only [evq]
      exact add_le_add le_rfl (opow_le_opow_right omega0_pos e)
    | items =>
      intro ρ hc; have e := (hk ρ hc).1; simp only [fbase] at e
      refine ⟨?_, fun ρ0 s hρ Y V hY hV g hg => ?_⟩
      · simp only [evq]; exact add_le_add le_rfl (opow_le_opow_right omega0_pos e)
      · subst hρ; exact exq_trail i ρ0 hY hV hg s e
    | forest =>
      intro ρ s hc; have e := (hk (ρ ++ [s]) hc).1; simp only [fbase] at e; simp only [evq]
      exact forest_mono i ρ s e
    | body =>
      intro ρ s hc g hg; have e := (hk (ρ ++ [s]) hc).1; simp only [fbase] at e
      simp only [Val.act,evq]
      exact body_mono i ρ hg s e
  | @unit fs own i l l' h ih =>
    have hl := ih (A := A) (by simpa using ht.2) (fun r hr => by have := hA r hr; simp; omega)
      (fun c hc => by have := ho c hc; simp; omega) (by simp)
    intro ρ hc
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
    have e := hl ρ _ (hc.push ho i)
    simp only [evq]; exact e
  | @mark fs own l b b' h ih =>
    have hb := ih (A := fun r => A r ∨ r+1 = fs.length) ht.2
      (fun r hr => by rcases hr with hr | hr; exact hA r hr; omega) ho (by simp)
    intro ρ s hc
    simp only [evq]
    exact hb ρ s hc _ ((inv_forest l).1 ρ).1
  | @deep fs own b k k' h ih =>
    intro ρ s hc g hg
    have hlen := hc.snoc_len
    have hk := ih ht.2 hA (fun c hc' => by cases hc'; omega) (by simp)
    have e := hk (ρ ++ [s]) hc
    have hs : look (ρ ++ [s]) (fs.length - 1) = s := by
      rw [show fs.length - 1 = ρ.length by omega]; exact look_snoc ρ s
    simp only [fbase,hs] at e
    rw [copy_act, copy_act]
    exact max_le_max (stem_mono (exps b ρ) _ hg.1 s _ (sub_mono e.1 s))
      (e.2 ρ s rfl _ _ (rs_stem b ρ) ((inv_body b).1 ρ).1 g hg)
  | @unit0 fs own i =>
    intro ρ hc
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ => zero_le⟩
    cases own with
    | none => exact le_rfl
    | some c => exact le_rfl
  | @mark0 gs F own l =>
    intro ρ s hc
    apply le_of_eq
    have hm := mat_val_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    change (evq (Term.nil : Body) ρ).act (evq l ρ).op s = _
    rw [Val.act_zero _ rfl]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change Delta (evq l ρ).op s = Hier (evq l ρ).op (ω^((evq (L.lift gs.length 1) (ρ ++ [s])).val 0)) s
      exact (congrArg (fun y => Hier (evq l ρ).op (ω^y) s) hm).symm
    · simp only [fbase] at hm
      change Delta (evq l ρ).op s = Hier (evq l ρ).op
        (ω^((evq (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c))) s
      exact (congrArg (fun y => Hier (evq l ρ).op (ω^y) s) hm).symm
  | @copy gs F own b =>
    intro ρ s hc g _
    apply le_of_eq
    have hm := mat_val_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    rw [copy_act]
    change max (deepStem (s - s) (evq b ρ).stem ((evq b ρ).val s) g s) 0 = _
    rw [max_eq_left zero_le, Ordinal.sub_self,deepStem_zero]
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change it (evq b ρ).stem (ω^((evq b ρ).val s + ω^s)) g s = it (evq b ρ).stem
        (ω^((evq b ρ).val s + ω^((evq (L.lift gs.length 1) (ρ ++ [s])).val 0))) g s
      exact (congrArg (fun y => it (evq b ρ).stem (ω^((evq b ρ).val s + ω^y)) g s) hm).symm
    · simp only [fbase] at hm
      change it (evq b ρ).stem (ω^((evq b ρ).val s + ω^s)) g s = it (evq b ρ).stem
        (ω^((evq b ρ).val s + ω^((evq (L.lift gs.length 1) (ρ ++ [s])).val (look (ρ ++ [s]) c)))) g s
      exact (congrArg (fun y => it (evq b ρ).stem (ω^((evq b ρ).val s + ω^y)) g s) hm).symm
  | @reqLeaf z fs own c i hc' =>
    cases z with
    | roots => exact absurd hc' (by rw [hz (.inl rfl)]; simp)
    | kids => exact absurd hc' (by rw [hz (.inr rfl)]; simp)
    | items =>
      intro ρ hcs
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        refine ⟨le_of_eq ?_, fun ρ0 s hρ Y V hY hV g hg => le_of_eq ?_⟩
        · change (evq i ρ).val (fbase own ρ) + ω^(look ρ c) =
            (evq i ρ).val (fbase own ρ) +
            ω^((evq ((fs[c]'hc').list.lift c (fs.length - c)) ρ).val 0)
          exact (congrArg (fun y => (evq i ρ).val (fbase own ρ) + ω^y) hm).symm
        · subst hρ
          change pdeep (ω^(look (ρ0 ++ [s]) c)) (hq i ρ0) Y V g s =
            pdeep (ω^((evq ((fs[c]'hc').list.lift c (fs.length - c)) (ρ0 ++ [s])).val 0))
              (hq i ρ0) Y V g s
          rw [hm]
      · rw [hF] at hm; simp only [fbase] at hm
        refine ⟨le_of_eq ?_, fun ρ0 s hρ Y V hY hV g hg => le_of_eq ?_⟩
        · change (evq i ρ).val (fbase own ρ) + ω^(look ρ c) =
            (evq i ρ).val (fbase own ρ) +
            ω^((evq ((fs[c]'hc').list.lift c (fs.length - c)) ρ).val (look ρ c'))
          exact (congrArg (fun y => (evq i ρ).val (fbase own ρ) + ω^y) hm).symm
        · subst hρ
          change pdeep (ω^(look (ρ0 ++ [s]) c)) (hq i ρ0) Y V g s =
            pdeep (ω^((evq ((fs[c]'hc').list.lift c (fs.length - c)) (ρ0 ++ [s])).val
              (look (ρ0 ++ [s]) c'))) (hq i ρ0) Y V g s
          rw [hm]
    | forest =>
      intro ρ s hcs
      apply le_of_eq
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change Hier (evq i ρ).op (ω^(look (ρ ++ [s]) c)) s =
          Hier (evq i ρ).op
          (ω^((evq ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val 0)) s
        exact (congrArg (fun y => Hier (evq i ρ).op (ω^y) s) hm).symm
      · rw [hF] at hm; simp only [fbase] at hm
        change Hier (evq i ρ).op (ω^(look (ρ ++ [s]) c)) s =
          Hier (evq i ρ).op
          (ω^((evq ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val (look (ρ ++ [s]) c'))) s
        exact (congrArg (fun y => Hier (evq i ρ).op (ω^y) s) hm).symm
    | body =>
      intro ρ s hcs g _
      apply le_of_eq
      have hm := mat_val hcs hc'
      rcases hF : (fs[c]'hc').form with _ | c'
      · rw [hF] at hm; simp only [fbase] at hm
        change it (evq i ρ).stem (ω^((evq i ρ).val s + ω^(look (ρ ++ [s]) c))) g s =
          it (evq i ρ).stem (ω^((evq i ρ).val s +
          ω^((evq ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val 0))) g s
        exact (congrArg (fun y => it (evq i ρ).stem (ω^((evq i ρ).val s + ω^y)) g s) hm).symm
      · rw [hF] at hm; simp only [fbase] at hm
        change it (evq i ρ).stem (ω^((evq i ρ).val s + ω^(look (ρ ++ [s]) c))) g s =
          it (evq i ρ).stem (ω^((evq i ρ).val s +
          ω^((evq ((fs[c]'hc').list.lift c (fs.length - c)) (ρ ++ [s])).val (look (ρ ++ [s]) c')))) g s
        exact (congrArg (fun y => it (evq i ρ).stem (ω^((evq i ρ).val s + ω^y)) g s) hm).symm
  | @om fs own i =>
    intro ρ hc
    refine ⟨?_, fun _ _ _ _ _ _ _ _ _ => zero_le⟩
    have hc2 := hc.push ho i
    have hm := mat_val_snoc hc2
    have hs : look (ρ ++ [(evq i ρ).val (fbase own ρ)]) fs.length = (evq i ρ).val (fbase own ρ) :=
      hc.len ▸ look_snoc ρ _
    rw [hs] at hm
    cases own with
    | none =>
      simp only [fbase] at hm
      change deepStem (ω^((evq i ρ).val 0)) Delta 0 (action 0) ((evq i ρ).val 0) ≤
        (evq (Term.copy .nil (Term.X none .nil (i.lift fs.length 1))) ρ).act (action 0) ((evq i ρ).val 0)
      rw [copy_act]
      generalize (evq i ρ).val 0 = y at hm ⊢
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      change _ = deepStem ((y + ω^((evq (i.lift fs.length 1) (ρ ++ [y])).val 0)) - y) Delta 0 (action 0) y
      rw [hm, Ordinal.add_sub_cancel]
    | some c =>
      simp only [fbase] at hm
      have hcl : c < ρ.length := by rw [hc.len]; exact ho c rfl
      rw [look_left _ hcl] at hm
      change deepStem (ω^((evq i ρ).val (look ρ c))) Delta 0 (action 0) ((evq i ρ).val (look ρ c)) ≤
        (evq (Term.copy .nil (Term.X (some c) .nil (i.lift fs.length 1))) ρ).act (action 0)
          ((evq i ρ).val (look ρ c))
      rw [copy_act]
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      change _ = deepStem (((evq i ρ).val (look ρ c) + ω^((evq (i.lift fs.length 1)
        (ρ ++ [(evq i ρ).val (look ρ c)])).val (look (ρ ++ [(evq i ρ).val (look ρ c)]) c))) -
          (evq i ρ).val (look ρ c)) Delta 0 (action 0) ((evq i ρ).val (look ρ c))
      rw [look_left _ hcl]
      generalize (evq i ρ).val (look ρ c) = y at hm ⊢
      rw [hm, Ordinal.add_sub_cancel]
  | @kf gs F own =>
    intro ρ s hc
    have hm := mat_val_snoc hc
    have hl : ρ.length = gs.length := by have := hc.snoc_len; simp at this; omega
    have hs : look (ρ ++ [s]) gs.length = s := hl ▸ look_snoc ρ s
    rw [hs] at hm
    change deepStem (ω^s) Delta 0 (action 0) s ≤
      (evq (Term.copy .nil (Term.X F.form .nil (F.list.lift gs.length 1))) ρ).act (action 0) s
    rw [copy_act]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rcases F with ⟨_ | c,L⟩
    · simp only [fbase] at hm
      change _ = deepStem ((s + ω^((evq (L.lift gs.length 1) (ρ ++ [s])).val 0)) - s) Delta 0 (action 0) s
      rw [hm, Ordinal.add_sub_cancel]
    · simp only [fbase] at hm
      change _ = deepStem ((s + ω^((evq (L.lift gs.length 1) (ρ ++ [s])).val
        (look (ρ ++ [s]) c))) - s) Delta 0 (action 0) s
      rw [hm, Ordinal.add_sub_cancel]

/-- **The move law of `evq` at the roots.** -/
theorem evq_move_root {t u : Roots} (h : Term.Move [] none t u)
    (ht : t.Ok LogicUnity.CrossRepo.DeepRequests.Top 0) :
    (evq t []).val 0 ≤ (evq u []).val 0 :=
  Move.evq_le h ht (fun _ h => h.elim) (fun _ h => by cases h) (fun _ => rfl) []
    ⟨rfl,fun r h => by simp at h,fun r h => by simp at h⟩

end LogicUnity.CrossRepo.Gain2PtOmegaValue

#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.Move.evq_le
#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.evq_move_root
