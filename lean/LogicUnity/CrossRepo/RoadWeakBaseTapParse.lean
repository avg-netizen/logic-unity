import LogicUnity.CrossRepo.RoadWeakBaseTapRow

/-!
# WEAK BASE, finite objects: the parser, in every model of RCA₀ (section 2 "Parser", section 3, items 5 and 9 of the paper proof)

A partial function has the value 0 for "undefined" and x + 1 for "the value x".
* `fir B g`: the first value ≠ 0 among g 0, …, g (B-1); this is the order of the choices. It is a function of the model for every bound B, standard or not (`Fn.fir`).
* `St t L o xs V`: the stream, where t is the finite table of the values of the parser on codes. Its choices are numbered: first the links 0, …, |xs|-1, then the kids by the length of the piece. `St_def` is its clause;
  it has no fuel: each event uses at least one row.
* `Mv t k P`: a move, by the number of rows of P₁, then the length of the second piece. `DD m k P`: D(m,k,P), with its clause `DD_def`. **`prs U`**: the parser. `fn_prs`: it is a function of the model.
No induction beyond Σ⁰₁ occurs. All pieces that are given to the parser have codes ≤ P (`tak_le`, `drp_le`, `tunr_le`, `tdn_le`), so a table on the codes ≤ P is enough.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The first success -/

/-- y is the first value ≠ 0 of g below B, or 0 if there is none. -/
def IsFir (B : 𝔐.N) (g : 𝔐.N → 𝔐.N) (y : 𝔐.N) : Prop := (∃ i, i < B ∧ (g i = y ∧ y ≠ 0 ∧ ∀ j, j < i → g j = 0)) ∨ (y = 0 ∧ ∀ i, i < B → g i = 0)
noncomputable def fir (B : 𝔐.N) (g : 𝔐.N → 𝔐.N) : 𝔐.N := theOne (IsFir B g)

theorem IsFir.uniq {B : 𝔐.N} {g : 𝔐.N → 𝔐.N} {y z : 𝔐.N} (h : IsFir B g y) (k : IsFir B g z) : y = z := by
  rcases h with ⟨i, hi, e, ne, l⟩ | ⟨e, l⟩ <;> rcases k with ⟨j, hj, e', ne', l'⟩ | ⟨e', l'⟩
  · rcases lt_trichotomy i j with q | rfl | q
    · exact absurd (e.symm.trans (l' i q)) ne
    · exact e.symm.trans e'
    · exact absurd (e'.symm.trans (l j q)) ne'
  · exact absurd (e.symm.trans (l' i hi)) ne
  · exact absurd (e'.symm.trans (l j hj)) ne'
  · exact e.trans e'.symm
theorem fir_spec {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) (B : 𝔐.N) : IsFir B g (fir B g) := by
  have ex : ∃ y, IsFir B g y := by
    by_cases h : ∃ i, i < B ∧ g i ≠ 0
    · by_contra no
      obtain ⟨i, hi, ne⟩ := h
      have key : ∀ i, i < B → g i = 0 := by
        refine strong1 (R := fun i => i < B → g i = 0) (by rdd [hg.app1]) fun i ih hi => ?_
        by_contra ne
        exact no ⟨g i, .inl ⟨i, hi, rfl, ne, fun j hj => ih j hj (hj.trans hi)⟩⟩
      exact ne (key i hi)
    · push Not at h
      exact ⟨0, .inr ⟨rfl, h⟩⟩
  rw [fir, theOne, dif_pos ex]; exact ex.choose_spec
theorem fir_iff {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) {B y : 𝔐.N} : y = fir B g ↔ IsFir B g y := ⟨fun h => h ▸ fir_spec hg B, fun h => h.uniq (fir_spec hg B)⟩
theorem fir_congr {B : 𝔐.N} {g g' : 𝔐.N → 𝔐.N} (h : ∀ i, i < B → g i = g' i) : fir B g = fir B g' := by
  have : IsFir B g = IsFir B g' := by
    funext y
    refine propext (or_congr (exists_congr fun i => and_congr_right fun hi => ?_) (and_congr_right fun _ => forall₂_congr fun i hi => by rw [h i hi]))
    rw [h i hi]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j hj => by rw [h j (hj.trans hi)]
  rw [fir, this]; rfl
/-- A value of `fir` that is not 0 is one of the values. -/
theorem fir_mem {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) {B : 𝔐.N} (h : fir B g ≠ 0) : ∃ i, i < B ∧ g i = fir B g := by
  rcases fir_spec hg B with ⟨i, hi, e, -⟩ | ⟨e, -⟩
  · exact ⟨i, hi, e⟩
  · exact absurd e h
/-- **The first success is a function of the bound and the parameters.** -/
theorem Fn.fir {B : (Fin n → 𝔐.N) → 𝔐.N} (hB : Fn B) {g : (Fin n → 𝔐.N) → 𝔐.N → 𝔐.N} (hg : Fn fun w : Fin (n+1) → 𝔐.N => g (fun i => w i.succ) (w 0)) : Fn fun v => fir (B v) (g v) := by
  have one (v : Fin n → 𝔐.N) : Fn fun w : Fin 1 → 𝔐.N => g v (w 0) :=
    (hg.comp (σ := fun i (w : Fin 1 → 𝔐.N) => (Fin.cons (w 0) v : Fin (n+1) → 𝔐.N) i) fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, .const _])
  have h1 : Fn fun w : Fin (n+2) → 𝔐.N => g (fun i => w i.succ.succ) (w 0) :=
    (hg.comp (σ := fun i (w : Fin (n+2) → 𝔐.N) => (Fin.cons (w 0) (fun j => w j.succ.succ) : Fin (n+1) → 𝔐.N) i) fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, .var _])
  have h2 : Fn fun w : Fin (n+3) → 𝔐.N => g (fun i => w i.succ.succ.succ) (w 0) :=
    (hg.comp (σ := fun i (w : Fin (n+3) → 𝔐.N) => (Fin.cons (w 0) (fun j => w j.succ.succ.succ) : Fin (n+1) → 𝔐.N) i) fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, .var _])
  have a : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => ∃ i, i < B (fun i => w i.succ) ∧ (g (fun i => w i.succ) i = w 0 ∧ w 0 ≠ 0 ∧ ∀ j, j < i → g (fun i => w i.succ) j = 0) :=
    Fn.exF hB.up (R := fun w i => g (fun i => w i.succ) i = w 0 ∧ w 0 ≠ 0 ∧ ∀ j, j < i → g (fun i => w i.succ) j = 0)
      (.and (Fn.eqF h1 (.var 1)) (.and (Sig0.not (Fn.eqF (.var 1) (.const 0))) (Fn.allF (.var 0) (R := fun w j => g (fun i => w i.succ.succ) j = 0) (Fn.eqF h2 (.const 0)))))
  have b : Sig0 𝔐 fun w : Fin (n+1) → 𝔐.N => w 0 = 0 ∧ ∀ i, i < B (fun i => w i.succ) → g (fun i => w i.succ) i = 0 :=
    .and (Fn.eqF (.var 0) (.const 0)) (Fn.allF hB.up (R := fun w i => g (fun i => w i.succ) i = 0) (Fn.eqF h1 (.const 0)))
  exact ⟨(a.or b).of_iff fun w => fir_iff (one _)⟩

/-! ### Lengths -/

theorem leng_ne {l : 𝔐.N} (h : l ≠ 0) : leng l = leng (tl l) + 1 := by rw [leng, leng_ex.choose_spec.2, if_neg h]; rfl
theorem leng_eq_zero {l : 𝔐.N} : leng l = 0 ↔ l = 0 := ⟨fun h => by by_contra k; rw [leng_ne k] at h; exact succ_ne_zero _ h, fun h => by rw [h, leng_nil]⟩
theorem tak_ne {l i : 𝔐.N} (h : l ≠ 0) : tak l (i + 1) = cons (hd l) (tak (tl l) i) := by rw [tak, tak_ex.choose_spec.2, if_neg (not_or.mpr ⟨h, succ_ne_zero _⟩), pd_succ]; rfl
theorem drp_ne {l i : 𝔐.N} (h : l ≠ 0) : drp l (i + 1) = drp (tl l) i := by rw [drp, drp_ex.choose_spec.2, if_neg (not_or.mpr ⟨h, succ_ne_zero _⟩), pd_succ]; rfl
theorem leng_tak (l i : 𝔐.N) : leng (tak l i) ≤ leng l ∧ leng (tak l i) ≤ i := by
  refine strong2 (R := fun l i => leng (tak l i) ≤ leng l ∧ leng (tak l i) ≤ i) (by rdd [fn_leng.app1, fn_tak.app2]) (fun l ih i => ?_) l i
  by_cases h : l = 0
  · subst h; rw [tak_nil, leng_nil]; exact ⟨le_rfl, _root_.zero_le⟩
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [tak_zero, leng_nil]; exact ⟨_root_.zero_le, le_rfl⟩
  · rw [tak_ne h, leng_cons, leng_ne h]
    have := ih _ (tl_lt h) i
    exact ⟨add_le_add_left this.1 1, add_le_add_left this.2 1⟩
theorem leng_drp (l i : 𝔐.N) : i ≤ leng l → leng (drp l i) + i = leng l := by
  refine strong2 (R := fun l i => i ≤ leng l → leng (drp l i) + i = leng l) (by rdd [fn_leng.app1, fn_drp.app2]) (fun l ih i hi => ?_) l i
  by_cases h : l = 0
  · subst h; rw [leng_nil] at hi ⊢; rw [le_antisymm hi _root_.zero_le, drp_zero, leng_nil, RCA0.add_zero]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [drp_zero, RCA0.add_zero]
  · rw [leng_ne h] at hi ⊢
    rw [drp_ne h, ← ih _ (tl_lt h) i (le_of_add_le_add_right hi)]; ring
theorem drp_lt {l i : 𝔐.N} (h : l ≠ 0) (k : i ≠ 0) : drp l i < l := by
  obtain ⟨i, rfl⟩ := (zero_or_succ i).resolve_left k
  rw [drp_ne h]; exact (drp_le _ _).trans_lt (tl_lt h)
theorem leng_act (p V : 𝔐.N) : leng (act p V) = leng V := by
  refine strong1 (R := fun V => leng (act p V) = leng V) (by rdd [fn_leng.app1, fn_act.app2]) (fun V ih => ?_) V
  by_cases h : V = 0
  · rw [h, act_nil]
  · rw [act_ne p h, leng_cons, ih _ (tl_lt h), leng_ne h]
theorem snc_mono (l : 𝔐.N) {a b : 𝔐.N} (h : a ≤ b) : snc l a ≤ snc l b := by
  refine strong1 (R := fun l => snc l a ≤ snc l b) (by rdd [fn_snc.app2]) (fun l ih => ?_) l
  by_cases k : l = 0
  · subst k; rw [snc, snc, app_nil, app_nil]; exact cons_mono h le_rfl
  · have e (a : 𝔐.N) : snc l a = cons (hd l) (snc (tl l) a) := by rw [snc, app, app_ex.choose_spec.2, if_neg k]; rfl
    rw [e, e]; exact cons_mono le_rfl (ih _ (tl_lt k))

/-! ### The stream -/

/-- The events: a link to the event number l, a kid p. -/
def elk (l : 𝔐.N) : 𝔐.N := cons 0 l
def ekd (p : 𝔐.N) : 𝔐.N := cons 1 p
/-- The data of a stream: the table t, the rows L = L(o), the place o. -/
def std (t L o : 𝔐.N) : 𝔐.N := pair t (pair L o)
theorem fn_std : Fn fun v : Fin 3 → 𝔐.N => std (v 0) (v 1) (v 2) := by unfold std; rdd
attribute [local irreducible] trel tunr tup tdn nod slo Bl dbl Lb snc frs std

section
variable (c xs V i : 𝔐.N)
/-- The fixed rows of a kid at the present place. -/
noncomputable def kfx : 𝔐.N := tup (snd (snd c)) (tot xs) (fst (snd c))
/-- The next i rows after them, and the same rows with the renamings undone. -/
noncomputable def kpc : 𝔐.N := tak (drp V (leng (kfx c xs))) i
noncomputable def kun : 𝔐.N := tunr (mns (snd (snd c)) (nu 4) + leng (fst (snd c))) (tdn (snd (snd c)) (tot xs) (kpc c xs V i))
open Classical in
/-- The event of the choice number i, plus 1; 0 if the choice is not possible. The first |xs| choices are the links. -/
noncomputable def evt : 𝔐.N :=
  if i < leng xs then (if tak V 1 = cons (nod (snd (snd c) + tot (tak xs i)) (snd (snd c) + tot xs)) 0 then elk i + 1 else 0)
  else if tak V (leng (kfx c xs)) = kfx c xs ∧
      tup (snd (snd c)) (tot xs) (trel (mns (snd (snd c)) (nu 3)) (mns (snd (snd c)) (nu 4) + leng (fst (snd c))) (kun c xs V (mns i (leng xs)))) = kpc c xs V (mns i (leng xs)) ∧
      ent (fst c) (kun c xs V (mns i (leng xs))) ≠ 0
    then ekd (pd (ent (fst c) (kun c xs V (mns i (leng xs))))) + 1 else 0
open Classical in
/-- The number of rows used by the choice number i. -/
noncomputable def wid : 𝔐.N := if i < leng xs then 1 else leng (kfx c xs) + mns i (leng xs)
/-- The number of choices. -/
noncomputable def nch : 𝔐.N := leng xs + leng (drp V (leng (kfx c xs))) + 1
end
theorem fn_kfx : Fn fun v : Fin 2 → 𝔐.N => kfx (v 0) (v 1) := by unfold kfx; rdd [fn_tup.app3, fn_tot.app1]
attribute [local irreducible] kfx
theorem fn_kpc : Fn fun v : Fin 4 → 𝔐.N => kpc (v 0) (v 1) (v 2) (v 3) := by unfold kpc; rdd [fn_tak.app2, fn_drp.app2, fn_leng.app1, fn_kfx.app2]
attribute [local irreducible] kpc
theorem fn_kun : Fn fun v : Fin 4 → 𝔐.N => kun (v 0) (v 1) (v 2) (v 3) := by unfold kun; rdd [fn_tunr.app2, fn_tdn.app3, fn_mns.app2, fn_leng.app1, fn_tot.app1, fn_kpc.app4]
attribute [local irreducible] kun
theorem fn_evt : Fn fun v : Fin 4 → 𝔐.N => evt (v 0) (v 1) (v 2) (v 3) := by
  unfold evt elk ekd; simp only [ne_eq]
  tdd [fn_leng.app1, fn_tak.app2, fn_nod.app2, fn_tot.app1, fn_kfx.app2, fn_tup.app3, fn_trel.app3, fn_mns.app2, fn_kun.app4, fn_kpc.app4]
attribute [local irreducible] evt
theorem fn_wid : Fn fun v : Fin 3 → 𝔐.N => wid (v 0) (v 1) (v 2) := by unfold wid; rdd [fn_leng.app1, fn_kfx.app2, fn_mns.app2]
theorem fn_nch : Fn fun v : Fin 3 → 𝔐.N => nch (v 0) (v 1) (v 2) := by unfold nch; rdd [fn_leng.app1, fn_drp.app2, fn_kfx.app2]
attribute [local irreducible] wid nch

/-- A possible choice uses at most the rows that are there. -/
theorem wid_le {c xs V i : 𝔐.N} (h0 : V ≠ 0) (hi : i < nch c xs V) (h : evt c xs V i ≠ 0) : wid c xs i ≤ leng V := by
  rw [wid]
  split_ifs with l
  · rw [leng_ne h0]; exact le_add_self
  · rw [evt, if_neg l] at h
    have k : tak V (leng (kfx c xs)) = kfx c xs := by by_contra k; exact h (if_neg fun q => k q.1)
    have a : leng (kfx c xs) ≤ leng V := by conv_lhs => rw [← k]
                                            exact (leng_tak _ _).1
    rw [← leng_drp _ _ a, add_comm]
    refine add_le_add_left ?_ _
    rw [nch, add_assoc, ← mns_add (not_lt.mp l)] at hi
    exact (lt_succ_le _ _).mp (lt_of_add_lt_add_left hi)

open Classical in
/-- The first event e, then the events of the rest y. -/
noncomputable def ecn (e y : 𝔐.N) : 𝔐.N := if e = 0 ∨ y = 0 then 0 else cons (pd e) (pd y) + 1
theorem fn_ecn : Fn fun v : Fin 2 → 𝔐.N => ecn (v 0) (v 1) := by unfold ecn; tdd
@[simp] theorem ecn_zero (y : 𝔐.N) : ecn 0 y = 0 := if_pos (.inl rfl)
attribute [local irreducible] ecn

open Classical in
theorem St_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧
    ∀ c xs V, F c xs V = if V = 0 then 1 else fir (nch c xs V) fun i => if wid c xs i = 0 then 0 else ecn (evt c xs V i) (F c (snc xs (wid c xs i)) (drp V (wid c xs i))) := by
  let b (x : 𝔐.N) : 𝔐.N := pair (fst x) (pair (snc (fst (snd x)) (leng (snd (snd x)))) (snd (snd x))) + 1
  let g (x s i : 𝔐.N) : 𝔐.N := if wid (fst x) (fst (snd x)) i = 0 then 0 else ecn (evt (fst x) (fst (snd x)) (snd (snd x)) i)
    (ent s (pair (fst x) (pair (snc (fst (snd x)) (wid (fst x) (fst (snd x)) i)) (drp (snd (snd x)) (wid (fst x) (fst (snd x)) i)))))
  have hg : Fn fun v : Fin 3 → 𝔐.N => g (v 1) (v 2) (v 0) := by simp only [g]; rdd [fn_wid.app3, fn_ecn.app2, fn_evt.app4, fn_snc.app2, fn_drp.app2]
  have hμ : Fn fun v : Fin 1 → 𝔐.N => snd (snd (v 0)) := by rdd
  obtain ⟨F, hF, e⟩ := rec_size (𝔐 := 𝔐) (μ := fun x => snd (snd x)) (b := b) (h := fun x s => if snd (snd x) = 0 then 1 else fir (nch (fst x) (fst (snd x)) (snd (snd x))) (g x s)) hμ
    (by simp only [b]; rdd [fn_snc.app2, fn_leng.app1]) (.ite (by rdd) (.const _) (Fn.fir (g := fun v i => g (v 0) (v 1) i) (by rdd [fn_nch.app3]) hg))
  refine ⟨fun c xs V => F (pair c (pair xs V)), by rdd [hF.app1], fun c xs V => ?_⟩
  beta_reduce
  conv_lhs => rw [e]
  simp only [fst_pair, snd_pair]
  split_ifs with h
  · rfl
  refine fir_congr fun i hi => ?_
  simp only [g, fst_pair, snd_pair]
  split_ifs with w
  · rfl
  by_cases ev : evt c xs V i = 0
  · rw [ev, ecn_zero, ecn_zero]
  · congr 1
    refine ent_low hμ hF ?_ ?_
    · simp only [b, fst_pair, snd_pair]
      exact (lt_succ_le _ _).mpr (pair_mono le_rfl (pair_mono (snc_mono _ (wid_le h hi ev)) (drp_le _ _)))
    · simp only [snd_pair]; exact drp_lt h w
/-- **The stream**: the list of the events, plus 1. -/
noncomputable def St (c xs V : 𝔐.N) : 𝔐.N := St_ex.choose c xs V
theorem fn_St : Fn fun v : Fin 3 → 𝔐.N => St (v 0) (v 1) (v 2) := St_ex.choose_spec.1
@[simp] theorem St_nil (c xs : 𝔐.N) : St c xs 0 = 1 := by rw [St, St_ex.choose_spec.2, if_pos rfl]
theorem wid_ne {c : 𝔐.N} (h : fst (snd c) ≠ 0) (xs i : 𝔐.N) : wid c xs i ≠ 0 := by
  rw [wid]; split_ifs
  · exact one_ne
  · rw [kfx, tup, leng_act]
    intro k
    have := (le_self_add (a := leng (fst (snd c))) (b := mns i (leng xs))).trans k.le
    exact h (leng_eq_zero.mp (le_antisymm this _root_.zero_le))
/-- **The clause of the stream, without fuel**, if L(o) has a row. -/
theorem St_def {c V : 𝔐.N} (hc : fst (snd c) ≠ 0) (xs : 𝔐.N) (h : V ≠ 0) :
    St c xs V = fir (nch c xs V) fun i => ecn (evt c xs V i) (St c (snc xs (wid c xs i)) (drp V (wid c xs i))) := by
  rw [St, St_ex.choose_spec.2, if_neg h]
  exact fir_congr fun i _ => if_neg (wid_ne hc xs i)

/-! ### From the events to a source -/

open Classical in
theorem pkK_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => A (v 0) (v 1)) ∧ (∀ p, A p 0 = 0) ∧ ∀ p w, w ≠ 0 → A p w = cons (if hd (hd w) = 0 then 0 else tl (hd w)) (A p (tl w)) :=
  mapx_ex (f := fun _ e => if hd e = 0 then 0 else tl e) (by tdd)
/-- The kids: the kid of each event, the seed for a link. -/
noncomputable def pkK (s : 𝔐.N) : 𝔐.N := pkK_ex.choose 0 s
theorem fn_pkK : Fn fun v : Fin 1 → 𝔐.N => pkK (v 0) := (pkK_ex (𝔐 := 𝔐)).choose_spec.1.app2 (.const 0) (.var 0)
@[simp] theorem pkK_nil : pkK (0 : 𝔐.N) = 0 := pkK_ex.choose_spec.2.1 _
open Classical in
@[simp] theorem pkK_cons (e s : 𝔐.N) : pkK (cons e s) = cons (if hd e = 0 then 0 else tl e) (pkK s) := by rw [pkK, pkK_ex.choose_spec.2.2 _ _ (cons_ne _ _), hd_cons, tl_cons]; rfl

open Classical in
theorem pkW_ex : ∃ A : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => A (v 0) (v 1) (v 2)) ∧ ∀ d i s, A d i s = if s = 0 then 0 else cons (if hd (hd s) = 0 then d + tl (hd s) else i) (A d (i + 1) (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_stage (𝔐 := 𝔐) (H := fun d i s t => if s = 0 then 0 else cons (if hd (hd s) = 0 then d + tl (hd s) else i) (ent t (pair d (pair (i + 1) (tl s))))) (by tdd)
  refine ⟨F, hF, fun d i s => ?_⟩
  obtain ⟨t, h, val⟩ := e d i s
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_le_add_right (one_le_of h) i) (tl_lt h)]
  · rw [val _ _ (add_le_add_right (one_le_of h) i) (tl_lt h)]
/-- The word: the letter i for a kid at the place i, d + l for a link l. -/
noncomputable def pkW (d i s : 𝔐.N) : 𝔐.N := pkW_ex.choose d i s
theorem fn_pkW : Fn fun v : Fin 3 → 𝔐.N => pkW (v 0) (v 1) (v 2) := pkW_ex.choose_spec.1
@[simp] theorem pkW_nil (d i : 𝔐.N) : pkW d i 0 = 0 := by rw [pkW, pkW_ex.choose_spec.2, if_pos rfl]
open Classical in
@[simp] theorem pkW_cons (d i e s : 𝔐.N) : pkW d i (cons e s) = cons (if hd e = 0 then d + tl e else i) (pkW d (i + 1) s) := by rw [pkW, pkW_ex.choose_spec.2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
/-- The move with the operands p, q and the events s. -/
noncomputable def pak (p q s : 𝔐.N) : 𝔐.N := mov p q (pkK s) (pkW (leng s) 0 s)
theorem fn_pak : Fn fun v : Fin 3 → 𝔐.N => pak (v 0) (v 1) (v 2) := by unfold pak mov; tdd [fn_pkK.app1, fn_pkW.app3, fn_leng.app1]
attribute [local irreducible] pak

/-! ### Moves -/

/-- The place after the base, for the first operand P. -/
noncomputable def plk (k P : 𝔐.N) : 𝔐.N := slo P + leng (Tb k (slo P))
/-- The fixed rows P ++ T_k(slot P) ++ Bl_P. -/
noncomputable def fxd (k P : 𝔐.N) : 𝔐.N := app P (app (Tb k (slo P)) (Bl P (slo P) (plk k P)))
/-- The number by which the second piece is renamed. -/
noncomputable def shf (k P : 𝔐.N) : 𝔐.N := mns (plk k P) (nu 4) + leng (Bl P (slo P) (plk k P))
theorem fn_plk : Fn fun v : Fin 2 → 𝔐.N => plk (v 0) (v 1) := by unfold plk; rdd [fn_slo.app1, fn_leng.app1, fn_Tb.app2]
attribute [local irreducible] plk
theorem fn_fxd : Fn fun v : Fin 2 → 𝔐.N => fxd (v 0) (v 1) := by unfold fxd; rdd [fn_app.app2, fn_Tb.app2, fn_slo.app1, fn_Bl.app3, fn_plk.app2]
theorem fn_shf : Fn fun v : Fin 2 → 𝔐.N => shf (v 0) (v 1) := by unfold shf; rdd [fn_mns.app2, fn_leng.app1, fn_Bl.app3, fn_slo.app1, fn_plk.app2]
attribute [local irreducible] fxd shf

/-- The value of a function that may be undefined, given to a function f: here for the stream. -/
noncomputable def mdt (t k p q : 𝔐.N) : 𝔐.N := std t (Lb k (RR k p) (RR k q) (slo (frs k (RR k p) (RR k q)))) (slo (frs k (RR k p) (RR k q)))
theorem fn_mdt : Fn fun v : Fin 4 → 𝔐.N => mdt (v 0) (v 1) (v 2) (v 3) := by unfold mdt; rdd [fn_std.app3, fn_Lb.app4, fn_RR.app2, fn_slo.app1, fn_frs.app3]
attribute [local irreducible] mdt
open Classical in
/-- The stream on the rows V after the operands p, q; the answer is a move. -/
noncomputable def fsh (t k p q V : 𝔐.N) : 𝔐.N := if St (mdt t k p q) 0 V = 0 then 0 else pak p q (pd (St (mdt t k p q) 0 V)) + 1
theorem fn_fsh : Fn fun v : Fin 5 → 𝔐.N => fsh (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold fsh; tdd [fn_St.app3, fn_mdt.app4, fn_pak.app3]
attribute [local irreducible] fsh
open Classical in
/-- The second piece is the first i rows of Z. -/
noncomputable def mvI (t k P Z i : 𝔐.N) : 𝔐.N :=
  if trel (mns (plk k P) (nu 3)) (shf k P) (tunr (shf k P) (tak Z i)) = tak Z i ∧ ent t (tunr (shf k P) (tak Z i)) ≠ 0
    then fsh t k (pd (ent t P)) (pd (ent t (tunr (shf k P) (tak Z i)))) (drp Z i) else 0
theorem fn_mvI : Fn fun v : Fin 5 → 𝔐.N => mvI (v 0) (v 1) (v 2) (v 3) (v 4) := by
  unfold mvI; simp only [ne_eq]; tdd [fn_trel.app3, fn_mns.app2, fn_plk.app2, fn_shf.app2, fn_tunr.app2, fn_tak.app2, fn_fsh.app5, fn_drp.app2]
attribute [local irreducible] mvI
open Classical in
/-- The first piece is P. -/
noncomputable def mvO (t k U P : 𝔐.N) : 𝔐.N :=
  if tak U (leng (fxd k P)) = fxd k P ∧ ent t P ≠ 0 then fir (leng (drp U (leng (fxd k P))) + 1) (mvI t k P (drp U (leng (fxd k P)))) else 0
theorem fn_mvO : Fn fun v : Fin 4 → 𝔐.N => mvO (v 0) (v 1) (v 2) (v 3) := by
  unfold mvO; simp only [ne_eq]
  refine .ite (by rdd [fn_tak.app2, fn_leng.app1, fn_fxd.app2]) (Fn.fir (g := fun v => mvI (v 0) (v 1) (v 3) (drp (v 2) (leng (fxd (v 1) (v 3))))) ?_ ?_) (.const _)
  · rdd [fn_leng.app1, fn_drp.app2, fn_fxd.app2]
  · exact fn_mvI.app5 (.var 1) (.var 2) (.var 4) (by rdd [fn_drp.app2, fn_leng.app1, fn_fxd.app2]) (.var 0)
attribute [local irreducible] mvO
/-- **A move**: the first piece has 0, 1, … rows. t is the table of the values of the parser. -/
noncomputable def Mv (t k U : 𝔐.N) : 𝔐.N := fir (leng U) fun i => mvO t k U (tak U i)
theorem fn_Mv : Fn fun v : Fin 3 → 𝔐.N => Mv (v 0) (v 1) (v 2) :=
  Fn.fir (g := fun v i => mvO (v 0) (v 1) (v 2) (tak (v 2) i)) (by rdd [fn_leng.app1]) (fn_mvO.app4 (.var 1) (.var 2) (.var 3) (by rdd [fn_tak.app2]))
attribute [local irreducible] Mv

/-! ### The parser -/

open Classical in
/-- One step: x is the answer as a move, y the answer with the next base. -/
noncomputable def dst (m k P x y : 𝔐.N) : 𝔐.N :=
  if P = fac then 1 else if m = 0 ∨ tak P (nu 5) ≠ fac ∨ leng P < leng (Tb k (nu 5)) + nu 19 then 0 else if x ≠ 0 then x else if y = 0 then 0 else rai (pd y) + 1
theorem fn_dst : Fn fun v : Fin 5 → 𝔐.N => dst (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold dst rai; simp only [ne_eq]; tdd [fn_tak.app2, fn_leng.app1, fn_Tb.app2]
theorem DD_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 3 → 𝔐.N => F (v 0) (v 1) (v 2)) ∧
    ∀ m k P, F m k P = dst m k P (Mv (mkS (P + 1) (F (pd m) k)) k P) (F (pd m) (k + 1) P) := by
  obtain ⟨F, hF, e⟩ := rec_fuel (𝔐 := 𝔐) (H := fun m k P s => dst m k P (Mv (mkS (P + 1) fun Q => ent s (pair (pd m) (pair k Q))) k P) (ent s (pair (pd m) (pair (k + 1) P))))
    (fn_dst.app5 (.var 0) (.var 1) (.var 2) (fn_Mv.app3 (Fn.mkS (g := fun v Q => ent (v 3) (pair (pd (v 0)) (pair (v 1) Q))) (by rdd) (by tdd)) (.var 1) (.var 2)) (by tdd))
  refine ⟨F, hF, fun m k P => ?_⟩
  obtain ⟨s, h, val⟩ := e m k P
  rw [h]
  by_cases m0 : m = 0
  · unfold dst; simp only [m0, true_or, if_true]
  · rw [val _ _ _ (pd_lt m0) le_rfl le_rfl, mkS_congr fun Q hQ => val _ _ Q (pd_lt m0) le_self_add ((lt_succ_le _ _).mp hQ)]
/-- **D(m,k,P)**, plus 1; 0 if it is undefined. -/
noncomputable def DD (m k P : 𝔐.N) : 𝔐.N := DD_ex.choose m k P
theorem fn_DD : Fn fun v : Fin 3 → 𝔐.N => DD (v 0) (v 1) (v 2) := DD_ex.choose_spec.1
/-- **The clause of the parser**: a move is tried before the next base; the table contains D(m-1,k,Q) for all Q ≤ P. -/
theorem DD_def (m k P : 𝔐.N) : DD m k P = dst m k P (Mv (mkS (P + 1) (DD (pd m) k)) k P) (DD (pd m) (k + 1) P) := DD_ex.choose_spec.2 m k P
open Classical in
/-- **The parser.** -/
noncomputable def prs (U : 𝔐.N) : 𝔐.N := if tak U (nu 3) = stm then DD (mns (leng (drp U (nu 3))) (nu 20)) 0 (drp U (nu 3)) else 0
/-- **The parser is a function of the model.** -/
theorem fn_prs : Fn fun v : Fin 1 → 𝔐.N => prs (v 0) := by unfold prs; rdd [fn_tak.app2, fn_DD.app3, fn_mns.app2, fn_leng.app1, fn_drp.app2]

end LogicUnity.CrossRepo.WeakBase
