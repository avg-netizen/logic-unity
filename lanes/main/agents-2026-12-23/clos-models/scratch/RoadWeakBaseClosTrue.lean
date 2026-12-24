import RoadWeakBaseClosStd

/-!
# WEAK BASE: in the model ℕ the coded level is the level of closed sets
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase
open LogicUnity.CrossRepo.MainMeasCalc (Nm Dec nf nf_iff norm norm_of_dec norm_dec)
open LogicUnity.CrossRepo.MainMeasSum (Tm Down nrm)
open LogicUnity.CrossRepo.MainMeasExp (mulN mj)
open LogicUnity.CrossRepo.MainMeasOt (Nor Norm nor_iff brk brk_inj nlt_brk nor_lt ltG_brk)
open LogicUnity.CrossRepo.MainMeasStr (nor nor_self fsN ClN)
open LogicUnity.CrossRepo.MainMeasStr.Nor (add mul qn)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The normal form as a cut -/

theorem norm_snoc : ∀ (l : List ℕ) (j : ℕ), Dec l → norm (l ++ [j]) = cutL l j ++ [j]
  | [], j, _ => norm_of_dec (List.pairwise_singleton _ _)
  | a :: l, j, d => by
    obtain ⟨d1, d2⟩ := List.pairwise_cons.mp d
    have ih := norm_snoc l j d2
    change MainMeasCalc.put a (norm (l ++ [j])) = _
    rw [ih]
    by_cases c : j ≤ a
    · have : cutL (a :: l) j = a :: cutL l j := by simp [cutL, c]
      rw [this]
      unfold MainMeasCalc.put
      rw [if_neg]; · rfl
      cases l with
      | nil => simpa [cutL] using c
      | cons b l =>
        by_cases q : j ≤ b
        · simpa [cutL, q] using d1 b List.mem_cons_self
        · simpa [cutL, q] using c
    · have e : cutL (a :: l) j = [] := by simp [cutL, c]
      have e' : cutL l j = [] := by
        cases l with
        | nil => rfl
        | cons b l => have := d1 b List.mem_cons_self; simp [cutL]; omega
      rw [e, e']; unfold MainMeasCalc.put; rw [if_pos (by simpa using c)]

section
variable {X : Type} [LinearOrder X]

theorem put_app : ∀ (L : Tm X) (b : Nm X) (M : Tm X), Norm (L) → Dec b.2 → (L.foldr (MainMeasSum.put MainMeasCalc.nlt) (b :: M)).map brk = addL (L.map brk) ((b :: M).map brk)
  | [], b, M, _, _ => by simp [addL, cutL]
  | a :: L, b, M, d, hb => by
    obtain ⟨d1, d2⟩ := d
    obtain ⟨d2, d3⟩ := List.pairwise_cons.mp d2
    have da := d1 a List.mem_cons_self
    have ih := put_app L b M ⟨fun t ht => d1 t (List.mem_cons_of_mem _ ht), d3⟩ hb
    have le {t t' : Nm X} (h : Dec t.2) (h' : Dec t'.2) : MainMeasCalc.nlt t t' = false ↔ brk t' ≤ brk t := by rw [← Bool.not_eq_true, nlt_brk h h', not_lt]
    change (MainMeasSum.put MainMeasCalc.nlt a (L.foldr (MainMeasSum.put MainMeasCalc.nlt) (b :: M))).map brk = cutL (brk a :: L.map brk) (brk b) ++ (b :: M).map brk
    change _ = cutL (L.map brk) (brk b) ++ (b :: M).map brk at ih
    by_cases c : brk b ≤ brk a
    · have e : cutL (brk a :: L.map brk) (brk b) = brk a :: cutL (L.map brk) (brk b) := by simp [cutL, c]
      rw [e]
      rcases r : L.foldr (MainMeasSum.put MainMeasCalc.nlt) (b :: M) with _ | ⟨x, r'⟩
      · rw [r] at ih; exact absurd (congrArg List.length ih) (by simp)
      · have hx : MainMeasCalc.nlt a x = false := by
          rw [r] at ih
          cases L with
          | nil =>
            have : x = b := by have := (List.cons.inj ih).1; exact brk_inj this
            rw [this]; exact (le da hb).mpr c
          | cons y L =>
            have dy := d1 y (List.mem_cons_of_mem _ List.mem_cons_self)
            by_cases q : brk b ≤ brk y
            · have : cutL ((y :: L).map brk) (brk b) = brk y :: cutL (L.map brk) (brk b) := by simp [cutL, q]
              rw [this] at ih
              rw [brk_inj (List.cons.inj ih).1]; exact d2 y List.mem_cons_self
            · have : cutL ((y :: L).map brk) (brk b) = [] := by simp [cutL, q]
              rw [this] at ih
              rw [brk_inj (List.cons.inj ih).1]; exact (le da hb).mpr c
        have : MainMeasSum.put MainMeasCalc.nlt a (x :: r') = a :: x :: r' := by change (if MainMeasCalc.nlt a x = true then _ else _) = _; rw [hx]; rfl
        rw [this, List.map_cons, ← r, ih]; rfl
    · have e : cutL (brk a :: L.map brk) (brk b) = [] := by simp [cutL, c]
      have e' : cutL (L.map brk) (brk b) = [] := by
        cases L with
        | nil => rfl
        | cons y L =>
          have := (le da (d1 y (List.mem_cons_of_mem _ List.mem_cons_self))).mp (d2 y List.mem_cons_self)
          have := lt_of_le_of_lt this (not_le.mp c)
          simp [cutL, not_le.mpr this]
      rw [e]; rw [e'] at ih
      have r : L.foldr (MainMeasSum.put MainMeasCalc.nlt) (b :: M) = b :: M := List.map_injective_iff.mpr brk_inj ih
      rw [r]
      have : MainMeasSum.put MainMeasCalc.nlt a (b :: M) = b :: M := by change (if MainMeasCalc.nlt a b = true then _ else _) = _; rw [(nlt_brk da hb).mpr (not_le.mp c)]; rfl
      rw [this]; rfl

theorem nf_map {L : Tm X} (h : ∀ t ∈ L, Dec t.2) : L.map nf = L := by
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun t ht => (nf_iff t).mpr (h t ht)

/-- The sum of names is the cut. -/
theorem add_list (L M : Nor X) : (MainMeasStr.Nor.add L M).1.map brk = addL (L.1.map brk) (M.1.map brk) := by
  change (((L.1 ++ M.1).map nf).foldr (MainMeasSum.put MainMeasCalc.nlt) []).map brk = _
  have hM : (M.1.map nf).foldr (MainMeasSum.put MainMeasCalc.nlt) [] = M.1 := nor_self M
  rw [List.map_append, List.foldr_append, hM, nf_map L.2.1]
  rcases e : M.1 with _ | ⟨b, m⟩
  · have := nor_self L
    unfold nrm at this; rw [nf_map L.2.1] at this
    rw [this]; rfl
  · exact put_app _ _ _ L.2 (M.2.1 b (by rw [e]; exact List.mem_cons_self))

theorem mul_nil (j : ℕ) {L : Nor X} (h : L.1 = []) : (MainMeasStr.Nor.mul j L).1 = [] := by
  change nrm (mulN j L.1) = []
  unfold mulN; rw [nor_self, h]; rfl
theorem mul_cons (j : ℕ) {L : Nor X} {t : Nm X} {M : Tm X} (h : L.1 = t :: M) : (MainMeasStr.Nor.mul j L).1 = [(t.1, cutL t.2 j ++ [j])] := by
  change nrm (mulN j L.1) = _
  have dt := L.2.1 t (by rw [h]; exact List.mem_cons_self)
  unfold mulN; rw [nor_self, h]
  change [nf (nf (t.1, t.2 ++ [j]))] = _
  rw [MainMeasCalc.nf_idem]
  change [((t.1, norm (t.2 ++ [j])) : Nm X)] = _
  rw [norm_snoc _ _ dt]

theorem qn_zero : (MainMeasStr.Nor.qn 0 : Nor X).1 = [(none, [])] := rfl
theorem qn_succ (j : ℕ) : (MainMeasStr.Nor.qn (j+1) : Nor X).1 = [(none, [j])] := by
  change [((none, norm [j]) : Nm X)] = _
  rw [norm_of_dec (List.pairwise_singleton _ _)]
end

/-! ### Codes of names -/

/-- X with its order, coded by the points D ⊆ ℕ and the graph L. -/
structure Cod (X : Type) [LinearOrder X] (c : X → ℕ) (D L : Set ℕ) : Prop where
  dom : ∀ n, n ∈ D ↔ ∃ x, c x = n
  lt : ∀ x y, Lt L (c x) (c y) ↔ x < y

theorem eq_fa : Fa (B := ℕ) (NLt standard) (· = ·) := by rintro x y a b rfl rfl; exact ⟨WeakBase.nlt (𝔐 := standard), Iff.rfl⟩

section
variable {X : Type} [LinearOrder X] {c : X → ℕ} {D L : Set ℕ} (C : Cod X c D L)

theorem Cod.lin (C : Cod X c D L) : Lin (𝔐 := standard) D L where
  dom := Set.mem_univ _
  graph := Set.mem_univ _
  irr n hn h := by obtain ⟨x, rfl⟩ := (C.dom n).mp hn; exact lt_irrefl x ((C.lt x x).mp h)
  tr a b d ha hb hd h k := by
    obtain ⟨x, rfl⟩ := (C.dom a).mp ha; obtain ⟨y, rfl⟩ := (C.dom b).mp hb; obtain ⟨z, rfl⟩ := (C.dom d).mp hd
    exact (C.lt x z).mpr (((C.lt x y).mp h).trans ((C.lt y z).mp k))
  tot a b ha hb := by
    obtain ⟨x, rfl⟩ := (C.dom a).mp ha; obtain ⟨y, rfl⟩ := (C.dom b).mp hb
    rcases lt_trichotomy x y with h | h | h
    exacts [.inl ((C.lt x y).mpr h), .inr (.inl (by rw [h])), .inr (.inr ((C.lt y x).mpr h))]

/-- t codes the term b. -/
def Tc (c : X → ℕ) (t : ℕ) (b : WithBot X ×ₗ List ℕ) : Prop := t = pr (f1 t) (f2 t) ∧ (((ofLex b).1 = ⊥ ∧ f1 t = 0) ∨ ∃ x : X, (ofLex b).1 = (x : WithBot X) ∧ f1 t = c x + 1) ∧ Dc (· = ·) (f2 t) (ofLex b).2

theorem Tc.none {t : ℕ} {b : WithBot X ×ₗ List ℕ} (h : Tc c t b) : f1 t = 0 ↔ (ofLex b).1 = ⊥ := by
  rcases h.2.1 with ⟨e, e'⟩ | ⟨x, e, e'⟩
  · exact iff_of_true e' e
  · exact iff_of_false (by omega) (by rw [e]; exact WithBot.coe_ne_bot)

include C in
theorem Cod.tfa (inj : Function.Injective c) : Fa (TL (𝔐 := standard) L) (Tc c) := by
  rintro t u a b ⟨t1, t2, t3⟩ ⟨u1, u2, u3⟩
  have lx : LexS (𝔐 := standard) (NLt standard) (f2 t) (f2 u) ↔ (ofLex a).2 < (ofLex b).2 := dc_lex eq_fa t3 u3
  have le : f2 t = f2 u ↔ (ofLex a).2 = (ofLex b).2 := dc_eq eq_fa t3 u3
  have O : (OLt (𝔐 := standard) L (f1 t) (f1 u) ↔ (ofLex a).1 < (ofLex b).1) ∧ (f1 t = f1 u ↔ (ofLex a).1 = (ofLex b).1) := by
    rcases t2 with ⟨e, e'⟩ | ⟨x, e, e'⟩ <;> rcases u2 with ⟨d, d'⟩ | ⟨y, d, d'⟩ <;> rw [e, e', d, d']
    · exact ⟨iff_of_false (olt_zero (𝔐 := standard) _) (lt_irrefl _), iff_of_true rfl rfl⟩
    · exact ⟨iff_of_true (zero_olt (𝔐 := standard) _) (WithBot.bot_lt_coe y), iff_of_false (by omega) (WithBot.coe_ne_bot).symm⟩
    · exact ⟨iff_of_false (olt_zero (𝔐 := standard) _) not_lt_bot, iff_of_false (by omega) WithBot.coe_ne_bot⟩
    · refine ⟨(olt_succ (𝔐 := standard)).trans ((C.lt x y).trans WithBot.coe_lt_coe.symm), ?_⟩
      rw [WithBot.coe_inj]
      exact ⟨fun h => inj (Nat.succ.inj h), fun h => by rw [h]⟩
  constructor
  · refine (tl (𝔐 := standard)).trans (Iff.trans ?_ Prod.Lex.lt_iff.symm)
    exact or_congr O.1 (and_congr O.2 ((lexL (𝔐 := standard)).trans lx))
  · constructor
    · rintro rfl; exact ofLex.injective (Prod.ext (O.2.mp rfl) (le.mp rfl))
    · rintro rfl; rw [t1, u1, O.2.mpr rfl, le.mpr rfl]

/-- s codes the name M. -/
def Nc (c : X → ℕ) (s : ℕ) (M : Nor X) : Prop := Dc (Tc c) s (M.1.map brk)

theorem num_ex (l : List ℕ) : ∃ u, Dc (· = ·) u l := dc_ex l fun b _ => ⟨b, rfl⟩
theorem tc_ex (c : X → ℕ) (b : WithBot X ×ₗ List ℕ) : ∃ t, Tc c t b := by
  obtain ⟨u, hu⟩ := num_ex (ofLex b).2
  have p1 (x : ℕ) : f1 (pr x u) = x := fst_pair (𝔐 := standard) _ _
  have p2 (x : ℕ) : f2 (pr x u) = u := snd_pair (𝔐 := standard) _ _
  rcases e : (ofLex b).1 with _ | x
  · exact ⟨pr 0 u, by rw [p1, p2], .inl ⟨e, p1 _⟩, by rwa [p2]⟩
  · exact ⟨pr (c x + 1) u, by rw [p1, p2], .inr ⟨x, e, p1 _⟩, by rwa [p2]⟩
/-- Every name has a code. -/
theorem nc_ex (c : X → ℕ) (M : Nor X) : ∃ s, Nc c s M := dc_ex _ fun b _ => tc_ex c b

theorem num_pw {u : ℕ} {l : List ℕ} (h : Dc (· = ·) u l) : u ∈ Pw (𝔐 := standard) Set.univ (NLt standard) ↔ l.Pairwise (· ≥ ·) :=
  (and_iff_right h.1).trans ((and_iff_right fun _ _ => trivial).trans (dc_down eq_fa h))
theorem num_list (u : ℕ) (h : IsSeq (𝔐 := standard) u) : ∃ l : List ℕ, Dc (· = ·) u l :=
  ⟨(List.range (ln u)).map (en u), h, by simp, fun i hi => by simp⟩

include C in
/-- **The codes of the names are the elements of `NmD`.** -/
theorem Cod.dom_iff (inj : Function.Injective c) (s : ℕ) : s ∈ NmD (𝔐 := standard) D L ↔ ∃ M : Nor X, Nc c s M := by
  have F := C.tfa inj
  constructor
  · rintro ⟨h1, h2, h3⟩
    have term (i : ℕ) (hi : i < ln s) : ∃ b : Nm X, Dec b.2 ∧ Tc c (en s i) (brk b) := by
      obtain ⟨t1, t2, t3⟩ := h2 i hi
      obtain ⟨l, hl⟩ := num_list _ t3.1
      rcases t2 with e | ⟨n, -, e, hn⟩
      · exact ⟨(none, l), (num_pw hl).mp t3, t1, .inl ⟨rfl, e⟩, hl⟩
      · obtain ⟨x, rfl⟩ := (C.dom n).mp hn
        exact ⟨(some x, l), (num_pw hl).mp t3, t1, .inr ⟨x, rfl, e⟩, hl⟩
    choose g g1 g2 using term
    let M : Tm X := List.ofFn fun i : Fin (ln s) => g i.1 i.2
    have dM : Dc (Tc c) s (M.map brk) := ⟨h1, by simp [M], fun i hi => by simpa [M] using g2 i (by simpa [M] using hi)⟩
    have aM : ∀ t ∈ M, Dec t.2 := fun t ht => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht; exact g1 _ _
    have pM := (dc_down F dM).mp h3
    refine ⟨⟨M, aM, ?_⟩, dM⟩
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb h => ?_) (List.pairwise_map.mp pM)
    rw [← Bool.not_eq_true, nlt_brk (aM a ha) (aM b hb), not_lt]; exact h
  · rintro ⟨M, h⟩
    refine ⟨h.1, fun i hi => ?_, (dc_down F h).mpr ?_⟩
    · have hi' : i < (M.1.map brk).length := h.2.1 ▸ hi
      obtain ⟨t1, t2, t3⟩ := h.2.2 i hi'
      refine ⟨t1, t2.imp And.right fun ⟨x, _, e⟩ => ⟨c x, (e ▸ Nat.lt_succ_self _ : c x < f1 (en s i)), e, (C.dom _).mpr ⟨x, rfl⟩⟩, (num_pw t3).mpr ?_⟩
      obtain ⟨b, hb, e⟩ := List.mem_map.mp (List.getElem_mem hi')
      have := M.2.1 b hb
      have e2 : b.2 = (ofLex (M.1.map brk)[(show ℕ from i)]).2 := congrArg (fun z => (ofLex z).2) e
      exact e2.subst (motive := Dec) this
    · refine List.pairwise_map.mpr (M.2.2.imp_of_mem fun {a b} ha hb h => ?_)
      rw [← Bool.not_eq_true, nlt_brk (M.2.1 a ha) (M.2.1 b hb), not_lt] at h; exact h

include C in
/-- **The order of the codes is the order of the names.** -/
theorem Cod.order (inj : Function.Injective c) {s t : ℕ} {M N : Nor X} (h : Nc c s M) (k : Nc c t N) : (Lt (NmL (𝔐 := standard) L) s t ↔ M < N) ∧ (s = t ↔ M = N) := by
  have F := C.tfa inj
  refine ⟨(lexL (𝔐 := standard)).trans ((dc_lex F h k).trans ?_), (dc_eq F h k).trans ?_⟩
  · rw [nor_lt, ltG_brk M.2.1 N.2.1]
  · exact (List.map_injective_iff.mpr brk_inj).eq_iff.trans Subtype.ext_iff.symm

/-! ### The relations -/

theorem nc_len {s : ℕ} {M : Nor X} (h : Nc c s M) : ln s = M.1.length := h.2.1.trans (List.length_map _)
theorem nc_one {s : ℕ} {M : Nor X} {t : Nm X} (h : Nc c s M) (e : M.1 = [t]) : ln s = 1 ∧ Tc c (en s 0) (brk t) := by
  have := h.2.2 0 (by rw [e]; exact Nat.one_pos)
  simp only [e, List.map_cons, List.getElem_cons_zero] at this
  exact ⟨by rw [nc_len h, e]; rfl, this⟩
theorem nc_ind {s : ℕ} {M : Nor X} (h : Nc c s M) : ln s = 1 ↔ ∃ t, M.1 = [t] := by rw [nc_len h, List.length_eq_one_iff]

theorem tc_exp {t : ℕ} {b : Nm X} (h : Tc c t (brk b)) : ln (f2 t) = b.2.length := h.2.2.2.1

theorem nc_clP {s : ℕ} {M : Nor X} (h : Nc c s M) : ClP (𝔐 := standard) s ↔ M.1 = [] ∨ ∃ o, M.1 = [(o, [])] := by
  refine or_congr ?_ ⟨?_, ?_⟩
  · change ln s = 0 ↔ _; rw [nc_len h, List.length_eq_zero_iff]
  · rintro ⟨a, b⟩
    obtain ⟨⟨o, l⟩, e⟩ := (nc_ind h).mp a
    have b : ln (f2 (en s 0)) = 0 := b
    rw [tc_exp (nc_one h e).2, List.length_eq_zero_iff] at b
    exact ⟨o, by rw [e, show l = [] from b]⟩
  · rintro ⟨o, e⟩
    exact ⟨(nc_one h e).1, (tc_exp (nc_one h e).2 : ln (f2 (en s 0)) = 0)⟩

theorem nc_isOne {s : ℕ} {M : Nor X} (h : Nc c s M) : One (𝔐 := standard) s ↔ M = MainMeasStr.Nor.qn 0 := by
  refine Iff.trans ?_ (Subtype.ext_iff.trans (by rw [qn_zero])).symm
  constructor
  · rintro ⟨a, b, d⟩
    obtain ⟨⟨o, l⟩, e⟩ := (nc_ind h).mp a
    have T := (nc_one h e).2
    have d : ln (f2 (en s 0)) = 0 := d
    rw [tc_exp T, List.length_eq_zero_iff] at d
    have : o = none := T.none.mp b
    rw [e, this, show l = [] from d]
  · intro e
    have T := (nc_one h e).2
    exact ⟨(nc_one h e).1, T.none.mpr rfl, (tc_exp T : ln (f2 (en s 0)) = 0)⟩

theorem nc_mrk {s j : ℕ} {M : Nor X} (h : Nc c s M) : Mrk (𝔐 := standard) j s ↔ M = MainMeasStr.Nor.qn (j+1) := by
  refine Iff.trans ?_ (Subtype.ext_iff.trans (by rw [qn_succ])).symm
  constructor
  · rintro ⟨a, b, d, f⟩
    obtain ⟨⟨o, l⟩, e⟩ := (nc_ind h).mp a
    have T := (nc_one h e).2
    have d : ln (f2 (en s 0)) = 1 := d
    rw [tc_exp T, List.length_eq_one_iff] at d
    obtain ⟨i, d⟩ := d
    have d : l = [i] := d
    subst d
    have : o = none := T.none.mp b
    have g : en (f2 (en s 0)) 0 = i := T.2.2.2.2 0 Nat.one_pos
    rw [e, this, ← g, show en (f2 (en s 0)) 0 = j from f]
  · intro e
    have T := (nc_one h e).2
    exact ⟨(nc_one h e).1, T.none.mpr rfl, (tc_exp T : ln (f2 (en s 0)) = 1), (T.2.2.2.2 0 Nat.one_pos : en (f2 (en s 0)) 0 = j)⟩

theorem nc_isM {s : ℕ} {M : Nor X} (h : Nc c s M) : IsM (𝔐 := standard) s ↔ ∃ j, M = MainMeasStr.Nor.qn (j+1) :=
  ⟨fun ⟨j, _, k⟩ => ⟨j, (nc_mrk h).mp k⟩, fun ⟨j, k⟩ => ⟨j, ((nc_mrk h).mpr k).lt, (nc_mrk h).mpr k⟩⟩
theorem nc_nxt {s t : ℕ} {M N : Nor X} (h : Nc c s M) (k : Nc c t N) : Nxt (𝔐 := standard) s t ↔ ∃ j, M = MainMeasStr.Nor.qn j ∧ N = MainMeasStr.Nor.qn (j+1) := by
  constructor
  · rintro (⟨a, b⟩ | ⟨j, -, a, b⟩)
    exacts [⟨0, (nc_isOne h).mp a, (nc_mrk (j := 0) k).mp b⟩, ⟨(show ℕ from j) + 1, (nc_mrk h).mp a, (nc_mrk (j := (show ℕ from j) + 1) k).mp b⟩]
  · rintro ⟨_ | j, a, b⟩
    · exact .inl ⟨(nc_isOne h).mpr a, (nc_mrk (j := 0) k).mpr b⟩
    · exact .inr ⟨j, ((nc_mrk h).mpr a).lt, (nc_mrk h).mpr a, (nc_mrk (j := j + 1) k).mpr b⟩

theorem down_brk (M : Nor X) : (M.1.map brk).Pairwise (· ≥ ·) := by
  refine List.pairwise_map.mpr (M.2.2.imp_of_mem fun {a b} ha hb h => ?_)
  rw [← Bool.not_eq_true, nlt_brk (M.2.1 a ha) (M.2.1 b hb), not_lt] at h; exact h

include C in
theorem Cod.add (inj : Function.Injective c) {s t u : ℕ} {M N K : Nor X} (h : Nc c s M) (k : Nc c t N) (q : Nc c u K) : AddR (𝔐 := standard) (TL L) s t u ↔ MainMeasStr.Nor.add M N = K := by
  refine (dc_add (C.tfa inj) h (down_brk M) k q).trans ?_
  rw [← add_list, (List.map_injective_iff.mpr brk_inj).eq_iff, ← Subtype.ext_iff, eq_comm]
  exact Iff.rfl

theorem nc_times (inj : Function.Injective c) {s t u : ℕ} {M N K : Nor X} (h : Nc c s M) (k : Nc c t N) (q : Nc c u K) :
    TimesR (𝔐 := standard) s t u ↔ ∃ j, N = MainMeasStr.Nor.qn (j+1) ∧ MainMeasStr.Nor.mul j M = K := by
  have key (j : ℕ) : MulR (𝔐 := standard) j s u ↔ MainMeasStr.Nor.mul j M = K := by
    refine Iff.trans ?_ Subtype.ext_iff.symm
    rcases e : M.1 with _ | ⟨a, m⟩
    · rw [mul_nil j e]
      have z : ln s = 0 := by rw [nc_len h, e]; rfl
      have z' : ln u = 0 ↔ [] = K.1 := by rw [nc_len q, List.length_eq_zero_iff, eq_comm]
      rw [← z']
      exact ⟨fun w => w.elim And.right fun w => absurd z w.1, fun w => .inl ⟨z, w⟩⟩
    · rw [mul_cons j e]
      have z : ln s ≠ 0 := by rw [nc_len h, e]; simp
      have A : Tc c (en s 0) (brk a) := by have := h.2.2 0 (by rw [e]; simp); simpa only [e, List.map_cons, List.getElem_cons_zero] using this
      have da : a.2.Pairwise (· ≥ ·) := M.2.1 a (by rw [e]; exact List.mem_cons_self)
      constructor
      · rintro (w | ⟨-, w1, w2, w3⟩)
        · exact absurd w.1 z
        obtain ⟨b, eb⟩ := (nc_ind q).mp w1
        have B := (nc_one q eb).2
        have w3 := (dc_put eq_fa A.2.2 da (x := j) (b := j) rfl B.2.2).mp w3
        have w2 : f1 (en u 0) = f1 (en s 0) := w2
        have fe : a.1 = b.1 := by
          rcases A.2.1 with ⟨p, p'⟩ | ⟨x, p, p'⟩ <;> rcases B.2.1 with ⟨r, r'⟩ | ⟨y, r, r'⟩
          · exact Eq.trans p r.symm
          · omega
          · omega
          · have : x = y := inj (by omega)
            subst this; exact Eq.trans p r.symm
        rw [eb]
        exact congrArg (· :: []) (Prod.ext fe w3.symm)
      · intro w
        have B := (nc_one q w.symm).2
        refine .inr ⟨z, (nc_one q w.symm).1, ?_, (dc_put eq_fa A.2.2 da (x := j) (b := j) rfl B.2.2).mpr rfl⟩
        change f1 (en u 0) = f1 (en s 0)
        rcases A.2.1 with ⟨p, p'⟩ | ⟨x, p, p'⟩ <;> rcases B.2.1 with ⟨r, r'⟩ | ⟨y, r, r'⟩
        · omega
        · exact absurd (Eq.trans r.symm p) WithBot.coe_ne_bot
        · exact absurd (Eq.trans p.symm r) WithBot.coe_ne_bot
        · have : x = y := WithBot.coe_inj.mp (Eq.trans p.symm r)
          rw [p', r', this]
  constructor
  · rintro ⟨j, -, a, b⟩; exact ⟨j, (nc_mrk k).mp a, (key j).mp b⟩
  · rintro ⟨j, a, b⟩; exact ⟨j, ((nc_mrk k).mpr a).lt, (nc_mrk k).mpr a, (key j).mpr b⟩

/-! ### Tuples, copies, patterns -/

/-- s codes the tuple x of names. -/
def Tp (c : X → ℕ) {n : ℕ} (s : ℕ) (x : Fin n → Nor X) : Prop := IsSeq (𝔐 := standard) s ∧ ln s = n ∧ ∀ i : Fin n, Nc c (en s i.1) (x i)

/-- Every tuple has a code. -/
theorem tp_ex (c : X → ℕ) {n : ℕ} (x : Fin n → Nor X) : ∃ s, Tp c s x := by
  obtain ⟨s, h1, h2, h3⟩ := dc_ex (R := Nc c) (List.ofFn x) fun b _ => nc_ex c b
  refine ⟨s, h1, h2.trans (List.length_ofFn), fun i => ?_⟩
  have := h3 i.1 (by rw [List.length_ofFn]; exact i.2)
  rwa [List.getElem_ofFn] at this

include C in
theorem Cod.tup (inj : Function.Injective c) {n s : ℕ} {x : Fin n → Nor X} (h : Tp c s x) : Tup (𝔐 := standard) (NmD D L) (NmL L) n s ↔ StrictMono x := by
  constructor
  · intro T i j l
    exact (C.order inj (h.2.2 i) (h.2.2 j)).1.mp (T.inc j.1 j.2 i.1 l)
  · intro m
    exact ⟨h.1, h.2.1, fun i hi => (C.dom_iff inj _).mpr ⟨_, h.2.2 ⟨i, hi⟩⟩, fun i hi j hj => (C.order inj (h.2.2 ⟨j, Nat.lt_trans hj hi⟩) (h.2.2 ⟨i, hi⟩)).1.mpr (m hj)⟩

/-- Every increasing tuple of coded names is the code of an increasing tuple of names. -/
theorem Cod.tup_ex (C : Cod X c D L) (inj : Function.Injective c) {n s : ℕ} (T : Tup (𝔐 := standard) (NmD D L) (NmL L) n s) : ∃ x : Fin n → Nor X, Tp c s x := by
  choose x hx using fun i : Fin n => (C.dom_iff inj _).mp (T.dom i.1 i.2)
  exact ⟨x, T.seq, T.len, hx⟩
end

section
variable {X₀ X : Type} [LinearOrder X₀] [LinearOrder X] {c₀ : X₀ → ℕ} {c : X → ℕ} {D₀ L₀ D L : Set ℕ} (C₀ : Cod X₀ c₀ D₀ L₀) (C : Cod X c D L) (i₀ : Function.Injective c₀) (inj : Function.Injective c) {n y s : ℕ} {x₀ : Fin n → Nor X₀} {x : Fin n → Nor X}
include C₀ C i₀ inj

theorem same_true (h₀ : Tp c₀ y x₀) (h : Tp c s x) : Same (𝔐 := standard) L₀ L n y s ↔ fsN x₀ = fsN x := by
  have A (i : Fin n) := h₀.2.2 i
  have B (i : Fin n) := h.2.2 i
  constructor
  · intro S
    refine MainMeasStr.fs_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · funext i j k; exact propext ((C₀.add i₀ (A i) (A j) (A k)).symm.trans ((S.sum i.1 i.2 j.1 j.2 k.1 k.2).trans (C.add inj (B i) (B j) (B k))))
    · funext i; exact propext ((nc_clP (A i)).symm.trans ((S.closed i.1 i.2).trans (nc_clP (B i))))
    · funext i; exact propext ((nc_isOne (A i)).symm.trans ((S.one i.1 i.2).trans (nc_isOne (B i))))
    · funext i; exact propext ((nc_ind (A i)).symm.trans ((S.ind i.1 i.2).trans (nc_ind (B i))))
    · funext i j k; exact propext ((nc_times i₀ (A i) (A j) (A k)).symm.trans ((S.times i.1 i.2 j.1 j.2 k.1 k.2).trans (nc_times inj (B i) (B j) (B k))))
    · funext i; exact propext ((nc_isM (A i)).symm.trans ((S.mark i.1 i.2).trans (nc_isM (B i))))
    · funext i j; exact propext ((nc_nxt (A i) (A j)).symm.trans ((S.next i.1 i.2 j.1 j.2).trans (nc_nxt (B i) (B j))))
  · intro e
    have g {P : MainMeasClax.Fs n → Prop} : P (fsN x₀) ↔ P (fsN x) := by rw [e]
    refine ⟨fun i hi j hj k hk => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj k hk => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
    · exact (C₀.add i₀ (A ⟨i, hi⟩) (A ⟨j, hj⟩) (A ⟨k, hk⟩)).trans ((g (P := fun F => F.S ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩)).trans (C.add inj (B ⟨i, hi⟩) (B ⟨j, hj⟩) (B ⟨k, hk⟩)).symm)
    · exact (nc_clP (A ⟨i, hi⟩)).trans ((g (P := fun F => F.C ⟨i, hi⟩)).trans (nc_clP (B ⟨i, hi⟩)).symm)
    · exact (nc_isOne (A ⟨i, hi⟩)).trans ((g (P := fun F => F.O ⟨i, hi⟩)).trans (nc_isOne (B ⟨i, hi⟩)).symm)
    · exact (nc_ind (A ⟨i, hi⟩)).trans ((g (P := fun F => F.I ⟨i, hi⟩)).trans (nc_ind (B ⟨i, hi⟩)).symm)
    · exact (nc_times i₀ (A ⟨i, hi⟩) (A ⟨j, hj⟩) (A ⟨k, hk⟩)).trans ((g (P := fun F => F.T ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩)).trans (nc_times inj (B ⟨i, hi⟩) (B ⟨j, hj⟩) (B ⟨k, hk⟩)).symm)
    · exact (nc_isM (A ⟨i, hi⟩)).trans ((g (P := fun F => F.M ⟨i, hi⟩)).trans (nc_isM (B ⟨i, hi⟩)).symm)
    · exact (nc_nxt (A ⟨i, hi⟩) (A ⟨j, hj⟩)).trans ((g (P := fun F => F.X ⟨i, hi⟩ ⟨j, hj⟩)).trans (nc_nxt (B ⟨i, hi⟩) (B ⟨j, hj⟩)).symm)

/-- **Copies**: the coded notion is the notion for names. -/
theorem cop_true (h₀ : Tp c₀ y x₀) (h : Tp c s x) : Cop (𝔐 := standard) L₀ D L y s ↔ StrictMono x ∧ fsN x₀ = fsN x := by
  have e : len (𝔐 := standard) y = n := h₀.2.1
  unfold Cop
  rw [e]
  exact and_congr (C.tup inj h) (same_true C₀ C i₀ inj h₀ h)
end

/-- The same with a pattern D of the level: if x₀ is a copy of D, the copies of its code are the codes of the copies of D. -/
theorem copN_true {X₀ X : Type} [LinearOrder X₀] [LinearOrder X] {c₀ : X₀ → ℕ} {c : X → ℕ} {D₀ L₀ D L : Set ℕ} (C₀ : Cod X₀ c₀ D₀ L₀) (C : Cod X c D L) (i₀ : Function.Injective c₀) (inj : Function.Injective c)
    {P : LogicUnity.CrossRepo.MainMeasPat.Dat} {y s : ℕ} {x₀ : Fin P.1 → Nor X₀} {x : Fin P.1 → Nor X} (h₀ : Tp c₀ y x₀) (h : Tp c s x) (q : MainMeasStr.CopN P x₀) : Cop (𝔐 := standard) L₀ D L y s ↔ MainMeasStr.CopN P x := by
  refine (cop_true C₀ C i₀ inj h₀ h).trans (and_congr_right fun _ => ?_)
  rw [q.2, eq_comm]

section
variable {B : Type} [LinearOrder B] {L : Set ℕ} {R : ℕ → B → Prop} (F : Fa L R) {s t : ℕ} {l l' : List B}
include F
theorem dc_pre (h : Dc R s l) (k : Dc R t l') {m : ℕ} (hm : m ≤ l'.length) : (ln s = m ∧ ∀ i : ℕ, i < m → en s i = en t i) ↔ l = l'.take m := by
  obtain ⟨-, h1, h2⟩ := h; obtain ⟨-, k1, k2⟩ := k
  rw [h1]
  constructor
  · rintro ⟨rfl, q⟩
    exact List.ext_getElem (by rw [List.length_take]; omega) fun i a b => by rw [List.getElem_take]; exact (F _ _ _ _ (h2 i a) (k2 i (by omega))).2.mp (q i a)
  · intro e
    have el : l.length = m := by rw [e, List.length_take]; omega
    refine ⟨el, fun i hi => (F _ _ _ _ (h2 i (by omega)) (k2 i (by omega))).2.mpr ?_⟩
    subst e; rw [List.getElem_take]
theorem dc_sing (h : Dc R s l) (k : Dc R t l') {m : ℕ} (hm : m < l'.length) : (ln s = 1 ∧ en s 0 = en t m) ↔ l = [l'[m]] := by
  obtain ⟨-, h1, h2⟩ := h; obtain ⟨-, k1, k2⟩ := k
  rw [h1]
  constructor
  · rintro ⟨e, q⟩
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp e
    exact congrArg (· :: []) ((F _ _ _ _ (h2 0 Nat.one_pos) (k2 m hm)).2.mp q)
  · rintro rfl
    exact ⟨rfl, (F _ _ _ _ (h2 0 Nat.one_pos) (k2 m hm)).2.mpr rfl⟩
end

section
variable {X : Type} [LinearOrder X] {c : X → ℕ} {D L : Set ℕ} (C : Cod X c D L) (inj : Function.Injective c)

omit [LinearOrder X] in
include inj in
theorem tc_fst {t u : ℕ} {a b : WithBot X ×ₗ List ℕ} (A : Tc c t a) (B : Tc c u b) : f1 t = f1 u ↔ (ofLex a).1 = (ofLex b).1 := by
  rcases A.2.1 with ⟨p, p'⟩ | ⟨x, p, p'⟩ <;> rcases B.2.1 with ⟨r, r'⟩ | ⟨y, r, r'⟩ <;> rw [p, p', r, r']
  · exact iff_of_true rfl rfl
  · exact iff_of_false (by omega) (WithBot.coe_ne_bot).symm
  · exact iff_of_false (by omega) WithBot.coe_ne_bot
  · rw [WithBot.coe_inj]; exact ⟨fun h => inj (Nat.succ.inj h), fun h => by rw [h]⟩

theorem nor_eq {A : Tm X} (h : Norm A) (M : Nor X) : M = nor A ↔ M.1 = A := by
  refine Subtype.ext_iff.trans ?_; change M.1 = nrm A ↔ _; rw [(nor_iff A).mp h]

include C inj in
/-- **Patterns**: the coded notion is "increasing and closed". -/
theorem pat_true {n y : ℕ} {x : Fin n → Nor X} (h : Tp c y x) : Pat (𝔐 := standard) D L y ↔ StrictMono x ∧ ClN (Set.range x) := by
  have e : len (𝔐 := standard) y = n := h.2.1
  have F := C.tfa inj
  have A (i : Fin n) := h.2.2 i
  have bi := List.map_injective_iff.mpr (brk_inj (X := X))
  unfold Pat
  rw [e]
  refine and_congr (C.tup inj h) ⟨fun K => ⟨?_, ?_, ?_, ?_⟩, fun K => ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨p, hp, z⟩ := K.zero
    refine ⟨⟨p, hp⟩, (nor_eq ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩ _).mpr ?_⟩
    have z : ln (en y p) = 0 := z
    rwa [nc_len (A ⟨p, hp⟩), List.length_eq_zero_iff] at z
  · obtain ⟨p, hp, z⟩ := K.one; exact ⟨⟨p, hp⟩, (nc_isOne (A ⟨p, hp⟩)).mp z⟩
  · rintro _ ⟨p, rfl⟩ E t eq
    have lp : ln (en y p) = E.length + 1 := by rw [nc_len (A p), eq]; simp
    obtain ⟨⟨a, ha, a1⟩, b, hb, b1⟩ := K.sum p.1 p.2 E.length (show E.length < ln (en y p) by omega) lp
    have N := (x p).2; rw [eq] at N
    have q1 := (dc_pre F (A ⟨a, ha⟩) (A p) (m := E.length) (by rw [eq]; simp)).mp a1
    have q2 := (dc_sing F (A ⟨b, hb⟩) (A p) (m := E.length) (by rw [eq]; simp)).mp b1
    rw [← List.map_take, eq] at q1
    refine ⟨⟨⟨a, ha⟩, (nor_eq ⟨fun t ht => N.1 t (List.mem_append_left _ ht), (List.pairwise_append.mp N.2).1⟩ _).mpr (bi (by rw [q1, List.take_left' rfl]))⟩, ⟨b, hb⟩, (nor_eq ⟨fun t' ht => ?_, List.pairwise_singleton _ _⟩ _).mpr (bi ?_)⟩
    · exact N.1 t' (List.mem_append_right _ ht)
    · rw [q2]; simp [eq]
  · rintro _ ⟨p, rfl⟩ o l j eq
    obtain ⟨p1, P⟩ := nc_one (A p) eq
    have d : Dec (l ++ [j]) := (x p).2.1 (o, l ++ [j]) (by rw [eq]; exact List.mem_cons_self)
    have lp : ln (f2 (en (en y p) 0)) = l.length + 1 := by rw [tc_exp P]; simp
    obtain ⟨⟨a, ha, a1, a2, a3⟩, m, hm, m1⟩ := K.mul p.1 p.2 p1 l.length (show l.length < ln (f2 (en (en y p) 0)) by omega) lp
    obtain ⟨⟨o', l'⟩, ea⟩ := (nc_ind (A ⟨a, ha⟩)).mp a1
    have Q := (nc_one (A ⟨a, ha⟩) ea).2
    have oo : o' = o := (tc_fst inj Q P).mp a2
    have ll := (dc_pre eq_fa Q.2.2 P.2.2 (m := l.length) (by change _ ≤ (l ++ [j]).length; simp)).mp a3
    have ll : l' = l := ll.trans (List.take_left' rfl)
    have jj : en (f2 (en (en y p) 0)) l.length = j := by
      have := P.2.2.2.2 l.length (by change _ < (l ++ [j]).length; simp)
      rw [this]; change (l ++ [j])[l.length]'_ = j; simp
    refine ⟨⟨⟨a, ha⟩, (nor_eq ⟨fun t ht => ?_, List.pairwise_singleton _ _⟩ _).mpr (by rw [ea, oo, ll])⟩, ⟨m, hm⟩, (nc_mrk (j := j) (A ⟨m, hm⟩)).mp (jj ▸ m1)⟩
    rw [List.mem_singleton.mp ht]; exact (List.pairwise_append.mp d).1
  · obtain ⟨p, hp⟩ := K.zero
    have hp := (nor_eq ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩ _).mp hp
    exact ⟨p.1, p.2, (by rw [nc_len (A p), hp]; rfl : ln (en y p) = 0)⟩
  · obtain ⟨p, hp⟩ := K.one; exact ⟨p.1, p.2, (nc_isOne (A p)).mpr hp⟩
  · intro p hp k hk lk
    have lk : ln (en y p) = (show ℕ from k) + 1 := lk
    have lx : (x ⟨p, hp⟩).1.length = (show ℕ from k) + 1 := (nc_len (A ⟨p, hp⟩)).symm.trans lk
    obtain ⟨E, t, eq⟩ : ∃ E t, (x ⟨p, hp⟩).1 = E ++ [t] := by
      rcases List.eq_nil_or_concat (x ⟨p, hp⟩).1 with z | ⟨E, t, z⟩
      · rw [z] at lx; simp at lx
      · exact ⟨E, t, by rw [z]; simp⟩
    have N := (x ⟨p, hp⟩).2; rw [eq] at N
    have le : E.length = (show ℕ from k) := by rw [eq] at lx; simpa using lx
    obtain ⟨⟨a, ha⟩, b, hb⟩ := K.sum _ ⟨⟨p, hp⟩, rfl⟩ E t eq
    have ha := (nor_eq ⟨fun t ht => N.1 t (List.mem_append_left _ ht), (List.pairwise_append.mp N.2).1⟩ _).mp ha
    have hb := (nor_eq ⟨fun t' ht => N.1 t' (List.mem_append_right _ ht), List.pairwise_singleton _ _⟩ _).mp hb
    refine ⟨⟨a.1, a.2, (dc_pre F (A a) (A ⟨p, hp⟩) (m := (show ℕ from k)) (by rw [List.length_map]; omega)).mpr ?_⟩, b.1, b.2, (dc_sing F (A b) (A ⟨p, hp⟩) (m := (show ℕ from k)) (by rw [List.length_map]; omega)).mpr ?_⟩
    · rw [← List.map_take, ha, eq, List.take_left' le]
    · rw [hb]; simp only [eq, ← le]; simp
  · intro p hp e1 k hk lk
    obtain ⟨⟨o, l'⟩, eq⟩ := (nc_ind (A ⟨p, hp⟩)).mp e1
    obtain ⟨-, P⟩ := nc_one (A ⟨p, hp⟩) eq
    have lx : l'.length = (show ℕ from k) + 1 := (tc_exp P).symm.trans lk
    obtain ⟨l, j, rfl⟩ : ∃ l j, l' = l ++ [j] := by
      rcases List.eq_nil_or_concat l' with z | ⟨E, t, z⟩
      · rw [z] at lx; simp at lx
      · exact ⟨E, t, by rw [z]; simp⟩
    have le : l.length = (show ℕ from k) := by simpa using lx
    have d : Dec (l ++ [j]) := (x ⟨p, hp⟩).2.1 (o, l ++ [j]) (by rw [eq]; exact List.mem_cons_self)
    obtain ⟨⟨a, ha⟩, m, hm⟩ := K.mul _ ⟨⟨p, hp⟩, rfl⟩ o l j eq
    have ha := (nor_eq ⟨fun t ht => by rw [List.mem_singleton.mp ht]; exact (List.pairwise_append.mp d).1, List.pairwise_singleton _ _⟩ _).mp ha
    obtain ⟨a1, Q⟩ := nc_one (A a) ha
    have jj : en (f2 (en (en y p) 0)) (show ℕ from k) = j := by
      have := P.2.2.2.2 (show ℕ from k) (le.symm.trans_lt (by change _ < (l ++ [j]).length; simp))
      rw [this]; change (l ++ [j])[(show ℕ from k)]'_ = j; simp [← le]
    refine ⟨⟨a.1, a.2, a1, (tc_fst inj Q P).mpr rfl, (dc_pre eq_fa Q.2.2 P.2.2 (m := (show ℕ from k)) (le.symm.trans_le (by change _ ≤ (l ++ [j]).length; simp))).mpr ?_⟩, m.1, m.2, ?_⟩
    · exact (List.take_left' le).symm
    · exact (nc_mrk (j := en (f2 (en (en y p) 0)) (show ℕ from k)) (A m)).mpr (by rw [jj]; exact hm)
end

/-- The numbers of the model ℕ with their order. -/
theorem cod_nat : Cod ℕ id Set.univ (NLt standard) := ⟨fun n => ⟨fun _ => ⟨n, rfl⟩, fun _ => trivial⟩, fun _ _ => WeakBase.nlt (𝔐 := standard)⟩

#print axioms copN_true
#print axioms pat_true
end LogicUnity.CrossRepo.WeakBase.Std
