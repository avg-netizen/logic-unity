import LogicUnity.CrossRepo.RoadWeakBaseUnpTcCode
import LogicUnity.CrossRepo.RoadWeakBaseUnpTcThy

/-!
# WEAK BASE: the formula for ≺ and the function symbol χ of S + TI

Inside every model of RCA₀, with the axioms `VK K` of S + TI:

* **`cl_inst`**: each clause for ≺ is derivable for any closed terms in place of its variables (`dj y c`: the clause as one formula). `cg_lt`: equal terms may be replaced in s ≺ t.
* `GX`: the set term {p : ∃a ∃b p = ((a,b), χ(a,b))}, the graph of χ. `gx_in`, `gx_out`: ((s,t),r) ∈ GX and χ(s,t) = r imply each other. `tot_dv`, `fnc_dv`, `cls_dv`: so GX is the graph of a function and satisfies the clauses, on codes.
* **`lam_lt`**: S + TI derives "`lam` at s, t → s ≺ t" for all closed terms. The way: RCA₀ derives the uniqueness `Uq`; so S + TI derives its code (`dv_of_sox`), and GX is put in for the set.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ras.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Unprov (cT cT_sub bnd SOx)
variable {𝔐 : Model.{0}} [RCA0 𝔐] {V K : 𝔐.N} {Γ Δ : Set 𝔐.N} {A B s t u s' t' a b p x y : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local simp] tt_tm

/-- Inclusions between sets that are written out. -/
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))

/-! ### Some rules -/

theorem _root_.LogicUnity.CrossRepo.WeakBase.Ras.DV.orE (h : DV V (insert (Or' A B) Γ)) (f : Fm 0 0 (Or' A B)) : DV V (insert A (insert B Γ)) := by
  obtain ⟨a, b⟩ := w_Or.mp f
  refine DV.cut (C := Or' A B) (h.mono (by stt)) ?_ f
  rw [ng_Or]
  exact DV.and (DV.idm (.mk' a) (by simp) (by simp)) (DV.idm (.mk' b) (by simp) (by simp)) (w_An.mpr ⟨F0.ng a, F0.ng b⟩)
theorem _root_.LogicUnity.CrossRepo.WeakBase.Ras.DV.botE (h : DV V (insert (Ne' (cst 0) (cst 0)) Γ)) : DV V Γ :=
  DV.cut (C := Eq' (cst 0) (cst 0)) (DV.refl tm_cst (.inl rfl)) (by rw [ng_Eq]; exact h) (w_Eq.mpr ⟨tm_cst, tm_cst⟩)
theorem _root_.LogicUnity.CrossRepo.WeakBase.Ras.DV.instA {F : 𝔐.N} (h : DV V (insert (Al F) Γ)) (f : Fm 0 0 (Al F)) (ht : Tm 0 t) : DV V (insert (ins false t 0 F) Γ) := by
  have g := F0.ng f
  refine DV.cut (C := Al F) (h.mono (by stt)) ?_ f
  rw [ng_Al] at g ⊢
  refine DV.exi (t := t) ?_ g ht
  have f1 : Fm (0 + 1) 0 F := w_Al.mp f
  rw [zero_add] at f1
  rw [ins_ng f1]
  exact DV.idm (.mk' (fm_ins0 ht f1)) (by simp) (by simp)
/-- x + 1 = Sx. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Ras.DV.one (hx : Tm 0 x) : DV V (insert (Eq' (Ad x (Sc (cst 0))) (Sc x)) Γ) := by
  have z : Tm 0 (cst 0 : 𝔐.N) := tm_cst
  refine DV.trans (t := Sc (Ad x (cst 0))) (by simp [hx]) (by simp [hx]) (by simp [hx]) ?_ (DV.sc (by simp [hx]) hx ?_)
  · exact DV.ax (s := cst 0) (t := x) (u := cst 0) (v := cst 0) 9 (by simp [Ix]) z hx z z fun X m => by simp [axl] at m ⊢; tauto
  · exact DV.ax (s := cst 0) (t := x) (u := cst 0) (v := cst 0) 8 (by simp [Ix]) z hx z z fun X m => by simp [axl] at m ⊢; tauto
/-- Equal terms in an equation. -/
theorem eq_congr (ha : Tm 0 s) (hb : Tm 0 t) (ha' : Tm 0 s') (hb' : Tm 0 t') (e : ∀ Γ : Set 𝔐.N, DV V (insert (Eq' s s') Γ)) (e' : ∀ Γ : Set 𝔐.N, DV V (insert (Eq' t t') Γ)) : DV V {Ne' s t, Eq' s' t'} := by
  have := ((e {Ne' s t}).symm ha ha').trans ha' ha hb ((DV.hyp ha hb (by simp)))
  exact (this.trans ha' hb hb' (e' _)).mono (by stt)

/-! ### Clauses with terms in place of the variables -/

def tcx (x : Fin 8 → 𝔐.N) : Tt → 𝔐.N
  | .v i => if h : i < 8 then x ⟨i, h⟩ else cst 0 | .z => cst 0 | .s t => Sc (tcx x t) | .ad s t => Ad (tcx x s) (tcx x t) | .mu s t => Gtz.Mu (tcx x s) (tcx x t) | .xc s t => Ch (tcx x s) (tcx x t)
def lcx (x : Fin 8 → 𝔐.N) (l : Tt.Li) : 𝔐.N := if l.1 then Eq' (tcx x l.2.1) (tcx x l.2.2) else Ne' (tcx x l.2.1) (tcx x l.2.2)
/-- **The clause c as one formula**, with the terms x for its variables. -/
def dj (x : Fin 8 → 𝔐.N) (c : List Tt.Li) : 𝔐.N := c.foldr (fun l X => Or' (lcx x l) X) (Ne' (cst 0) (cst 0))
/-- Only the variables v 0 to v 7. -/
def low : Tt → Bool
  | .v i => decide (i < 8) | .z => true | .s t => low t | .ad s t => low s && low t | .mu s t => low s && low t | .xc s t => low s && low t
theorem cla_low : ∀ c ∈ cla, ∀ l ∈ c, (low l.2.1 && low l.2.2) = true := by decide +kernel
theorem tc_x : ∀ t : Tt, low t = true → tc t = tcx (fun i => fv (L i.1) : Fin 8 → 𝔐.N) t := by
  intro t h
  induction t with
  | v i => have h : i < 8 := by simpa [low] using h
           simp [tc, tcx, h]
  | z => rfl
  | s t a => simp only [tc, tcx, a h]
  | ad s t a b => simp only [low, Bool.and_eq_true] at h; simp only [tc, tcx, a h.1, b h.2]
  | mu s t a b => simp only [low, Bool.and_eq_true] at h; simp only [tc, tcx, a h.1, b h.2]
  | xc s t a b => simp only [low, Bool.and_eq_true] at h; simp only [tc, tcx, a h.1, b h.2]
section
variable {z z' : Fin 8 → 𝔐.N} {k : 𝔐.N}
theorem tm_tcx (h : ∀ i, Tm k (z i)) (t : Tt) : Tm k (tcx z t) := by
  induction t with
  | v i => unfold tcx; split_ifs; exacts [h _, tm_cst]
  | z => exact tm_cst
  | s t a => exact tm_Sc.mpr a
  | ad s t a b => exact tm_Ad.mpr ⟨a, b⟩
  | mu s t a b => exact tm_Mu.mpr ⟨a, b⟩
  | xc s t a b => exact tm_Ch.mpr ⟨a, b⟩
theorem fm_lcx (h : ∀ i, Tm k (z i)) (l : Tt.Li) : Fm k 0 (lcx z l) := by
  unfold lcx; split_ifs; exacts [w_Eq.mpr ⟨tm_tcx h _, tm_tcx h _⟩, w_Ne.mpr ⟨tm_tcx h _, tm_tcx h _⟩]
theorem fm_dj (h : ∀ i, Tm k (z i)) (c : List Tt.Li) : Fm k 0 (dj z c) := by
  induction c with
  | nil => exact w_Ne.mpr ⟨tm_cst, tm_cst⟩
  | cons l c a => exact w_Or.mpr ⟨fm_lcx h l, a⟩
theorem oc_tcx (h : ∀ i, ¬ Oc a (z i)) (t : Tt) : ¬ Oc a (tcx z t) := by
  induction t with
  | v i => unfold tcx; split_ifs; exacts [h _, oc_cst]
  | z => exact oc_cst
  | s t a => simpa [tcx] using a
  | ad s t a b => simp [tcx, a, b]
  | mu s t a b => simp [tcx, a, b]
  | xc s t a b => simp [tcx, a, b]
theorem oc_dj (h : ∀ i, ¬ Oc a (z i)) (c : List Tt.Li) : ¬ Oc a (dj z c) := by
  induction c with
  | nil => simp [dj]
  | cons l c b =>
    have : ¬ Oc a (lcx z l) := by unfold lcx; split_ifs <;> simp [oc_tcx h]
    exact fun o => (oc_Or.mp o).elim this b
theorem ins_tcx (h : ∀ i, ins false s k (z i) = z' i) (t : Tt) : ins false s k (tcx z t) = tcx z' t := by
  induction t with
  | v i => unfold tcx; split_ifs; exacts [h _, ins_cst _ _ _ _]
  | z => exact ins_cst _ _ _ _
  | s t a => simp [tcx, a]
  | ad s t a b => simp [tcx, a, b]
  | mu s t a b => simp [tcx, a, b]
  | xc s t a b => simp [tcx, a, b]
theorem ins_dj (h : ∀ i, ins false s k (z i) = z' i) (c : List Tt.Li) : ins false s k (dj z c) = dj z' c := by
  induction c with
  | nil => simp [dj]
  | cons l c b =>
    have : ins false s k (lcx z l) = lcx z' l := by unfold lcx; split_ifs <;> simp [ins_tcx h]
    exact (ins_Or _ _ _ _ _).trans (congrArg₂ (fun x y => Or' x y) this b)
/-- From the sequent to the formula. -/
theorem dj_of (h : ∀ i, Tm 0 (z i)) (c : List Tt.Li) : ∀ {Δ : Set 𝔐.N}, DV V ({X | ∃ l ∈ c, X = lcx z l} ∪ Δ) → DV V (insert (dj z c) Δ) := by
  induction c with
  | nil => intro Δ d; exact d.mono (by rintro X (⟨l, m, _⟩ | m); exacts [by simp at m, .inr m])
  | cons l c a =>
    intro Δ d
    have := a (Δ := insert (lcx z l) Δ) (d.mono (by
      rintro X (⟨l', m, rfl⟩ | m)
      · rcases List.mem_cons.mp m with rfl | m
        exacts [.inr (.inl rfl), .inl ⟨l', m, rfl⟩]
      · exact .inr (.inr m)))
    exact DV.or (this.mono (by stt)) (fm_dj h (l :: c))
/-- **One variable**: a free variable that occurs only once is replaced by a closed term. -/
theorem dj_step {c : List Tt.Li} {i : Fin 8} (h : ∀ j, Tm 0 (z j)) (e : z i = fv a) (o : ∀ j, j ≠ i → ¬ Oc (fv a) (z j)) (hy : Tm 0 y) (d : DV V {dj z c}) : DV V {dj (Function.update z i y) c} := by
  have q (s : 𝔐.N) : ins false s 0 (dj (Function.update z i (bv 0)) c) = dj (Function.update z i s) c := ins_dj (fun j => by
    by_cases g : j = i
    · subst g; simp [ins_bv]
    · simp only [Function.update_of_ne g]; exact insb_cd (cd_tm (h j)) _ _ _) c
  have f : Fm 0 0 (Al (dj (Function.update z i (bv 0)) c)) := w_Al.mpr (fm_dj (fun j => by
    by_cases g : j = i
    · subst g; have := lt_succ_self (0 : 𝔐.N); rw [zero_add] at this; simpa using this
    · simp only [Function.update_of_ne g]; exact tm_mono (h j) zero_le) c)
  have d1 := DV.all (a := a) (Γ := ∅) (A := dj (Function.update z i (bv 0)) c) (by rw [q, ← e, Function.update_eq_self]; exact d.mono (by stt)) f (oc_dj (fun j => by
    by_cases g : j = i
    · subst g; simp
    · simp only [Function.update_of_ne g]; exact o j g) c) (fun X m => m.elim)
  have := d1.instA f hy
  rw [q] at this
  exact this.mono (by stt)
end
theorem bd8 (z : Fin 8 → 𝔐.N) : ∃ b, L 8 ≤ b ∧ ∀ i, z i ≤ b := by
  refine ⟨L 8 + (z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + (z 6 + z 7))))))), le_self_add, fun i => le_add_of_nonneg_of_le zero_le ?_⟩
  fin_cases i
  · exact le_self_add
  · exact le_add_of_nonneg_of_le zero_le le_self_add
  · exact le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le le_self_add)
  · exact le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le le_self_add))
  · exact le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le le_self_add)))
  · exact le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le le_self_add))))
  · exact le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le le_self_add)))))
  · exact le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le (le_add_of_nonneg_of_le zero_le le_add_self)))))
/-- **All variables at once.** First other variables, which occur in none of the terms, then the terms. -/
theorem dj_all {c : List Tt.Li} {z : Fin 8 → 𝔐.N} (h : ∀ i, Tm 0 (z i)) (d : DV V {dj (fun i => fv (L i.1)) c}) : DV V {dj z c} := by
  obtain ⟨b, b8, hb⟩ := bd8 z
  have ne (i j : Fin 8) : (b + L i.1 : 𝔐.N) ≠ L j.1 := fun e => by
    have : (L j.1 : 𝔐.N) < L 8 := L_lt'.mpr j.2
    exact absurd (this.trans_le (b8.trans le_self_add)) (by rw [e]; exact lt_irrefl _)
  have s1 : ∀ m, m ≤ 8 → DV V {dj (fun i : Fin 8 => if i.1 < m then fv (b + L i.1) else fv (L i.1)) c} := by
    intro m
    induction m with
    | zero => intro _; simpa using d
    | succ m ih =>
      intro l
      have := dj_step (i := ⟨m, by omega⟩) (a := L m) (y := fv (b + L m)) (fun j => by split_ifs <;> exact tm_fv) (by simp) (fun j n => by
        have n : j.1 ≠ m := fun e => n (Fin.ext e)
        split_ifs
        · have := ne j ⟨m, by omega⟩; simpa using this
        · simpa using n) tm_fv (ih (by omega))
      convert this using 3
      funext j
      by_cases g : j = ⟨m, by omega⟩
      · subst g; simp
      · have n : j.1 ≠ m := fun e => g (Fin.ext e)
        rw [Function.update_of_ne g]
        by_cases k : j.1 < m
        · rw [if_pos k, if_pos (by omega)]
        · rw [if_neg k, if_neg (by omega)]
  have s2 : ∀ m, m ≤ 8 → DV V {dj (fun i : Fin 8 => if i.1 < m then z i else fv (b + L i.1)) c} := by
    intro m
    induction m with
    | zero => intro _; have := s1 8 le_rfl; simpa using this
    | succ m ih =>
      intro l
      have := dj_step (i := ⟨m, by omega⟩) (a := b + L m) (y := z ⟨m, by omega⟩) (fun j => by split_ifs; exacts [h j, tm_fv]) (by simp) (fun j n => by
        have n : j.1 ≠ m := fun e => n (Fin.ext e)
        split_ifs
        · exact oc_new false ((hb j).trans le_self_add)
        · simpa using n) (h _) (ih (by omega))
      convert this using 3
      funext j
      by_cases g : j = ⟨m, by omega⟩
      · subst g; simp
      · have n : j.1 ≠ m := fun e => g (Fin.ext e)
        rw [Function.update_of_ne g]
        by_cases k : j.1 < m
        · rw [if_pos k, if_pos (by omega)]
        · rw [if_neg k, if_neg (by omega)]
  have := s2 8 le_rfl
  simpa using this
/-- **Each clause, with closed terms in place of its variables, is derivable from the axioms `VK K`.** -/
theorem cl_inst {c : List Tt.Li} (hc : c ∈ cla) {z : Fin 8 → 𝔐.N} (h : ∀ i, Tm 0 (z i)) : DV (VK K) {dj z c} := by
  refine dj_all h ((dj_of (Δ := ∅) (fun _ => tm_fv) c ?_).mono (by stt))
  refine DV.vx (mem_VK.mpr (.inl (mem_kc.mpr ⟨c, hc, rfl⟩))) fun X m => ?_
  obtain ⟨l, hl, rfl⟩ := mem_cc.mp m
  have g := cla_low c hc l hl
  rw [Bool.and_eq_true] at g
  exact .inl ⟨l, hl, by rw [lc, lcx, tc_x _ g.1, tc_x _ g.2]⟩

/-- Equal arguments give equal values of χ. -/
theorem cg_ch (h1 : Tm 0 s) (h2 : Tm 0 s') (h3 : Tm 0 t) (h4 : Tm 0 t') : DV (VK K) {Ne' s s', Ne' t t', Eq' (Ch s t) (Ch s' t')} := by
  have z : ∀ i, Tm 0 ((![s, s', t, t', cst 0, cst 0, cst 0, cst 0] : Fin 8 → 𝔐.N) i) := by intro i; fin_cases i; exacts [h1, h2, h3, h4, tm_cst, tm_cst, tm_cst, tm_cst]
  have d := cl_inst (K := K) (c := [Tt.ne (.v 0) (.v 1), Tt.ne (.v 2) (.v 3), Tt.eq (.xc (.v 0) (.v 2)) (.xc (.v 1) (.v 3))]) (List.mem_append.mpr (.inr (by simp))) z
  have f := fm_dj z [Tt.ne (.v 0) (.v 1), Tt.ne (.v 2) (.v 3), Tt.eq (.xc (.v 0) (.v 2)) (.xc (.v 1) (.v 3))]
  change DV (VK K) {Or' (Ne' s s') (Or' (Ne' t t') (Or' (Eq' (Ch s t) (Ch s' t')) (Ne' (cst 0) (cst 0))))} at d
  change Fm 0 0 (Or' (Ne' s s') (Or' (Ne' t t') (Or' (Eq' (Ch s t) (Ch s' t')) (Ne' (cst 0) (cst 0))))) at f
  have d := DV.orE (Γ := ∅) (d.mono (by stt)) f
  have f := (w_Or.mp f).2
  have d := DV.orE (Γ := {Ne' s s'}) (d.mono (by stt)) f
  have f := (w_Or.mp f).2
  have d := DV.orE (Γ := {Ne' s s', Ne' t t'}) (d.mono (by stt)) f
  exact DV.botE (d.mono (by stt))
/-- **Equal terms in s ≺ t.** -/
theorem cg_lt (h1 : Tm 0 s) (h2 : Tm 0 s') (h3 : Tm 0 t) (h4 : Tm 0 t') (e : DV (VK K) (insert (Eq' s s') Γ)) (e' : DV (VK K) (insert (Eq' t t') Γ)) : DV (VK K) (insert (Nt' s t) (insert (Lt' s' t') Γ)) := by
  refine DV.cut (C := Eq' s s') (e.mono (by stt)) ?_ (w_Eq.mpr ⟨h1, h2⟩)
  refine DV.cut (C := Eq' t t') (e'.mono (by stt)) ?_ (w_Eq.mpr ⟨h3, h4⟩)
  rw [ng_Eq, ng_Eq]
  have T := tm_Ch.mpr ⟨h1, h3⟩
  have T' := tm_Ch.mpr ⟨h2, h4⟩
  have O : Tm 0 (Sc (cst 0) : 𝔐.N) := tm_Sc.mpr tm_cst
  exact (DV.eucl (Γ := {Ne' s s', Ne' t t', Nt' s t}) T T' O ((cg_ch h1 h2 h3 h4).mono (by stt)) (DV.hyp T O (by simp))).mono (by stt)

/-- Equal arguments, as equations. -/
theorem ch_eq (h1 : Tm 0 s) (h2 : Tm 0 s') (h3 : Tm 0 t) (h4 : Tm 0 t') (e : DV (VK K) (insert (Eq' s s') Γ)) (e' : DV (VK K) (insert (Eq' t t') Γ)) : DV (VK K) (insert (Eq' (Ch s t) (Ch s' t')) Γ) := by
  refine DV.cut (C := Eq' s s') (e.mono (by stt)) ?_ (w_Eq.mpr ⟨h1, h2⟩)
  refine DV.cut (C := Eq' t t') (e'.mono (by stt)) ?_ (w_Eq.mpr ⟨h3, h4⟩)
  rw [ng_Eq, ng_Eq]; exact (cg_ch h1 h2 h3 h4).mono (by stt)

/-! ### The graph of χ as a set term -/

/-- The code of the pair (s, t). -/
def PR (s t : 𝔐.N) : 𝔐.N := Ad (Gtz.Mu (Ad s t) (Ad s t)) s
/-- p = ((s, t), χ(s, t)). -/
def P0 (p s t : 𝔐.N) : 𝔐.N := Eq' p (PR (PR s t) (Ch s t))
/-- **{p : ∃a ∃b p = ((a,b), χ(a,b))}.** -/
def AX : 𝔐.N := Ex' (Ex' (P0 (bv (L 2)) (bv (L 1)) (bv (L 0))))
def GX : 𝔐.N := Cm AX
theorem tm_PR {k : 𝔐.N} : Tm k (PR s t) ↔ Tm k s ∧ Tm k t := by simp only [PR, tm_Ad, tm_Mu]; tauto
theorem fm_P0 {k : 𝔐.N} (h : Tm k p) (hs : Tm k s) (ht : Tm k t) : Fm k 0 (P0 p s t) :=
  w_Eq.mpr ⟨h, tm_PR.mpr ⟨tm_PR.mpr ⟨hs, ht⟩, tm_Ch.mpr ⟨hs, ht⟩⟩⟩
theorem fm_AX : Fm 1 0 (AX : 𝔐.N) := by
  refine w_Ex.mpr (w_Ex.mpr ?_)
  rw [show (1 : 𝔐.N) + 1 + 1 = L 3 by simp [L_succ, L_zero]]
  exact fm_P0 (tm_bv.mpr (L_lt'.mpr (by norm_num))) (tm_bv.mpr (L_lt'.mpr (by norm_num))) (tm_bv.mpr (L_lt'.mpr (by norm_num)))
theorem cdX_GX : CdX (GX : 𝔐.N) := cdX_Cm fm_AX (by simp [AX, P0])
theorem ins_P0 (c k p s t : 𝔐.N) : ins false c k (P0 p s t) = P0 (ins false c k p) (ins false c k s) (ins false c k t) := by simp [P0, PR]
theorem ins_L (c : 𝔐.N) (i j : ℕ) : ins false c (L i) (bv (L j)) = if j = i then c else bv (L j) := by rw [ins_bv]; simp
theorem ins_AX (p : 𝔐.N) : ins false p 0 AX = Ex' (Ex' (P0 p (bv (L 1)) (bv (L 0)))) := by
  rw [AX, ← L_zero, ins_Ex, ins_Ex, ic_n2, ← L_succ, ← L_succ, ins_P0, ins_L, ins_L, ins_L]; simp
theorem ins_AX1 (hp : Cd p) (s : 𝔐.N) : ins false s 0 (Ex' (P0 p (bv (L 1)) (bv (L 0)))) = Ex' (P0 p s (bv (L 0))) := by
  rw [← L_zero, ins_Ex, ic_n2, ← L_succ, ins_P0, ins_L, ins_L, insb_cd hp]; simp
theorem ins_AX2 (hp : Cd p) (hs : Cd s) : ins false t 0 (P0 p s (bv (L 0))) = P0 p s t := by
  rw [← L_zero, ins_P0, ins_L, insb_cd hp, insb_cd hs]; simp
theorem fm_AXs (hp : Tm 0 p) (hs : Tm 0 s) : Fm 0 0 (Ex' (Ex' (P0 p (bv (L 1)) (bv (L 0))))) ∧ Fm 0 0 (Ex' (P0 p s (bv (L 0)))) := by
  constructor
  · refine w_Ex.mpr (w_Ex.mpr ?_)
    rw [show (0 : 𝔐.N) + 1 + 1 = L 2 by simp [L_succ, L_zero]]
    exact fm_P0 (tm_mono hp zero_le) (tm_bv.mpr (L_lt'.mpr (by norm_num))) (tm_bv.mpr (L_lt'.mpr (by norm_num)))
  · refine w_Ex.mpr ?_
    rw [show (0 : 𝔐.N) + 1 = L 1 by simp [L_succ, L_zero]]
    exact fm_P0 (tm_mono hp zero_le) (tm_mono hs zero_le) (tm_bv.mpr (L_lt'.mpr (by norm_num)))
/-- Equal parts give equal pairs. -/
theorem pr_eq (h1 : Tm 0 s) (h2 : Tm 0 s') (h3 : Tm 0 t) (h4 : Tm 0 t') (e : DV V (insert (Eq' s s') Γ)) (e' : DV V (insert (Eq' t t') Γ)) : DV V (insert (Eq' (PR s t) (PR s' t')) Γ) := by
  have a := DV.ad h1 h2 h3 h4 e e'
  have t1 := tm_Ad.mpr ⟨h1, h3⟩; have t2 := tm_Ad.mpr ⟨h2, h4⟩
  exact DV.ad (tm_Mu.mpr ⟨t1, t1⟩) (tm_Mu.mpr ⟨t2, t2⟩) h1 h2 (DV.mu t1 t2 t1 t2 a a) e
/-- χ(s, t) = r → ((s, t), r) ∈ GX. -/
theorem gx_in {r : 𝔐.N} (hs : Tm 0 s) (ht : Tm 0 t) (hr : Tm 0 r) : DV V {Ne' (Ch s t) r, El (PR (PR s t) r) GX} := by
  have hq : Tm 0 (PR s t) := tm_PR.mpr ⟨hs, ht⟩
  have hp : Tm 0 (PR (PR s t) r) := tm_PR.mpr ⟨hq, hr⟩
  have hc : Tm 0 (Ch s t) := tm_Ch.mpr ⟨hs, ht⟩
  obtain ⟨f, f'⟩ := fm_AXs hp hs
  refine (DV.me (Γ := {Ne' (Ch s t) r}) (A := AX) ?_ (w_El.mpr ⟨hp, cdX_GX.st 0 0⟩)).mono (by unfold GX; stt)
  rw [ins_AX]
  refine DV.exi (t := s) ?_ f hs
  rw [ins_AX1 (cd_tm hp)]
  refine DV.exi (t := t) ?_ f' ht
  rw [ins_AX2 (cd_tm hp) (cd_tm hs)]
  exact pr_eq hq hq hr hc (DV.refl hq (.inl rfl)) ((DV.hyp (Γ := {Ne' (Ch s t) r}) hc hr (by simp)).symm hc hr)
/-- The code of a pair determines the pair, on codes. -/
theorem pinj_dv (h1 : Tm 0 s) (h2 : Tm 0 t) (h3 : Tm 0 s') (h4 : Tm 0 t') : DV V {Ne' (PR s t) (PR s' t'), An (Eq' s s') (Eq' t t')} := by
  have d : DV V {(sC pinj : 𝔐.N)} := dv_of_sox (Unprov.Prv.mono (fun _ h => .inl (.inl h)) pinj_prv)
  have H : ∀ i, CdX ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have c0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have d1 := DV.inst (Γ := ∅) c0 H _ (cd_tm h4) (d.mono (by unfold sC pinj; stt))
  have c1 := cd_cons c0 (cd_tm h4)
  have d2 := DV.inst c1 H _ (cd_tm h3) d1
  have c2 := cd_cons c1 (cd_tm h3)
  have d3 := DV.inst c2 H _ (cd_tm h2) d2
  have c3 := cd_cons c2 (cd_tm h2)
  have d4 := DV.inst c3 H _ (cd_tm h1) d3
  rw [gC_imp] at d4
  exact (DV.impE d4 (fm_gC (cd_cons c3 (cd_tm h1)) H _) (fm_gC (cd_cons c3 (cd_tm h1)) H _)).mono (by
    intro X m
    simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at m
    rcases m with h | h
    exacts [.inl (h.trans (by rw [gC_eq, ng_Eq]; rfl)), .inr h])
/-- ((s, t), r) ∈ GX → χ(s, t) = r. -/
theorem gx_out {r : 𝔐.N} (hs : Tm 0 s) (ht : Tm 0 t) (hr : Tm 0 r) : DV (VK K) {Nl (PR (PR s t) r) GX, Eq' (Ch s t) r} := by
  have hq : Tm 0 (PR s t) := tm_PR.mpr ⟨hs, ht⟩
  have hp : Tm 0 (PR (PR s t) r) := tm_PR.mpr ⟨hq, hr⟩
  have hc : Tm 0 (Ch s t) := tm_Ch.mpr ⟨hs, ht⟩
  obtain ⟨f, -⟩ := fm_AXs hp hs
  have b0 : Bd ({Eq' (Ch s t) r} : Set 𝔐.N) := by have := (bd_empty (𝔐 := 𝔐)).ins (Eq' (Ch s t) r); simpa using this
  refine (DV.nm (Γ := {Eq' (Ch s t) r}) (A := AX) ?_ (w_Nl.mpr ⟨hp, cdX_GX.st 0 0⟩)).mono (by unfold GX; stt)
  rw [ins_AX, ng_Ex]
  have g := F0.ng f
  rw [ng_Ex] at g
  refine DV.alln b0 g fun a => ?_
  rw [ins_ng (w_Ex.mp f), ins_AX1 (cd_tm hp), ng_Ex]
  have fx := (fm_AXs hp (tm_fv (a := a))).2
  have g := F0.ng fx
  rw [ng_Ex] at g
  refine DV.alln b0 g fun b => ?_
  rw [ins_ng (w_Ex.mp fx), ins_AX2 (cd_tm hp) (cd_fv a)]
  have fa : Tm 0 (fv a : 𝔐.N) := tm_fv
  have fb : Tm 0 (fv b : 𝔐.N) := tm_fv
  have hq' : Tm 0 (PR (fv a) (fv b) : 𝔐.N) := tm_PR.mpr ⟨fa, fb⟩
  have hc' : Tm 0 (Ch (fv a) (fv b) : 𝔐.N) := tm_Ch.mpr ⟨fa, fb⟩
  rw [P0, ng_Eq]
  have d := pinj_dv (V := VK K) hq hr hq' hc'
  have e1 : Fo (Eq' (PR s t) (PR (fv a) (fv b))) := .mk' (w_Eq.mpr ⟨hq, hq'⟩)
  have e2 : Fo (Eq' r (Ch (fv a) (fv b))) := .mk' (w_Eq.mpr ⟨hr, hc'⟩)
  have d1 := DV.andl (Γ := {Ne' (PR (PR s t) r) (PR (PR (fv a) (fv b)) (Ch (fv a) (fv b)))}) (d.mono (by stt)) e1 e2
  have d2 := DV.andr (Γ := {Ne' (PR (PR s t) r) (PR (PR (fv a) (fv b)) (Ch (fv a) (fv b)))}) (d.mono (by stt)) e1 e2
  have k := pinj_dv (V := VK K) hs ht fa fb
  have e3 : Fo (Eq' s (fv a)) := .mk' (w_Eq.mpr ⟨hs, fa⟩)
  have e4 : Fo (Eq' t (fv b)) := .mk' (w_Eq.mpr ⟨ht, fb⟩)
  have k1 := DV.andl (Γ := {Ne' (PR s t) (PR (fv a) (fv b))}) (k.mono (by stt)) e3 e4
  have k2 := DV.andr (Γ := {Ne' (PR s t) (PR (fv a) (fv b))}) (k.mono (by stt)) e3 e4
  have c := ch_eq hs fa ht fb k1 k2
  have c : DV (VK K) (insert (Eq' (Ch s t) (Ch (fv a) (fv b))) {Ne' (PR (PR s t) r) (PR (PR (fv a) (fv b)) (Ch (fv a) (fv b)))}) := by
    refine DV.cut (C := Eq' (PR s t) (PR (fv a) (fv b))) (d1.mono (by stt)) ?_ (w_Eq.mpr ⟨hq, hq'⟩)
    rw [ng_Eq]; exact c.mono (by stt)
  exact (DV.trans hc hc' hr c (d2.symm hr hc')).mono (by stt)

/-! ### The clauses for the set term -/

theorem tm_eq {z : Fin 8 → 𝔐.N} (h : ∀ i, Tm 0 (z i)) : ∀ t : Tt, pure t = true → Tm 0 (cT z (tmT t)) ∧ ∀ Γ : Set 𝔐.N, DV V (insert (Eq' (tcx z t) (cT z (tmT t))) Γ) := by
  intro t g
  refine ⟨tm_cT h _, ?_⟩
  induction t with
  | v i =>
    have g : i < 8 := by simpa [pure] using g
    intro Γ; simp only [tcx, tmT, dif_pos g]; exact DV.refl (h _) (.inl rfl)
  | z => intro Γ; exact DV.refl tm_cst (.inl rfl)
  | s t a =>
    intro Γ
    have T := tm_tcx h t
    have T' := tm_cT h (tmT t)
    exact DV.trans (tm_Sc.mpr T) (tm_Sc.mpr T') (tm_Ad.mpr ⟨T', tm_Sc.mpr tm_cst⟩) (DV.sc T T' (a g Γ)) (DV.symm (tm_Ad.mpr ⟨T', tm_Sc.mpr tm_cst⟩) (tm_Sc.mpr T') (DV.one T'))
  | ad s t a b => simp only [pure, Bool.and_eq_true] at g; intro Γ; exact DV.ad (tm_tcx h s) (tm_cT h _) (tm_tcx h t) (tm_cT h _) (a g.1 Γ) (b g.2 Γ)
  | mu s t a b => simp only [pure, Bool.and_eq_true] at g; intro Γ; exact DV.mu (tm_tcx h s) (tm_cT h _) (tm_tcx h t) (tm_cT h _) (a g.1 Γ) (b g.2 Γ)
  | xc => simp [pure] at g
/-- GX for the set variable. -/
def GS : Fin 1 → 𝔐.N := cns GX nil
theorem cdX_GS : ∀ i, CdX ((GS : Fin 1 → 𝔐.N) i) := cdX_cons (fun i => i.elim0) cdX_GX
theorem atm_map {z : Fin 8 → 𝔐.N} (h : ∀ i, Tm 0 (z i)) (b : Bool) (s t : Tt) (g : good (b, s, t) = true) :
    DV (VK K) {Ne' (tcx z s) (tcx z t), gC GS z (atm (s, t))} ∧ DV (VK K) {Eq' (tcx z s) (tcx z t), ng (gC GS z (atm (s, t)))} := by
  have E {a b : Tt} (g : pure a = true ∧ pure b = true) : DV (VK K) {Ne' (tcx z a) (tcx z b), gC GS z (tmT a ≐ tmT b)} ∧ DV (VK K) {Eq' (tcx z a) (tcx z b), ng (gC GS z (tmT a ≐ tmT b))} := by
    have T := tm_tcx h a; have T' := tm_tcx h b
    obtain ⟨U, e⟩ := tm_eq (V := VK K) h a g.1; obtain ⟨U', e'⟩ := tm_eq (V := VK K) h b g.2
    rw [gC_eq, ng_Eq]
    exact ⟨eq_congr T T' U U' e e', (eq_congr U U' T T' (fun Γ => (e Γ).symm T U) fun Γ => (e' Γ).symm T' U').mono (by stt)⟩
  cases s with
  | xc x y =>
    simp only [good, Bool.and_eq_true] at g
    have T := tm_tcx h x; have T' := tm_tcx h y; have T'' := tm_tcx h t
    obtain ⟨U, e⟩ := tm_eq (V := VK K) h x g.1.1; obtain ⟨U', e'⟩ := tm_eq (V := VK K) h y g.1.2; obtain ⟨U'', e''⟩ := tm_eq (V := VK K) h t g.2
    have E1 := fun Γ : Set 𝔐.N => ch_eq T U T' U' (e Γ) (e' Γ)
    have c := tm_Ch.mpr ⟨T, T'⟩; have c' := tm_Ch.mpr ⟨U, U'⟩
    change DV (VK K) {Ne' (Ch (tcx z x) (tcx z y)) (tcx z t), El (PR (PR (cT z (tmT x)) (cT z (tmT y))) (cT z (tmT t))) GX} ∧ DV (VK K) {Eq' (Ch (tcx z x) (tcx z y)) (tcx z t), ng (El (PR (PR (cT z (tmT x)) (cT z (tmT y))) (cT z (tmT t))) GX)}
    rw [ng_El]
    constructor
    · refine DV.cut (C := Eq' (Ch (cT z (tmT x)) (cT z (tmT y))) (cT z (tmT t))) ((eq_congr c T'' c' U'' E1 e'').mono (by stt)) ?_ (w_Eq.mpr ⟨c', U''⟩)
      rw [ng_Eq]; exact (gx_in U U' U'').mono (by stt)
    · refine DV.cut (C := Eq' (Ch (cT z (tmT x)) (cT z (tmT y))) (cT z (tmT t))) ((gx_out U U' U'').mono (by stt)) ?_ (w_Eq.mpr ⟨c', U''⟩)
      rw [ng_Eq]; exact (eq_congr c' U'' c T'' (fun Γ => (E1 Γ).symm c c') fun Γ => (e'' Γ).symm T'' U'').mono (by stt)
  | v i => exact E (good_ne (by simp) g)
  | z => exact E (good_ne (by simp) g)
  | s x => exact E (good_ne (by simp) g)
  | ad x y => exact E (good_ne (by simp) g)
  | mu x y => exact E (good_ne (by simp) g)
theorem lit_map {z : Fin 8 → 𝔐.N} (h : ∀ i, Tm 0 (z i)) (l : Tt.Li) (g : good l = true) : DV (VK K) {ng (lcx z l), gC GS z (lit l)} := by
  obtain ⟨b, s, t⟩ := l
  have := atm_map (K := K) h b s t g
  cases b
  · change DV (VK K) {ng (Ne' (tcx z s) (tcx z t)), gC GS z (∼(atm (s, t)))}
    rw [ng_Ne, gC_not]; exact this.2
  · change DV (VK K) {ng (Eq' (tcx z s) (tcx z t)), gC GS z (atm (s, t))}
    rw [ng_Eq]; exact this.1
theorem dj_map {z : Fin 8 → 𝔐.N} (h : ∀ i, Tm 0 (z i)) (c : List Tt.Li) (g : ∀ l ∈ c, good l = true) : DV (VK K) {ng (dj z c), gC GS z (cls c)} := by
  have hc := fun i => cd_tm (h i)
  induction c with
  | nil => rw [show ng (dj z []) = Eq' (cst 0) (cst 0) from ng_Ne _ _]; exact DV.refl (s := cst 0) tm_cst (.inl rfl)
  | cons l c ih =>
    have a := lit_map (K := K) h l (g l (by simp))
    have b := ih fun l m => g l (by simp [m])
    have f := fm_gC hc cdX_GS (cls (l :: c))
    change Fm 0 0 (gC GS z (lit l ⋎ cls c)) at f
    change DV (VK K) {ng (Or' (lcx z l) (dj z c)), gC GS z (lit l ⋎ cls c)}
    rw [gC_or] at f ⊢
    have f' := F0.ng (fm_dj h (l :: c))
    change Fm 0 0 (ng (Or' (lcx z l) (dj z c))) at f'
    rw [ng_Or] at f' ⊢
    refine DV.and ?_ ?_ f'
    · exact (DV.orl (Γ := {ng (lcx z l)}) (a.mono (by stt)) f).mono (by stt)
    · exact (DV.orr (Γ := {ng (dj z c)}) (b.mono (by stt)) f).mono (by stt)
/-- **GX satisfies the clauses, on codes.** -/
theorem cls_dv {z : Fin 8 → 𝔐.N} (h : ∀ i, Tm 0 (z i)) {c : List Tt.Li} (hc : c ∈ cla2) : DV (VK K) {gC GS z (cls c)} :=
  DV.cut (C := dj z c) ((cl_inst (List.mem_filter.mp hc).1 h).mono (by stt)) ((dj_map h c (cla2_good c hc)).mono (by stt)) (fm_dj h c)
theorem gC_ex {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (φ : Fml Syn.Tm (n+1) k) : gC C c φ.ex = Ex' (gn C c φ) := by
  rw [Fml.ex, gC_not, gC_all, ng_Al]; exact congrArg (fun x => Ex' x) (ng_ng_cG φ)
/-- **GX is the graph of a function, on codes.** -/
theorem tot_dv : DV V {(gC GS nil tot : 𝔐.N)} := by
  have c0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  refine (DV.gen (Γ := ∅) c0 cdX_GS bd_empty _ fun x hx => ?_).mono (by unfold tot; stt)
  have c1 := cd_cons c0 hx
  refine DV.gen c1 cdX_GS bd_empty _ fun y hy => ?_
  have c2 := cd_cons c1 hy
  have hc : Tm 0 (Ch x y) := tm_Ch.mpr ⟨hx.tm0, hy.tm0⟩
  have f := fm_gC c2 cdX_GS (.ex (.mem (pr (pr (.var 2) (.var 1)) (.var 0)) 0))
  rw [gC_ex] at f ⊢
  refine DV.exi (t := Ch x y) ?_ f hc
  rw [(ins_gn c2 cdX_GS _ _).1]
  have d := DV.cut (C := Eq' (Ch x y) (Ch x y)) (Γ := {El (PR (PR x y) (Ch x y)) GX}) (DV.refl (V := V) hc (.inl rfl)) (by rw [ng_Eq]; exact (gx_in hx.tm0 hy.tm0 hc).mono (by stt)) (w_Eq.mpr ⟨hc, hc⟩)
  exact d.mono fun X m => .inl m
theorem fnc_dv : DV (VK K) {(gC GS nil fnc : 𝔐.N)} := by
  have c0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  refine (DV.gen (Γ := ∅) c0 cdX_GS bd_empty _ fun x hx => ?_).mono (by unfold fnc; stt)
  have c1 := cd_cons c0 hx
  refine DV.gen c1 cdX_GS bd_empty _ fun y hy => ?_
  have c2 := cd_cons c1 hy
  refine DV.gen c2 cdX_GS bd_empty _ fun u hu => ?_
  have c3 := cd_cons c2 hu
  refine DV.gen c3 cdX_GS bd_empty _ fun v hv => ?_
  have c4 := cd_cons c3 hv
  have f := fm_gC c4 cdX_GS (.mem (pr (pr (.var 3) (.var 2)) (.var 1)) 0 ⟹ .mem (pr (pr (.var 3) (.var 2)) (.var 0)) 0 ⟹ .var 1 ≐ .var 0)
  rw [gC_imp] at f ⊢
  refine DV.or ?_ f
  have f := (w_Or.mp f).2
  rw [gC_imp] at f ⊢
  refine (DV.or (Γ := {ng (gC GS _ (.mem (pr (pr (.var 3) (.var 2)) (.var 1)) 0))}) ?_ f).mono (by stt)
  change DV (VK K) (insert (ng (El (PR (PR x y) v) GX)) (insert (Eq' u v) {ng (El (PR (PR x y) u) GX)}))
  rw [ng_El, ng_El]
  have hc : Tm 0 (Ch x y) := tm_Ch.mpr ⟨hx.tm0, hy.tm0⟩
  exact (DV.eucl (Γ := {Nl (PR (PR x y) v) GX, Nl (PR (PR x y) u) GX}) hc hu.tm0 hv.tm0 ((gx_out hx.tm0 hy.tm0 hu.tm0).mono (by stt)) ((gx_out hx.tm0 hy.tm0 hv.tm0).mono (by stt))).mono (by stt)
/-- The code of "x ≺ y" as a formula without χ. -/
noncomputable def LX (s t : 𝔐.N) : 𝔐.N := gC nil (cns s (cns t nil)) lam
theorem gC_la {n k : ℕ} {C : Fin k → 𝔐.N} {c : Fin n → 𝔐.N} (s t : Syn.Tm n) : gC C c (la s t) = LX (cT c s) (cT c t) := by
  refine (gC_sub _ _ lam).trans ?_
  unfold LX
  congr 1
  · exact funext fun i => i.elim0
  · funext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i
/-- **From the formula to χ.** -/
theorem lam_lt (hs : Tm 0 s) (ht : Tm 0 t) : DV (VK K) {ng (LX s t), Lt' s t} := by
  have c0 : ∀ i, Cd ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have H : ∀ i, CdX ((nil : Fin 0 → 𝔐.N) i) := fun i => i.elim0
  have d : DV (VK K) {(sC Uq : 𝔐.N)} := dv_of_sox (Unprov.Prv.mono (fun _ h => .inl (.inl h)) uq_prv)
  have d := DV.instS (Γ := ∅) c0 H _ cdX_GX (d.mono (by unfold sC Uq; stt))
  have key : ∀ k : List (List Tt.Li), (∀ c ∈ k, c ∈ cla2) → DV (VK K) {gC GS nil (ccl k)} → DV (VK K) {gC GS nil concl} := by
    intro k
    induction k with
    | nil => intro _ h; exact h
    | cons c k ih =>
      intro m h
      exact ih (fun c h => m c (by simp [h])) (dv_mp (φ := (cls c).clN) c0 cdX_GS h (dv_clN (cls c) cdX_GS (fun z hz => cls_dv (fun i => (hz i).tm0) (m c (by simp))) nil))
  have d := dv_mp c0 cdX_GS (dv_mp c0 cdX_GS (φ := tot) (d.mono (by unfold GS; stt)) tot_dv) fnc_dv
  have d := key cla2 (fun _ h => h) d
  have d1 := DV.inst (Γ := ∅) c0 cdX_GS _ (cd_tm ht) (d.mono (by unfold concl; stt))
  have c1 := cd_cons c0 (cd_tm ht)
  have d2 := DV.inst c1 cdX_GS _ (cd_tm hs) d1
  have c2 := cd_cons c1 (cd_tm hs)
  rw [gC_imp] at d2
  have d3 := DV.impE d2 (fm_gC c2 cdX_GS _) (fm_gC c2 cdX_GS _)
  rw [gC_la] at d3
  have O : Tm 0 (Sc (cst 0) : 𝔐.N) := tm_Sc.mpr tm_cst
  have f : Fm 0 0 (El (PR (PR s t) (Sc (cst 0))) GX) := w_El.mpr ⟨tm_PR.mpr ⟨tm_PR.mpr ⟨hs, ht⟩, O⟩, cdX_GX.st 0 0⟩
  refine DV.cut (C := El (PR (PR s t) (Sc (cst 0))) GX) (d3.mono ?_) ?_ f
  · intro X m
    simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at m ⊢
    rcases m with rfl | rfl
    exacts [.inr (.inl rfl), .inl rfl]
  · rw [ng_El]; exact (gx_out hs ht O).mono (by stt)
end LogicUnity.CrossRepo.WeakBase.Ras.Unp
