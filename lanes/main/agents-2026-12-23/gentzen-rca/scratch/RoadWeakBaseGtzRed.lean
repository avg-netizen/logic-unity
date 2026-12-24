import RoadWeakBaseGtzTre

/-!
# WEAK BASE, the system PAT: the reduction, in every model of RCA₀

A closed tree T is read as an infinitary derivation, whose last rule is computed from T.
* `kd T`: its kind: 0 an axiom, 1 ∧ or ∀, 2 ∨ or ∃, 3 repetition, 4 cut. `pr T`: its formula. `wt T`: the witness for ∨ and ∃. `Sub P n`: the part number n of P: A or B for A ∧ B and A ∨ B, the instance F(n) for ∀xF and ∃xF.
* `ch m T`: the premise number m. The number m is an argument, so for ∀ only the leaf that is this premise gets the value m for its variable.
* `chn d ρ n`: the n cuts from A(0) to A(n), for an induction.
* **`step`**: each premise is a tree, with a smaller notation and no larger rank bound; its end sequent is that of T with at most the formula that the rule adds; the rank of a cut formula is below `tg T`.
* **`step_empty`**: if the end sequent of T is empty and `tg T = 0`, then the same holds for `ch 0 T`, which has a smaller notation.
* **`pat_of_eps`**: if no sequence of notations below ε₀ descends, then there is no d with `Der d` and `need d = 0`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz
open LogicUnity.CrossRepo.WeakBase RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The parts of a formula -/

open Classical in
/-- The part number n of the formula P. -/
noncomputable def Sub (P n : 𝔐.N) : 𝔐.N := if hd P = L 8 ∨ hd P = L 9 then (if n = 0 then p1 P else p2 P) else num n 0 (p1 P)
theorem fn_Sub : Fn fun v : Fin 2 → 𝔐.N => Sub (v 0) (v 1) := by unfold Sub; gdd [fn_num.app3]
/-- P is a conjunction or ∀; P is a disjunction or ∃. -/
def Cj (P : 𝔐.N) : Prop := P = An (p1 P) (p2 P) ∨ P = Al (p1 P)
def Dj (P : 𝔐.N) : Prop := P = Or' (p1 P) (p2 P) ∨ P = Ex' (p1 P)
section
variable {F : (Fin n → 𝔐.N) → 𝔐.N}
theorem sig_cj (h : Fn F) : Sig0 𝔐 fun v => Cj (F v) := by unfold Cj; gdd
theorem sig_dj (h : Fn F) : Sig0 𝔐 fun v => Dj (F v) := by unfold Dj; gdd
end
section
variable {A B F P n : 𝔐.N}
@[simp] theorem sub_An : Sub (An A B) n = open Classical in if n = 0 then A else B := by simp [Sub]
@[simp] theorem sub_Or : Sub (Or' A B) n = open Classical in if n = 0 then A else B := by simp [Sub]
@[simp] theorem sub_Al : Sub (Al F) n = num n 0 F := by simp [Sub]
@[simp] theorem sub_Ex : Sub (Ex' F) n = num n 0 F := by simp [Sub]
theorem cj_dj (h : Cj P) : ¬ Dj P := by rcases h with h | h <;> (rw [h]; simp [Dj])
theorem Cj.ng (h : Cj P) : Dj (ng P) := by rcases h with h | h <;> (rw [h]; simp [Dj])
theorem Dj.ng (h : Dj P) : Cj (ng P) := by rcases h with h | h <;> (rw [h]; simp [Cj])
theorem cj_ntru (h : Cj P ∨ Dj P) : ¬ Tru P := by rcases h with (h | h) | h | h <;> (rw [h]; simp [Tru])
theorem cj_nfls (h : Cj P ∨ Dj P) : ¬ Fls P := by rcases h with (h | h) | h | h <;> (rw [h]; exact nfls_hd (hd_nd _ _ _) (by norm_num))
/-- The part of the negation is the negation of the part. -/
theorem sub_ng (h : Cj P ∨ Dj P) (n : 𝔐.N) : Sub (ng P) n = ng (Sub P n) := by
  rcases h with (h | h) | h | h <;> rw [h]
  · rw [ng_An, sub_Or, sub_An]; split_ifs <;> rfl
  · rw [ng_Al, sub_Ex, sub_Al, num_ng]
  · rw [ng_Or, sub_An, sub_Or]; split_ifs <;> rfl
  · rw [ng_Ex, sub_Al, sub_Ex, num_ng]
/-- The parts have a smaller rank. -/
theorem rk_sub (h : Cj P ∨ Dj P) (n : 𝔐.N) : rk (Sub P n) < rk P := by
  have l {x y z : 𝔐.N} (h : z = x ∨ z = y) : z < max x y + 1 := (lt_succ_le _ _).mpr (h.elim (fun h => h ▸ le_max_left _ _) fun h => h ▸ le_max_right _ _)
  rcases h with (h | h) | h | h <;> rw [h]
  · rw [sub_An, rk_An]; split_ifs; exacts [l (.inl rfl), l (.inr rfl)]
  · rw [sub_Al, rk_Al, rk_num]; exact lt_succ_self _
  · rw [sub_Or, rk_Or]; split_ifs; exacts [l (.inl rfl), l (.inr rfl)]
  · rw [sub_Ex, rk_Ex, rk_num]; exact lt_succ_self _
end

/-! ### A true literal of an axiom -/

section
variable {j s t u v ρ : 𝔐.N}
/-- **Each closed axiom has a true literal**, in every model of RCA₀. -/
theorem ax_true (h : Der (dAx j s t u v)) : ∃ Y, Mem Y (axl j s t u v) ∧ Tru (ev ρ Y) := by
  obtain ⟨hj, hs, ht, hu, hv⟩ := der_ax.mp h
  obtain ⟨a, ha⟩ := ev_tm (ρ := ρ) hs
  obtain ⟨b, hb⟩ := ev_tm (ρ := ρ) ht
  obtain ⟨c, hc⟩ := ev_tm (ρ := ρ) hu
  obtain ⟨d, hd⟩ := ev_tm (ρ := ρ) hv
  have hS {t v : 𝔐.N} (h : ev ρ t = cst v) := ev_Sc h
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [axl, L_inj] <;> norm_num
  · simp only [ha, hb, tru_Eq, tru_Ne]; exact em _
  · simp only [ha, tru_Eq]
  · simp only [ha, hb, hc, tru_Eq, tru_Ne]
    by_cases e : a = b
    · by_cases f : a = c
      · exact .inr (.inr (e.symm.trans f))
      · exact .inr (.inl f)
    · exact .inl e
  · simp only [ha, hb, ev_Sc ha, ev_Sc hb, tru_Eq, tru_Ne]
    by_cases e : a = b; exacts [.inr (by rw [e]), .inl e]
  · simp only [ha, hb, hc, hd, ev_Ad ha hc, ev_Ad hb hd, tru_Eq, tru_Ne]
    by_cases e : a = b
    · by_cases f : c = d
      · exact .inr (.inr (by rw [e, f]))
      · exact .inr (.inl f)
    · exact .inl e
  · simp only [ha, hb, hc, hd, ev_Mu ha hc, ev_Mu hb hd, tru_Eq, tru_Ne]
    by_cases e : a = b
    · by_cases f : c = d
      · exact .inr (.inr (by rw [e, f]))
      · exact .inr (.inl f)
    · exact .inl e
  · rw [ev_Sc ha, tru_Ne]; exact succ_ne_zero _
  · rw [ev_Sc ha, ev_Sc hb, ha, hb, tru_Ne, tru_Eq]
    by_cases e : a = b; exacts [.inr e, .inl fun f => e (succ_inj _ _ f)]
  · rw [ev_Ad hb (ev_cst ρ 0), hb, tru_Eq, _root_.add_zero]
  · rw [ev_Ad hb (ev_Sc hc), ev_Sc (ev_Ad hb hc), tru_Eq, add_assoc]
  · rw [ev_Mu hb (ev_cst ρ 0), tru_Eq, MulZeroClass.mul_zero]
  · rw [ev_Mu hb (ev_Sc hc), ev_Ad (ev_Mu hb hc) hb, tru_Eq, mul_add, mul_one]
theorem ax_short (j s t u v : 𝔐.N) : tl (tl (tl (axl j s t u v))) = 0 := by
  have z : tl (0 : 𝔐.N) = 0 := le_antisymm (tl_le _) zero_le
  have k {c : Prop} [Decidable c] {a b : 𝔐.N} (ha : tl (tl (tl a)) = 0) (hb : tl (tl (tl b)) = 0) : tl (tl (tl (if c then a else b))) = 0 := by by_cases h : c; exacts [by rwa [if_pos h], by rwa [if_neg h]]
  unfold axl
  iterate 12 refine k (by simp only [tl_cons, z]) ?_
  simp only [z]
end
open Classical in
/-- The first true literal among the values of the first three entries of l. -/
noncomputable def ftl (ρ l : 𝔐.N) : 𝔐.N := if Tru (ev ρ (hd l)) then ev ρ (hd l) else if Tru (ev ρ (hd (tl l))) then ev ρ (hd (tl l)) else ev ρ (hd (tl (tl l)))
open Classical in
theorem fn_ftl : Fn fun v : Fin 2 → 𝔐.N => ftl (v 0) (v 1) := by unfold ftl; gdd [sig_tru, fn_ev.app2]
/-- The list 0 has no true entry. -/
theorem tru_ne {ρ l : 𝔐.N} (h : Tru (ev ρ (hd l))) : l ≠ 0 := by
  rintro rfl
  rw [le_antisymm (hd_le (0 : 𝔐.N)) zero_le, ev_zero] at h
  rcases h with h | h <;> exact nd_ne _ _ _ h.1.symm
theorem ftl_spec {ρ l : 𝔐.N} (h : ∃ Y, Mem Y l ∧ Tru (ev ρ Y)) (s : tl (tl (tl l)) = 0) : Tru (ftl ρ l) ∧ ∃ Y, Mem Y l ∧ ftl ρ l = ev ρ Y := by
  obtain ⟨Y, m, y⟩ := h
  unfold ftl
  obtain ⟨l0, m⟩ := mem_iff.mp m
  split_ifs with h1 h2
  · exact ⟨h1, _, mem_iff.mpr ⟨l0, .inl rfl⟩, rfl⟩
  · exact ⟨h2, _, mem_iff.mpr ⟨l0, .inr (mem_iff.mpr ⟨tru_ne h2, .inl rfl⟩)⟩, rfl⟩
  · have m := m.resolve_left fun e => h1 (e ▸ y)
    obtain ⟨l1, m⟩ := mem_iff.mp m
    have m := m.resolve_left fun e => h2 (e ▸ y)
    obtain ⟨l2, m⟩ := mem_iff.mp m
    have m := m.resolve_right (by rw [s]; exact mem_nil)
    exact ⟨m ▸ y, _, mem_iff.mpr ⟨l0, .inr (mem_iff.mpr ⟨l1, .inr (mem_iff.mpr ⟨l2, .inl rfl⟩)⟩)⟩, rfl⟩

/-! ### The last rule -/

/-- Three numbers as one. -/
def tri (k P w : 𝔐.N) : 𝔐.N := pair k (pair P w)
/-- The formula of the last rule with the data h is C, and the rule is no cut and no repetition. -/
def Hit (h C : 𝔐.N) : Prop := (fst h = L 0 ∨ fst h = L 1 ∨ fst h = L 2) ∧ fst (snd h) = C
theorem sig_hit {F G : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn F) (k : Fn G) : Sig0 𝔐 fun v => Hit (F v) (G v) := by unfold Hit; gdd
open Classical in
/-- The last rule at a leaf. -/
noncomputable def hdL (d ρ : 𝔐.N) : 𝔐.N :=
  if hd d = L 0 then tri (L 0) (ftl ρ (need d)) 0 else if hd d = L 1 then tri (L 2) (ev ρ (Or' (q2 d) (q3 d))) (q1 d) else if hd d = L 2 then tri (L 1) (ev ρ (An (q1 d) (q2 d))) 0
  else if hd d = L 3 then tri (L 2) (ev ρ (Ex' (q1 d))) (p1 (ev ρ (q2 d))) else if hd d = L 4 then tri (L 1) (ev ρ (Al (q1 d))) 0 else tri (L 3) 0 0
theorem fn_hdL : Fn fun v : Fin 2 → 𝔐.N => hdL (v 0) (v 1) := by unfold hdL tri; ddd [fn_ftl.app2, fn_need.app1, fn_ev.app2]
open Classical in
noncomputable def hdrT (H : 𝔐.N → 𝔐.N) (x : 𝔐.N) : 𝔐.N :=
  if hd x = L 0 then hdL (q4 x) (q5 x) else if hd x = L 1 then (if fst (H (q4 x)) = L 4 then tri (L 3) 0 0 else H (q4 x))
  else if Hit (H (q4 x)) (q1 x) then (if fst (H (q4 x)) = L 0 then tri (L 3) 0 0 else if Hit (H (q5 x)) (ng (q1 x)) then
    tri (L 4) (Sub (q1 x) (if fst (H (q4 x)) = L 2 then snd (snd (H (q4 x))) else snd (snd (H (q5 x))))) 0 else H (q5 x)) else H (q4 x)
open Classical in
theorem hdr_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ x, x ≠ 0 → F x = hdrT F x := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => hdrT (fun y => ent s y) x) (by unfold hdrT tri; ddd [sig_hit, fn_Sub.app2, fn_hdL.app2, fn_ng.app1])
  refine ⟨F, hF, fun x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e x
  rw [h]; unfold hdrT; beta_reduce; rw [val _ (q4_lt x0), val _ (q5_lt x0)]
/-- The last rule of T: kind, formula, witness. -/
noncomputable def hdr (T : 𝔐.N) : 𝔐.N := hdr_ex.choose T
theorem fn_hdr : Fn fun v : Fin 1 → 𝔐.N => hdr (v 0) := hdr_ex.choose_spec.1
/-- **The kind of the last rule**; its formula; its witness. -/
noncomputable def kd (T : 𝔐.N) : 𝔐.N := fst (hdr T)
noncomputable def pr (T : 𝔐.N) : 𝔐.N := fst (snd (hdr T))
noncomputable def wt (T : 𝔐.N) : 𝔐.N := snd (snd (hdr T))
theorem fn_kd : Fn fun v : Fin 1 → 𝔐.N => kd (v 0) := (fn_hdr.app1 (.var 0)).fst
theorem fn_pr : Fn fun v : Fin 1 → 𝔐.N => pr (v 0) := (fn_hdr.app1 (.var 0)).snd.fst
theorem fn_wt : Fn fun v : Fin 1 → 𝔐.N => wt (v 0) := (fn_hdr.app1 (.var 0)).snd.snd
open Classical in
/-- The witness for a cut with both formulas principal. -/
noncomputable def wit (T U : 𝔐.N) : 𝔐.N := if kd T = L 2 then wt T else wt U
theorem fn_wit : Fn fun v : Fin 2 → 𝔐.N => wit (v 0) (v 1) := by unfold wit; gdd [fn_kd.app1, fn_wt.app1]
section
variable {d ρ T U C : 𝔐.N}
theorem hdr_L : hdr (sL d ρ) = hdL d ρ := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp
open Classical in
theorem hdr_R : hdr (sR T) = if kd T = L 4 then tri (L 3) 0 0 else hdr T := by rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp [kd, hdr]
open Classical in
theorem hdr_K : hdr (sK C T U) = if Hit (hdr T) C then (if kd T = L 0 then tri (L 3) 0 0 else if Hit (hdr U) (ng C) then tri (L 4) (Sub C (wit T U)) 0 else hdr U) else hdr T := by
  rw [hdr, hdr_ex.choose_spec.2 _ (dn_ne _ _ _ _ _ _), hdrT]; simp only [hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl
theorem hdr_tri {k P w : 𝔐.N} (h : hdr T = tri k P w) : kd T = k ∧ pr T = P ∧ wt T = w := by simp [kd, pr, wt, h, tri]
theorem hdr_same (h : hdr T = hdr U) : kd T = kd U ∧ pr T = pr U ∧ wt T = wt U := by simp [kd, pr, wt, h]
end

/-! ### The premises -/

/-- Recursion on T with a second argument that may be exchanged for any number up to B m T. -/
theorem rec_call {H : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N} {B : 𝔐.N → 𝔐.N → 𝔐.N} (hH : Fn fun v : Fin 3 → 𝔐.N => H (v 0) (v 1) (v 2)) (hB : Fn fun v : Fin 2 → 𝔐.N => B (v 0) (v 1)) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ m T, ∃ s, F m T = H m T s ∧ ∀ m' T', m' ≤ B m T → T' < T → ent s (pair m' T') = F m' T' := by
  have hμ : Fn fun v : Fin 1 → 𝔐.N => snd (v 0) := by rdd
  obtain ⟨F, hF, e⟩ := rec_size (𝔐 := 𝔐) (μ := snd) (b := fun p => pair (B (fst p) (snd p)) (snd p)) (h := fun p s => H (fst p) (snd p) s) hμ (by rdd [hB.app2]) (by rdd [hH.app3])
  refine ⟨fun m T => F (pair m T), by rdd [hF.app1], fun m T => ⟨low snd (fun p => pair (B (fst p) (snd p)) (snd p)) F (pair m T), ?_, fun m' T' l l' => ?_⟩⟩
  · beta_reduce; conv_lhs => rw [e, fst_pair, snd_pair]
  · refine ent_low hμ hF ?_ ?_
    · rw [fst_pair, snd_pair]; exact pair_lt (add_lt_add_of_le_of_lt l l')
    · rw [snd_pair, snd_pair]; exact l'

open Classical in
theorem chn_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ p n, F p n = if n = 0 then sL (q4 (fst p)) (snd p) else
    sK (num (pd n) 0 (ev (snd p) (q1 (fst p)))) (F p (pd n)) (sL (q5 (fst p)) (upd (snd p) (q2 (fst p)) (pd n))) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun p n s => if n = 0 then sL (q4 (fst p)) (snd p) else
    sK (num (pd n) 0 (ev (snd p) (q1 (fst p)))) (ent s (pair p (pd n))) (sL (q5 (fst p)) (upd (snd p) (q2 (fst p)) (pd n)))) (by unfold upd; ddd [fn_num.app3, fn_ev.app2])
  refine ⟨F, hF, fun p n => ?_⟩
  obtain ⟨s, h, val⟩ := e p n
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ _ (add_lt_add_right (pd_lt h) p)]
/-- **The n cuts from A(0) to A(n)**, for the induction d. -/
noncomputable def chn (d ρ n : 𝔐.N) : 𝔐.N := chn_ex.choose (pair d ρ) n
theorem fn_chn : Fn fun v : Fin 3 → 𝔐.N => chn (v 0) (v 1) (v 2) := Fn.app2 (F := chn_ex.choose) chn_ex.choose_spec.1 (by rdd) (.var 2)
theorem chn_zero (d ρ : 𝔐.N) : chn d ρ 0 = sL (q4 d) ρ := by rw [chn, chn_ex.choose_spec.2, if_pos rfl, fst_pair, snd_pair]
theorem chn_succ (d ρ n : 𝔐.N) : chn d ρ (n + 1) = sK (num n 0 (ev ρ (q1 d))) (chn d ρ n) (sL (q5 d) (upd ρ (q2 d) n)) := by
  rw [chn, chn_ex.choose_spec.2, if_neg (succ_ne_zero _), pd_succ, fst_pair, snd_pair]; rfl

open Classical in
/-- The premise number m at a leaf. -/
noncomputable def chL (m d ρ : 𝔐.N) : 𝔐.N :=
  if hd d = L 2 then (if m = 0 then sL (q4 d) ρ else sL (q5 d) ρ) else if hd d = L 4 then sL (q4 d) (upd ρ (q2 d) m) else if hd d = L 5 then chn d ρ (p1 (ev ρ (q3 d)))
  else if hd d = L 6 then sK (ev ρ (q1 d)) (sL (q4 d) ρ) (sL (q5 d) ρ) else sL (q4 d) ρ
theorem fn_chL : Fn fun v : Fin 3 → 𝔐.N => chL (v 0) (v 1) (v 2) := by unfold chL upd; ddd [fn_ev.app2, fn_chn.app3]
open Classical in
noncomputable def chT (H : 𝔐.N → 𝔐.N → 𝔐.N) (m x : 𝔐.N) : 𝔐.N :=
  if hd x = L 0 then chL m (q4 x) (q5 x) else if hd x = L 1 then (if kd (q4 x) = L 4 then sK (pr (q4 x)) (sR (H 0 (q4 x))) (sR (H 1 (q4 x))) else sR (H m (q4 x)))
  else if Hit (hdr (q4 x)) (q1 x) then (if kd (q4 x) = L 0 then q5 x else if Hit (hdr (q5 x)) (ng (q1 x)) then
    (if m = 0 then sK (q1 x) (H (wit (q4 x) (q5 x)) (q4 x)) (q5 x) else sK (q1 x) (q4 x) (H (wit (q4 x) (q5 x)) (q5 x))) else sK (q1 x) (q4 x) (H m (q5 x))) else sK (q1 x) (H m (q4 x)) (q5 x)
open Classical in
theorem ch_ex : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ m x, x ≠ 0 → F m x = chT F m x := by
  obtain ⟨F, hF, e⟩ := rec_call (𝔐 := 𝔐) (H := fun m x s => chT (fun m y => ent s (pair m y)) m x) (B := fun m x => m + 1 + wit (q4 x) (q5 x))
    (by unfold chT; ddd [sig_hit, fn_chL.app3, fn_hdr.app1, fn_kd.app1, fn_pr.app1, fn_wit.app2, fn_ng.app1]) (by ddd [fn_wit.app2])
  refine ⟨F, hF, fun m x x0 => ?_⟩
  obtain ⟨s, h, val⟩ := e m x
  have a : m ≤ m + 1 + wit (q4 x) (q5 x) := by rw [add_assoc]; exact le_self_add
  have b : 1 ≤ m + 1 + wit (q4 x) (q5 x) := by rw [add_assoc, add_left_comm]; exact le_self_add
  rw [h]; unfold chT; beta_reduce
  rw [val _ _ a (q4_lt x0), val _ _ a (q5_lt x0), val _ _ zero_le (q4_lt x0), val _ _ b (q4_lt x0), val _ _ le_add_self (q4_lt x0), val _ _ le_add_self (q5_lt x0)]
/-- **The premise number m of T.** -/
noncomputable def ch (m T : 𝔐.N) : 𝔐.N := ch_ex.choose m T
theorem fn_ch : Fn fun v : Fin 2 → 𝔐.N => ch (v 0) (v 1) := ch_ex.choose_spec.1
section
variable {d ρ T U C m : 𝔐.N}
theorem ch_L : ch m (sL d ρ) = chL m d ρ := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp
open Classical in
theorem ch_R : ch m (sR T) = if kd T = L 4 then sK (pr T) (sR (ch 0 T)) (sR (ch 1 T)) else sR (ch m T) := by rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp [ch]
open Classical in
theorem ch_K : ch m (sK C T U) = if Hit (hdr T) C then (if kd T = L 0 then U else if Hit (hdr U) (ng C) then
    (if m = 0 then sK C (ch (wit T U) T) U else sK C T (ch (wit T U) U)) else sK C T (ch m U)) else sK C (ch m T) U := by
  rw [ch, ch_ex.choose_spec.2 _ _ (dn_ne _ _ _ _ _ _), chT]; simp only [hd_dn, L_inj, q1_dn, q4_dn, q5_dn]; norm_num; rfl
end
/-! ### The step -/

/-- The formula that the last rule of T adds to the premise number m. -/
noncomputable def Adf (m T : 𝔐.N) : 𝔐.N := open Classical in if kd T = L 1 then Sub (pr T) m else if kd T = L 2 then Sub (pr T) (wt T) else if m = 0 then pr T else ng (pr T)
theorem fn_Adf : Fn fun v : Fin 2 → 𝔐.N => Adf (v 0) (v 1) := by unfold Adf; gdd [fn_kd.app1, fn_pr.app1, fn_wt.app1, fn_Sub.app2, fn_ng.app1]
/-- What holds of the last rule of T. -/
def StH (T : 𝔐.N) : Prop :=
  (kd T = L 0 ∧ Tru (pr T) ∧ In T (pr T)) ∨ (kd T = L 1 ∧ Cj (pr T) ∧ In T (pr T)) ∨ (kd T = L 2 ∧ Dj (pr T) ∧ In T (pr T)) ∨ kd T = L 3 ∨ (kd T = L 4 ∧ rk (pr T) < tg T)
/-- What holds of the premise e = `ch m T`, for a formula X. -/
def StC (T m X e : 𝔐.N) : Prop := Gd e ∧ nLt (tO e) (tO T) ∧ tg e ≤ tg T ∧ (In e X → In T X ∨ (¬ kd T = L 3 ∧ X = Adf m T))
theorem sig_StH : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => StH (v 0) := by unfold StH; gdd [fn_kd.app1, fn_pr.app1, sig_tru, sig_cj, sig_dj, sig_in.ap2, fn_rk.app1, fn_tg.app1]
theorem sig_StC {a b c d : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) : Sig0 𝔐 fun v => StC (a v) (b v) (c v) (d v) := by
  unfold StC; gdd [sig_gd.ap1, sig_nLt.ap2, fn_tO.app1, fn_tg.app1, sig_in.ap2, fn_kd.app1, fn_Adf.app2]

/-- From the end sequent of a premise of d to that of d. -/
theorem in_leaf {d e ρ σ X Z : 𝔐.N} (h : ∀ Y, Mem Y (need e) → Mem Y (need d) ∧ ev σ Y = ev ρ Y ∨ ev σ Y = Z) (k : In (sL e σ) X) : In (sL d ρ) X ∨ X = Z := by
  obtain ⟨f, Y, m, rfl⟩ := in_L.mp k
  rcases h Y m with ⟨a, b⟩ | a
  · exact .inl (in_L.mpr ⟨f, Y, a, b⟩)
  · exact .inr a
theorem in_prin {d ρ Y : 𝔐.N} (m : Mem Y (need d)) (h : Cj (ev ρ Y) ∨ Dj (ev ρ Y)) : In (sL d ρ) (ev ρ Y) := in_L.mpr ⟨cj_nfls h, Y, m, rfl⟩

/-- **The cuts for an induction.** -/
theorem chn_spec {A a t d e ρ X : 𝔐.N} (h : Der (dInd A a t d e)) (n : 𝔐.N) : Gd (chn (dInd A a t d e) ρ n) ∧ nLt (tO (chn (dInd A a t d e) ρ n)) (dO (dInd A a t d e)) ∧ tg (chn (dInd A a t d e) ρ n) ≤ dg (dInd A a t d e) ∧
    (In (chn (dInd A a t d e) ρ n) X → In (sL (dInd A a t d e) ρ) X ∨ X = num n 0 (ev ρ A)) := by
  obtain ⟨-, -, hd, he, hA, fr⟩ := der_ind.mp h
  have o1 := nf_dO d hd
  have o2 := nf_dO e he
  have w := lt_w o1.1 o2.1
  refine strong1 (R := fun n => Gd (chn (dInd A a t d e) ρ n) ∧ nLt (tO (chn (dInd A a t d e) ρ n)) (dO (dInd A a t d e)) ∧ tg (chn (dInd A a t d e) ρ n) ≤ dg (dInd A a t d e) ∧
    (In (chn (dInd A a t d e) ρ n) X → In (sL (dInd A a t d e) ρ) X ∨ X = num n 0 (ev ρ A)))
    (by gdd [sig_gd.ap1, sig_nLt.ap2, fn_tO.app1, fn_tg.app1, sig_in.ap2, fn_chn.app3, fn_num.app3]) (fun n ih => ?_) n
  rcases zero_or_succ n with rfl | ⟨n, rfl⟩
  · rw [chn_zero, q4_dn, gd_L, tO_L, tg_L, dO_ind, dg_ind]
    refine ⟨hd, w.1, (le_max_left _ _).trans (le_max_left _ _), fun k => ?_⟩
    refine in_leaf (fun Y m => ?_) k
    by_cases c : Y = ins (cst 0) 0 A
    · exact .inr (by rw [c, ev_ins (ev_cst ρ 0)])
    · exact .inl ⟨need_ind.mpr (.inr (.inl ⟨m, c⟩)), rfl⟩
  · obtain ⟨i1, i2, i3, i4⟩ := ih n (lt_succ_self n)
    rw [chn_succ, gd_K, tO_K, tg_K, in_K, q5_dn, q2_dn, q1_dn, gd_L, tO_L, tg_L, rk_num, rk_ev]
    rw [dO_ind] at i2 ⊢
    rw [dg_ind] at i3 ⊢
    refine ⟨⟨i1, he⟩, ns_w (nf_tO _ i1).1 o2.1 (nf_ns o1.1 o2.1) i2 w.2, max_le (max_le i3 ((le_max_right _ _).trans (le_max_left _ _))) (le_max_right _ _), ?_⟩
    rintro (⟨k, c⟩ | ⟨k, c⟩)
    · exact .inl ((i4 k).resolve_right c)
    · have u : ev (upd ρ a n) (fv a) = cst n := by rw [ev_fv, get_same]
      have q := ev_upd (ρ := ρ) (m := n) A hA
      obtain ⟨f, Y, m, rfl⟩ := in_L.mp k
      by_cases c1 : Y = ng (ins (fv a) 0 A)
      · exact absurd (by rw [c1, ev_ng, ev_ins u, q]) c
      by_cases c2 : Y = ins (Sc (fv a)) 0 A
      · exact .inr (by rw [c2, ev_ins (ev_Sc u), q])
      · exact .inl (in_L.mpr ⟨f, Y, need_ind.mpr (.inr (.inr ⟨m, c1, c2⟩)), ev_upd Y (fr Y m c1 c2)⟩)

/-- **The step at a leaf.** -/
theorem step_L {d : 𝔐.N} (h : Der d) (ρ m X : 𝔐.N) : StH (sL d ρ) ∧ (¬ kd (sL d ρ) = L 0 → StC (sL d ρ) m X (ch m (sL d ρ))) := by
  have H := hdr_L (d := d) (ρ := ρ)
  rw [ch_L]
  rcases der_cases h with ⟨j, s, t, u, v, rfl⟩ | ⟨i, A, B, e, rfl⟩ | ⟨A, B, e, f, rfl⟩ | ⟨A, t, e, rfl⟩ | ⟨A, a, e, rfl⟩ | ⟨A, a, t, e, f, rfl⟩ | ⟨C, e, f, rfl⟩ <;>
    simp only [hdL, chL, hd_dn, L_inj, q1_dn, q2_dn, q3_dn, q4_dn, q5_dn, need_ax] at H ⊢ <;> norm_num at H ⊢ <;> obtain ⟨H1, H2, H3⟩ := hdr_tri H
  · obtain ⟨T1, Y, T2, T3⟩ := ftl_spec (ax_true (ρ := ρ) h) (ax_short j s t u v)
    refine ⟨.inl ⟨H1, H2 ▸ T1, ?_⟩, fun c => absurd H1 c⟩
    rw [H2, T3]; exact in_L.mpr ⟨T3 ▸ T1.nfls, Y, by rw [need_ax]; exact T2, rfl⟩
  · obtain ⟨hi, -, he⟩ := der_or.mp h
    have o := (nf_dO e he).1
    refine ⟨.inr (.inr (.inl ⟨H1, by rw [H2]; simp [Dj], ?_⟩)), fun _ => ⟨gd_L.mpr he, by rw [tO_L, tO_L, dO_or]; exact lt_one' o, by rw [tg_L, tg_L, dg_or], fun k => ?_⟩⟩
    · rw [H2, ← ev_Or]; exact in_prin (need_or.mpr (.inl rfl)) (.inr (by simp [Dj]))
    · refine (in_leaf (Z := Adf m _) (fun Y m => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
      by_cases c : Y = open Classical in if i = 0 then A else B
      · right; rw [Adf, H1, H2, H3, if_neg (by simp), if_pos rfl, sub_Or, c]; split_ifs <;> rfl
      · exact .inl ⟨need_or.mpr (.inr ⟨m, c⟩), rfl⟩
  · obtain ⟨-, he, hf⟩ := der_and.mp h
    have o := nf_dO e he
    have o' := nf_dO f hf
    have l := nf_ns o.1 o'.1
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; simp [Cj], ?_⟩), fun _ => ?_⟩
    · rw [H2, ← ev_An]; exact in_prin (need_and.mpr (.inl rfl)) (.inl (by simp [Cj]))
    · by_cases m0 : m = 0
      · rw [if_pos m0]
        refine ⟨gd_L.mpr he, ?_, by rw [tg_L, tg_L, dg_and]; exact le_max_left _ _, fun k => ?_⟩
        · rw [tO_L, tO_L, dO_and]
          refine nlt_tr o.1 l (nf_ns l nf_one') ?_ (lt_one' l)
          have := ns_r nf_zero o.1 o'.1 o'.2; rwa [ns_zr] at this
        · refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
          by_cases c : Y = A
          · right; rw [Adf, H1, H2, if_pos rfl, sub_An, if_pos m0, c]
          · exact .inl ⟨need_and.mpr (.inr (.inl ⟨n, c⟩)), rfl⟩
      · rw [if_neg m0]
        refine ⟨gd_L.mpr hf, ?_, by rw [tg_L, tg_L, dg_and]; exact le_max_right _ _, fun k => ?_⟩
        · rw [tO_L, tO_L, dO_and]; exact nlt_tr o'.1 l (nf_ns l nf_one') (lt_pos o.1 o'.1 o.2) (lt_one' l)
        · refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
          by_cases c : Y = B
          · right; rw [Adf, H1, H2, if_pos rfl, sub_An, if_neg m0, c]
          · exact .inl ⟨need_and.mpr (.inr (.inr ⟨n, c⟩)), rfl⟩
  · obtain ⟨-, ht, he⟩ := der_ex.mp h
    have o := (nf_dO e he).1
    obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) ht
    refine ⟨.inr (.inr (.inl ⟨H1, by rw [H2]; simp [Dj], ?_⟩)), fun _ => ⟨gd_L.mpr he, by rw [tO_L, tO_L, dO_exi]; exact lt_one' o, by rw [tg_L, tg_L, dg_exi], fun k => ?_⟩⟩
    · rw [H2, ← ev_Ex]; exact in_prin (need_exi.mpr (.inl rfl)) (.inr (by simp [Dj]))
    · refine (in_leaf (Z := Adf m _) (fun Y m => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
      by_cases c : Y = ins t 0 A
      · right; rw [Adf, H1, H2, H3, if_neg (by simp), if_pos rfl, sub_Ex, c, ev_ins hv, hv, p1_cst]
      · exact .inl ⟨need_exi.mpr (.inr ⟨m, c⟩), rfl⟩
  · obtain ⟨-, he, hA, fr⟩ := der_all.mp h
    have o := (nf_dO e he).1
    refine ⟨.inr (.inl ⟨H1, by rw [H2]; simp [Cj], ?_⟩), fun _ => ⟨gd_L.mpr he, by rw [tO_L, tO_L, dO_all]; exact lt_one' o, by rw [tg_L, tg_L, dg_all], fun k => ?_⟩⟩
    · rw [H2, ← ev_Al]; exact in_prin (need_all.mpr (.inl rfl)) (.inl (by simp [Cj]))
    · refine (in_leaf (Z := Adf m _) (fun Y n => ?_) k).imp id fun c => ⟨by rw [H1]; simp, c⟩
      by_cases c : Y = ins (fv a) 0 A
      · right; rw [Adf, H1, H2, if_pos rfl, sub_Al, c, ev_ins (by rw [ev_fv, get_same]), ev_upd A hA]
      · exact .inl ⟨need_all.mpr (.inr ⟨n, c⟩), ev_upd Y (fr Y n c)⟩
  · obtain ⟨v, hv⟩ := ev_tm (ρ := ρ) (der_ind.mp h).2.1
    obtain ⟨c1, c2, c3, c4⟩ := chn_spec (ρ := ρ) (X := X) h v
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ?_⟩
    rw [hv, p1_cst]
    refine ⟨c1, by rw [tO_L]; exact c2, by rw [tg_L]; exact c3, fun k => .inl ?_⟩
    refine (c4 k).elim id fun c => in_L.mpr ⟨in_nfls c1 k, ins t 0 A, need_ind.mpr (.inl rfl), by rw [c, ev_ins hv]⟩
  · obtain ⟨-, he, hf⟩ := der_cut.mp h
    have o := nf_dO e he
    have o' := nf_dO f hf
    refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨gd_L.mpr he, gd_L.mpr hf⟩, ?_, ?_, fun k => .inl ?_⟩⟩
    · rw [tO_K, tO_L, tO_L, tO_L, dO_cut]; exact lt_one' (nf_ns o.1 o'.1)
    · rw [tg_K, tg_L, tg_L, tg_L, dg_cut, rk_ev]
    · rcases in_K.mp k with ⟨k, c⟩ | ⟨k, c⟩
      · refine (in_leaf (Z := ev ρ C) (fun Y m => ?_) k).resolve_right c
        by_cases c : Y = C; exacts [.inr (by rw [c]), .inl ⟨need_cut.mpr (.inl ⟨m, c⟩), rfl⟩]
      · refine (in_leaf (Z := ng (ev ρ C)) (fun Y m => ?_) k).resolve_right c
        by_cases c : Y = ng C; exacts [.inr (by rw [c, ev_ng]), .inl ⟨need_cut.mpr (.inr ⟨m, c⟩), rfl⟩]
/-! ### The step at a tree -/

theorem one_ne' {i j : ℕ} (h : i ≠ j) : (L i : 𝔐.N) ≠ L j := fun e => h (L_inj.mp e)
/-- **The step**: the last rule of T is correct, and its premises are smaller. -/
theorem step (T : 𝔐.N) : ∀ m X, Gd T → StH T ∧ (¬ kd T = L 0 → StC T m X (ch m T)) := by
  refine strong3 (R := fun T m X => Gd T → StH T ∧ (¬ kd T = L 0 → StC T m X (ch m T))) (by gdd [sig_gd.ap1, sig_StH.ap1, fn_kd.app1, fn_ch.app2, sig_StC]) (fun T ih m X h => ?_) T
  rcases gd_cases h with ⟨d, ρ, rfl⟩ | ⟨U, rfl⟩ | ⟨C, T, U, rfl⟩
  · exact step_L (gd_L.mp h) ρ m X
  · have hU := gd_R.mp h
    have i (m X : 𝔐.N) := ih U (lt_R U) m X hU
    have oU := (nf_tO U hU).1
    have H := hdr_R (T := U)
    rw [ch_R]
    by_cases c : kd U = L 4
    · -- a cut becomes a cut on a formula of smaller rank
      rw [if_pos c] at H ⊢
      obtain ⟨H1, -, -⟩ := hdr_tri H
      have nz : ¬ kd U = L 0 := by rw [c]; exact one_ne' (by norm_num)
      have r : rk (pr U) < tg U := by
        rcases (i 0 0).1 with h | h | h | h | h
        exacts [absurd h.1 nz, absurd (c.symm.trans h.1) (one_ne' (by norm_num)), absurd (c.symm.trans h.1) (one_ne' (by norm_num)), absurd (c.symm.trans h) (one_ne' (by norm_num)), h.2]
      obtain ⟨a1, a2, a3, a4⟩ := (i 0 X).2 nz
      obtain ⟨b1, b2, b3, b4⟩ := (i 1 X).2 nz
      have g {x : 𝔐.N} (l : x ≤ tg U) : pd x ≤ pd (tg U) := by
        rcases zero_or_succ x with e | ⟨y, e⟩
        · rw [e, pd_zero]; exact zero_le
        · rcases zero_or_succ (tg U) with e' | ⟨z, e'⟩
          · rw [e, e'] at l; exact absurd (l.antisymm zero_le) (succ_ne_zero _)
          · rw [e, e'] at l ⊢; rw [pd_succ, pd_succ]; exact le_of_add_le_add_right l
      refine ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨gd_K.mpr ⟨gd_R.mpr a1, gd_R.mpr b1⟩, ?_, ?_, fun k => .inl ?_⟩⟩
      · rw [tO_K, tO_R, tO_R, tO_R]
        exact ns_w (nf_w (nf_tO _ a1).1) (nf_w (nf_tO _ b1).1) oU (w_lt (nf_tO _ a1).1 oU a2) (w_lt (nf_tO _ b1).1 oU b2)
      · rw [tg_K, tg_R, tg_R, tg_R]
        refine max_le (max_le (g a3) (g b3)) ?_
        rcases zero_or_succ (tg U) with e | ⟨z, e⟩
        · rw [e] at r; exact absurd r (not_lt_zero _)
        · rw [e] at r ⊢; rw [pd_succ]; exact (lt_succ_le _ _).mp r
      · rw [in_R]
        have f2 : ¬ kd U = L 1 := by rw [c]; exact one_ne' (by norm_num)
        have f3 : ¬ kd U = L 2 := by rw [c]; exact one_ne' (by norm_num)
        rcases in_K.mp k with ⟨k, n⟩ | ⟨k, n⟩
        · exact (a4 (in_R.mp k)).resolve_right fun e => n (by rw [e.2, Adf, if_neg f2, if_neg f3, if_pos rfl])
        · exact (b4 (in_R.mp k)).resolve_right fun e => n (by rw [e.2, Adf, if_neg f2, if_neg f3, if_neg one_ne])
    · rw [if_neg c] at H ⊢
      obtain ⟨H1, H2, H3⟩ := hdr_same H
      have A : Adf m (sR U) = Adf m U := by rw [Adf, Adf, H1, H2, H3]
      refine ⟨?_, fun nz => ?_⟩
      · unfold StH; rw [H1, H2, in_R]
        rcases (i 0 0).1 with h | h | h | h | h
        exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), absurd h.1 c]
      · rw [H1] at nz
        obtain ⟨a1, a2, a3, a4⟩ := (i m X).2 nz
        refine ⟨gd_R.mpr a1, by rw [tO_R, tO_R]; exact w_lt (nf_tO _ a1).1 oU a2, ?_, fun k => ?_⟩
        · rw [tg_R, tg_R]
          rcases zero_or_succ (tg (ch m U)) with e | ⟨y, e⟩
          · rw [e, pd_zero]; exact zero_le
          · rcases zero_or_succ (tg U) with e' | ⟨z, e'⟩
            · rw [e, e'] at a3; exact absurd (a3.antisymm zero_le) (succ_ne_zero _)
            · rw [e, e'] at a3 ⊢; rw [pd_succ, pd_succ]; exact le_of_add_le_add_right a3
        · rw [in_R, H1, A]; exact a4 (in_R.mp k)
  · obtain ⟨hT, hU⟩ := gd_K.mp h
    have i (m X : 𝔐.N) := ih T (lt_K C T U).1 m X hT
    have j (m X : 𝔐.N) := ih U (lt_K C T U).2 m X hU
    have oT := nf_tO T hT
    have oU := nf_tO U hU
    have H := hdr_K (C := C) (T := T) (U := U)
    -- the premises, for a premise e of T and for a premise e of U
    have left {m m' e : 𝔐.N} (a : StC T m X e) (R : In T X ∨ (¬ kd T = L 3 ∧ X = Adf m T) → X ≠ C → In (sK C T U) X ∨ (¬ kd (sK C T U) = L 3 ∧ X = Adf m' (sK C T U))) :
        StC (sK C T U) m' X (sK C e U) := by
      obtain ⟨a1, a2, a3, a4⟩ := a
      refine ⟨gd_K.mpr ⟨a1, hU⟩, by rw [tO_K, tO_K]; exact ns_l (nf_tO _ a1).1 oU.1 oT.1 a2, by rw [tg_K, tg_K]; exact max_le_max (max_le_max a3 le_rfl) le_rfl, fun k => ?_⟩
      rcases in_K.mp k with ⟨k, n⟩ | k
      exacts [R (a4 k) n, .inl (in_K.mpr (.inr k))]
    have right {m m' e : 𝔐.N} (a : StC U m X e) (R : In U X ∨ (¬ kd U = L 3 ∧ X = Adf m U) → X ≠ ng C → In (sK C T U) X ∨ (¬ kd (sK C T U) = L 3 ∧ X = Adf m' (sK C T U))) :
        StC (sK C T U) m' X (sK C T e) := by
      obtain ⟨a1, a2, a3, a4⟩ := a
      refine ⟨gd_K.mpr ⟨hT, a1⟩, by rw [tO_K, tO_K]; exact ns_r (nf_tO _ a1).1 oT.1 oU.1 a2, by rw [tg_K, tg_K]; exact max_le_max (max_le_max le_rfl a3) le_rfl, fun k => ?_⟩
      rcases in_K.mp k with k | ⟨k, n⟩
      exacts [.inl (in_K.mpr (.inl k)), R (a4 k) n]
    have gT : tg T ≤ tg (sK C T U) := by rw [tg_K]; exact (le_max_left _ _).trans (le_max_left _ _)
    have gU : tg U ≤ tg (sK C T U) := by rw [tg_K]; exact (le_max_right _ _).trans (le_max_left _ _)
    rw [ch_K]
    by_cases c : Hit (hdr T) C
    · by_cases c0 : kd T = L 0
      · -- C is a true literal
        rw [if_pos c, if_pos c0] at H ⊢
        obtain ⟨H1, -, -⟩ := hdr_tri H
        have t : Tru C := by
          rcases (i 0 0).1 with h | h | h | h | h
          exacts [c.2 ▸ h.2.1, absurd (c0.symm.trans h.1) (one_ne' (by norm_num)), absurd (c0.symm.trans h.1) (one_ne' (by norm_num)), absurd (c0.symm.trans h) (one_ne' (by norm_num)),
            absurd (c0.symm.trans h.1) (one_ne' (by norm_num))]
        exact ⟨.inr (.inr (.inr (.inl H1))), fun _ => ⟨hU, by rw [tO_K]; exact lt_pos oT.1 oU.1 oT.2, gU, fun k => .inl (in_K.mpr (.inr ⟨k, fun e => in_nfls hU k (e ▸ t.ng)⟩))⟩⟩
      · by_cases c' : Hit (hdr U) (ng C)
        · -- both formulas are principal
          rw [if_pos c, if_neg c0, if_pos c'] at H ⊢
          obtain ⟨H1, H2, -⟩ := hdr_tri H
          have nz : ¬ kd (sK C T U) = L 3 := by rw [H1]; exact one_ne' (by norm_num)
          have f1 : ¬ kd (sK C T U) = L 1 := by rw [H1]; exact one_ne' (by norm_num)
          have f2 : ¬ kd (sK C T U) = L 2 := by rw [H1]; exact one_ne' (by norm_num)
          have cT : (kd T = L 1 ∧ Cj C) ∨ (kd T = L 2 ∧ Dj C) := by
            have e : pr T = C := c.2
            rcases (i 0 0).1 with h | h | h | h | h
            · exact absurd h.1 c0
            · exact .inl ⟨h.1, e ▸ h.2.1⟩
            · exact .inr ⟨h.1, e ▸ h.2.1⟩
            · rcases c.1 with g | g | g <;> exact absurd (g.symm.trans h) (one_ne' (by norm_num))
            · rcases c.1 with g | g | g <;> exact absurd (g.symm.trans h.1) (one_ne' (by norm_num))
          have cd : Cj C ∨ Dj C := cT.imp And.right And.right
          have cd' : Cj (ng C) ∨ Dj (ng C) := cd.elim (fun h => .inr h.ng) fun h => .inl h.ng
          have cU : (kd U = L 1 ∧ Cj (ng C)) ∨ (kd U = L 2 ∧ Dj (ng C)) := by
            have e : pr U = ng C := c'.2
            rcases (j 0 0).1 with h | h | h | h | h
            · exact absurd (e ▸ h.2.1) (cj_ntru cd')
            · exact .inl ⟨h.1, e ▸ h.2.1⟩
            · exact .inr ⟨h.1, e ▸ h.2.1⟩
            · rcases c'.1 with g | g | g <;> exact absurd (g.symm.trans h) (one_ne' (by norm_num))
            · rcases c'.1 with g | g | g <;> exact absurd (g.symm.trans h.1) (one_ne' (by norm_num))
          have n12 : (L 1 : 𝔐.N) ≠ L 2 := one_ne' (by norm_num)
          have aT : Adf (wit T U) T = Sub C (wit T U) := by
            have e : pr T = C := c.2
            rcases cT with h | h
            · rw [Adf, if_pos h.1, e]
            · rw [Adf, if_neg (h.1.symm ▸ n12.symm), if_pos h.1, e, wit, if_pos h.1]
          have aU : Adf (wit T U) U = ng (Sub C (wit T U)) := by
            have e : pr U = ng C := c'.2
            rw [← sub_ng cd]
            rcases cU with h | h
            · rw [Adf, if_pos h.1, e]
            · have k1 : ¬ kd T = L 2 := by
                rcases cT with g | g
                · rw [g.1]; exact n12
                · exact absurd h.2 (cj_dj g.2.ng)
              rw [Adf, if_neg (h.1.symm ▸ n12.symm), if_pos h.1, e, wit, if_neg k1]
          refine ⟨.inr (.inr (.inr (.inr ⟨H1, ?_⟩))), fun _ => ?_⟩
          · rw [H2, tg_K]; exact (rk_sub cd _).trans_le (le_max_right _ _)
          · by_cases m0 : m = 0
            · rw [if_pos m0]
              refine left ((i _ X).2 c0) fun k n => k.imp (fun k => in_K.mpr (.inl ⟨k, n⟩)) fun k => ⟨nz, ?_⟩
              rw [k.2, aT, Adf, if_neg f1, if_neg f2, if_pos m0, H2]
            · rw [if_neg m0]
              have u0 : ¬ kd U = L 0 := by rcases cU with h | h <;> (rw [h.1]; exact one_ne' (by norm_num))
              refine right ((j _ X).2 u0) fun k n => k.imp (fun k => in_K.mpr (.inr ⟨k, n⟩)) fun k => ⟨nz, ?_⟩
              rw [k.2, aU, Adf, if_neg f1, if_neg f2, if_neg m0, H2]
        · -- the last rule is that of U
          rw [if_pos c, if_neg c0, if_neg c'] at H ⊢
          obtain ⟨H1, H2, H3⟩ := hdr_same H
          have A : Adf m (sK C T U) = Adf m U := by rw [Adf, Adf, H1, H2, H3]
          have n (g : kd U = L 0 ∨ kd U = L 1 ∨ kd U = L 2) : pr U ≠ ng C := fun e => c' ⟨g, e⟩
          refine ⟨?_, fun nz => ?_⟩
          · unfold StH; rw [H1, H2]
            rcases (j 0 0).1 with h | h | h | h | h
            exacts [.inl ⟨h.1, h.2.1, in_K.mpr (.inr ⟨h.2.2, n (.inl h.1)⟩)⟩, .inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inr ⟨h.2.2, n (.inr (.inl h.1))⟩)⟩),
              .inr (.inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inr ⟨h.2.2, n (.inr (.inr h.1))⟩)⟩)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr ⟨h.1, h.2.trans_le gU⟩)))]
          · rw [H1] at nz
            exact right ((j m X).2 nz) fun k n => k.imp (fun k => in_K.mpr (.inr ⟨k, n⟩)) fun k => ⟨H1 ▸ k.1, A ▸ k.2⟩
    · -- the last rule is that of T
      rw [if_neg c] at H ⊢
      obtain ⟨H1, H2, H3⟩ := hdr_same H
      have A : Adf m (sK C T U) = Adf m T := by rw [Adf, Adf, H1, H2, H3]
      have n (g : kd T = L 0 ∨ kd T = L 1 ∨ kd T = L 2) : pr T ≠ C := fun e => c ⟨g, e⟩
      refine ⟨?_, fun nz => ?_⟩
      · unfold StH; rw [H1, H2]
        rcases (i 0 0).1 with h | h | h | h | h
        exacts [.inl ⟨h.1, h.2.1, in_K.mpr (.inl ⟨h.2.2, n (.inl h.1)⟩)⟩, .inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inl ⟨h.2.2, n (.inr (.inl h.1))⟩)⟩),
          .inr (.inr (.inl ⟨h.1, h.2.1, in_K.mpr (.inl ⟨h.2.2, n (.inr (.inr h.1))⟩)⟩)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr ⟨h.1, h.2.trans_le gT⟩)))]
      · rw [H1] at nz
        exact left ((i m X).2 nz) fun k n => k.imp (fun k => in_K.mpr (.inl ⟨k, n⟩)) fun k => ⟨H1 ▸ k.1, A ▸ k.2⟩

/-- **The step for the empty end sequent**: without a formula and with rank bound 0 the last rule is a repetition. -/
theorem step_empty {T : 𝔐.N} (h : Gd T) (e : ∀ X, ¬ In T X) (g : tg T = 0) : Gd (ch 0 T) ∧ (∀ X, ¬ In (ch 0 T) X) ∧ tg (ch 0 T) = 0 ∧ nLt (tO (ch 0 T)) (tO T) := by
  have k : kd T = L 3 := by
    rcases (step T 0 0 h).1 with h | h | h | h | h
    exacts [absurd h.2.2 (e _), absurd h.2.2 (e _), absurd h.2.2 (e _), h, absurd (g ▸ h.2) (not_lt_zero _)]
  have s X := (step T 0 X h).2 (by rw [k]; exact one_ne' (by norm_num))
  exact ⟨(s 0).1, fun X c => ((s X).2.2.2 c).elim (e X) fun c => c.1 k, le_antisymm (g ▸ (s 0).2.2.1) zero_le, (s 0).2.1⟩

/-! ### No derivation of the empty sequent -/

/-- Iteration of a function of the model. -/
theorem iter_ex {G : 𝔐.N → 𝔐.N} (hG : Fn fun v : Fin 1 → 𝔐.N => G (v 0)) (a : 𝔐.N) : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ F 0 = a ∧ ∀ n, F (n + 1) = G (F n) := by
  classical
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun x s => if x = 0 then a else G (ent s (pd x))) (by gdd [hG.app1])
  refine ⟨F, hF, ?_, fun n => ?_⟩
  · obtain ⟨s, h, -⟩ := e 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, val⟩ := e (n + 1); rw [h, if_neg (succ_ne_zero _), pd_succ, val _ (lt_succ_self _)]
/-- **If no sequence of notations below ε₀ descends, then no derivation of PAT has the empty end sequent**, in every model of RCA₀. -/
theorem pat_of_eps (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n)) : ¬ ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  -- lower the rank bound to 0
  obtain ⟨R, hR, R0, Rs⟩ := iter_ex (𝔐 := 𝔐) (G := sR) (by ddd) (sL d 0)
  have r (n X : 𝔐.N) : Gd (R n) ∧ ¬ In (R n) X ∧ (n ≤ dg d → tg (R n) + n = dg d) := by
    refine strong1 (R := fun n => Gd (R n) ∧ ¬ In (R n) X ∧ (n ≤ dg d → tg (R n) + n = dg d)) (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, hR.app1]) (fun n ih => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [R0]; exact ⟨gd_L.mpr hd, fun k => by obtain ⟨-, Y, m, -⟩ := in_L.mp k; rw [h0] at m; exact mem_nil m, fun _ => by rw [tg_L, _root_.add_zero]⟩
    · obtain ⟨a, b, c⟩ := ih n (lt_succ_self n)
      rw [Rs]
      refine ⟨gd_R.mpr a, fun k => b (in_R.mp k), fun l => ?_⟩
      have c := c ((lt_succ_self n).le.trans l)
      rcases zero_or_succ (tg (R n)) with e | ⟨z, e⟩
      · rw [e, _root_.zero_add] at c; exact absurd ((lt_succ_self n).trans_le (l.trans c.symm.le)) (lt_irrefl _)
      · rw [tg_R, e, pd_succ, ← c, e, add_assoc, add_comm 1 n]
  have g0 : tg (R (dg d)) = 0 := by
    have := (r (dg d) 0).2.2 le_rfl
    exact add_right_cancel (this.trans (_root_.zero_add _).symm)
  -- the sequence of the reductions
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := ch 0) (fn_ch.app2 (.const 0) (.var 0)) (R (dg d))
  have p (n : 𝔐.N) : ∀ X, Gd (F n) ∧ ¬ In (F n) X ∧ tg (F n) = 0 := by
    refine strong2 (R := fun n X => Gd (F n) ∧ ¬ In (F n) X ∧ tg (F n) = 0) (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, hF.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0]; exact ⟨(r _ X).1, (r _ X).2.1, g0⟩
    · have i := ih n (lt_succ_self n)
      obtain ⟨a, b, c, -⟩ := step_empty (i 0).1 (fun X => (i X).2.1) (i 0).2.2
      rw [Fs]; exact ⟨a, b X, c⟩
  have f : IsFun (relSet fun n y : 𝔐.N => y = tO (F n)) := ⟨relSet_mem (by rdd [fn_tO.app1, hF.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have v (n : 𝔐.N) : f.val n = tO (F n) := (mem_relSet (R := fun n y : 𝔐.N => y = tO (F n))).mp (f.pair_val n)
  refine w ⟨_, f, fun n => by rw [v]; exact (nf_tO _ (p n 0).1).1, fun n => ?_⟩
  rw [v, v, Fs]; exact (step_empty (p n 0).1 (fun X => (p n X).2.1) (p n 0).2.2).2.2.2
end LogicUnity.CrossRepo.WeakBase.Gtz
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.step
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.pat_of_eps
