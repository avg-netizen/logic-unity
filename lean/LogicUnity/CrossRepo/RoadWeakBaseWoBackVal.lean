import LogicUnity.CrossRepo.RoadWeakBaseWoBackName

/-!
# WEAK BASE, from the canonical codes back to Kruskal's theorem, part 3: the values of the names

In every model of RCA₀.
* `mE b`: the value of a box: ⟨0; 0, 0; s⟩ with the values of the names in its places as atoms. `A i W`: the sum of the values of the boxes of W with i free places, for i = 0 with the atom 0 added. `V W`: ⟨0; G(A₂), G(A₁); A₀⟩ if A₃ is empty, and G(A₀) raised by one if not.
* `Nm W`: W and each name in it has at most one box with three free places, and with such a box none with one or two.
* **`V_quo`**: for such names W and t ≠ c in S(W): V(W/t) < V(W), and W/t is such a name. `nm_top`: the quotients of `top` are such names.
* `hp_V`: the values are printable and sorted.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Wob
variable {𝔐 : Model.{u}} [RCA0 𝔐] {a b p q r s t u v w x y z j R W : 𝔐.N}
open RCA0 Ktc Kcn

set_option autoImplicit false

/-! ### Formulas with a condition or a quantifier from outside -/

theorem sig_out {n : ℕ} (P : Prop) : Sig0 𝔐 fun _ : Fin n → 𝔐.N => P := by
  have : Sig0 𝔐 fun _ : Fin n → 𝔐.N => (0 : 𝔐.N) = 0 := Fn.eqF (.const _) (.const _)
  by_cases h : P
  · exact this.of_iff fun _ => iff_of_true h rfl
  · exact this.not.of_iff fun _ => iff_of_false h fun k => k rfl
theorem sig_exO {n : ℕ} {P : ℕ → (Fin n → 𝔐.N) → Prop} (h : ∀ l, Sig0 𝔐 (P l)) (N : ℕ) : Sig0 𝔐 fun v => ∃ l, l < N ∧ P l v := by
  induction N with
  | zero => exact (sig_out False).of_iff fun v => iff_of_false (fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)) id
  | succ N ih => exact (ih.or (h N)).of_iff fun v => ⟨fun ⟨l, k, p⟩ => (Nat.lt_succ_iff_lt_or_eq.mp k).elim (fun k => .inl ⟨l, k, p⟩) fun k => .inr (k ▸ p),
      fun k => k.elim (fun ⟨l, k, p⟩ => ⟨l, Nat.lt_succ_of_lt k, p⟩) fun p => ⟨N, Nat.lt_succ_self N, p⟩⟩
theorem sig_allO {n : ℕ} {P : ℕ → (Fin n → 𝔐.N) → Prop} (h : ∀ l, Sig0 𝔐 (P l)) (N : ℕ) : Sig0 𝔐 fun v => ∀ l, l < N → P l v :=
  (sig_exO (fun l => (h l).not) N).not.of_iff fun v => ⟨fun k ⟨l, a, b⟩ => b (k l a), fun k l a => by by_contra b; exact k ⟨l, a, b⟩⟩

/-! ### The sums and the value -/

open Classical in
/-- The number of free places of a box. -/
noncomputable def fr (b : 𝔐.N) : ℕ := (if t1 b = 0 then 1 else 0) + (if t2 b = 0 then 1 else 0) + (if t3 b = 0 then 1 else 0)
theorem sig_fr (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => fr (v 0) = i := by
  have z1 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => t1 (v 0) = 0 := by tdd
  have z2 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => t2 (v 0) = 0 := by tdd
  have z3 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => t3 (v 0) = 0 := by tdd
  have o (k : ℕ) := sig_out (𝔐 := 𝔐) (n := 1) (k = i)
  refine Sig0.of_iff (z1.and (z2.and ((z3.and (o 3)).or (z3.not.and (o 2)))) |>.or (z1.and (z2.not.and ((z3.and (o 2)).or (z3.not.and (o 1))))) |>.or
    ((z1.not.and (z2.and ((z3.and (o 2)).or (z3.not.and (o 1))))).or (z1.not.and (z2.not.and ((z3.and (o 1)).or (z3.not.and (o 0))))))) fun v => ?_
  by_cases a : t1 (v 0) = 0 <;> by_cases b : t2 (v 0) = 0 <;> by_cases c : t3 (v 0) = 0 <;> simp [fr, a, b, c]
theorem sig_fr' {n i : ℕ} {f : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn f) : Sig0 𝔐 fun v => fr (f v) = i := Sig0.ap1 (P := fun b => fr b = i) (sig_fr i) h
theorem fr_le (b : 𝔐.N) : fr b < 4 := by unfold fr; split_ifs <;> omega

open Classical in
/-- The value of the name in the place a is put into s. -/
noncomputable def ad (g : 𝔐.N → 𝔐.N) (a s : 𝔐.N) : 𝔐.N := if a = 0 then s else ins (at' (g (pd a))) s
/-- The sum of the values of the names in a box. -/
noncomputable def mu (g : 𝔐.N → 𝔐.N) (b : 𝔐.N) : 𝔐.N := ad g (t1 b) (ad g (t2 b) (ad g (t3 b) 0))
/-- The parts of a table of four sums. -/
noncomputable def pr : ℕ → 𝔐.N → 𝔐.N
  | 0, c => fst c
  | 1, c => fst (snd c)
  | 2, c => fst (snd (snd c))
  | _, c => snd (snd (snd c))
theorem fn_pr (i : ℕ) : Fn fun v : Fin 1 → 𝔐.N => pr i (v 0) := by rcases i with _ | _ | _ | i <;> unfold pr <;> rdd
open Classical in
/-- The value from the table. -/
noncomputable def Vt (c : 𝔐.N) : 𝔐.N := if pr 3 c = 0 then mv 0 (gE (pr 2 c)) (gE (pr 1 c)) (pr 0 c) else lfe (gE (pr 0 c))
theorem fn_Vt : Fn fun v : Fin 1 → 𝔐.N => Vt (v 0) := by unfold Vt gE; rdd [Fn.mv, fn_lfe.app1, (fn_pr _).app1]
open Classical in
/-- One more box. -/
noncomputable def upd (g : 𝔐.N → 𝔐.N) (b c : 𝔐.N) (i : ℕ) : 𝔐.N := if fr b = i then ins (at' (gE (mu g b))) (pr i c) else pr i c
open Classical in
theorem tb_ex : ∃ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ ∀ W, T W = if W = 0 then pair (cons (at' 0) 0) (pair 0 (pair 0 0)) else
    pair (upd (fun p => Vt (T p)) (hd W) (T (tl W)) 0) (pair (upd (fun p => Vt (T p)) (hd W) (T (tl W)) 1) (pair (upd (fun p => Vt (T p)) (hd W) (T (tl W)) 2) (upd (fun p => Vt (T p)) (hd W) (T (tl W)) 3))) := by
  obtain ⟨T, hT, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then pair (cons (at' 0) 0) (pair 0 (pair 0 0)) else
    pair (upd (fun p => Vt (ent s p)) (hd W) (ent s (tl W)) 0) (pair (upd (fun p => Vt (ent s p)) (hd W) (ent s (tl W)) 1) (pair (upd (fun p => Vt (ent s p)) (hd W) (ent s (tl W)) 2) (upd (fun p => Vt (ent s p)) (hd W) (ent s (tl W)) 3))))
    (by simp only [upd, mu, ad, at', gE]; tdd [Fn.mv, sig_fr', fn_ins.app2, (fn_pr _).app1, fn_Vt.app1])
  refine ⟨T, hT, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  split_ifs with W0
  · rfl
  have c {a b : 𝔐.N} (l : a ≤ hd W) : ad (fun p => Vt (ent s p)) a b = ad (fun p => Vt (T p)) a b := by
    unfold ad; split_ifs with a0
    · rfl
    · beta_reduce; rw [val _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))]
  have m : mu (fun p => Vt (ent s p)) (hd W) = mu (fun p => Vt (T p)) (hd W) := by rw [mu, c (t1_le _), c (t2_le _), c (t3_le _), mu]
  simp only [upd, m, val _ (tl_lt W0)]
noncomputable def tb (W : 𝔐.N) : 𝔐.N := tb_ex.choose W
theorem fn_tb : Fn fun v : Fin 1 → 𝔐.N => tb (v 0) := tb_ex.choose_spec.1
/-- **The sum of the values of the boxes with i free places.** -/
noncomputable def A (i : ℕ) (W : 𝔐.N) : 𝔐.N := pr i (tb W)
theorem fn_A (i : ℕ) : Fn fun v : Fin 1 → 𝔐.N => A i (v 0) := (fn_pr i).app1 fn_tb
/-- **The value of a name.** -/
noncomputable def V (W : 𝔐.N) : 𝔐.N := Vt (tb W)
theorem fn_V : Fn fun v : Fin 1 → 𝔐.N => V (v 0) := fn_Vt.app1 fn_tb
/-- The value of a box. -/
noncomputable def mE (b : 𝔐.N) : 𝔐.N := gE (mu V b)
open Classical in
theorem V_def (W : 𝔐.N) : V W = if A 3 W = 0 then mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) else lfe (gE (A 0 W)) := rfl
theorem A_nil : A 0 (0 : 𝔐.N) = cons (at' 0) 0 ∧ A 1 (0 : 𝔐.N) = 0 ∧ A 2 (0 : 𝔐.N) = 0 ∧ A 3 (0 : 𝔐.N) = 0 := by
  have : tb (0 : 𝔐.N) = _ := tb_ex.choose_spec.2 0
  rw [if_pos rfl] at this
  simp [A, this, pr]
open Classical in
theorem A_ne (h : W ≠ 0) {i : ℕ} (l : i < 4) : A i W = if fr (hd W) = i then ins (at' (mE (hd W))) (A i (tl W)) else A i (tl W) := by
  have e : tb W = _ := tb_ex.choose_spec.2 W
  rw [if_neg h] at e
  have : A i W = upd V (hd W) (tb (tl W)) i := by
    rw [A, e]; rcases i with _ | _ | _ | _ | i <;> first | omega | (simp only [pr, fst_pair, snd_pair]; rfl)
  rw [this]; rfl
open Classical in
theorem A_cons {i : ℕ} (l : i < 4) : A i (cons b r) = if fr b = i then ins (at' (mE b)) (A i r) else A i r := by rw [A_ne (cons_ne _ _) l, hd_cons, tl_cons]
theorem A0_ne (W : 𝔐.N) : A 0 W ≠ 0 := by
  refine strong1 (R := fun W => A 0 W ≠ 0) (by simp only [ne_eq]; rdd [(fn_A 0).app1]) (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h, A_nil.1]; exact cons_ne _ _
  · rw [A_ne h (by omega)]; split_ifs
    · exact ins_ne _ _
    · exact ih _ (tl_lt h)

/-! ### Atoms below the value -/

theorem cT_lt : cT (at' x) (at' y) = .lt ↔ cE x y = .lt := by rw [cT_at]
theorem gE_ne (s : 𝔐.N) : gE s ≠ 0 := mv_ne _ _ _ _
/-- **⟨0;0,0;s⟩ < u iff the atoms of s are below u**, for the forms of u that occur. -/
theorem gE_bd (h : u ≠ 0) (k : 0 < hd u ∨ hd u = 0 ∧ t1 u ≠ 0) (c : 𝔐.N) : cE (gE c) u = cC c (cons (at' u) 0) := by
  have e : s2 (gE c) u = cC c (cons (at' u) 0) := by rw [s2, S2, show t2 (gE c) = 0 by simp [gE], cE_seed h, sel_lt, ← s3, s3_bd, show t3 (gE c) = c by simp [gE]]
  rw [cE_ne (gE_ne c) h, show hd (gE c) = 0 by simp [gE], show t1 (gE c) = 0 by simp [gE]]
  rcases k with k | ⟨k, l⟩
  · rw [if_pos k, s1, S1, show t1 (gE c) = 0 by simp [gE], cE_seed h, sel_lt]; exact e
  · rw [k, if_neg (lt_irrefl _), if_neg (lt_irrefl _), cE_seed l, sel_lt, e]
theorem V_ne (W : 𝔐.N) : V W ≠ 0 := by rw [V_def]; split_ifs; exacts [mv_ne _ _ _ _, lfe_eq.not.mpr (gE_ne _)]
theorem V_shape (W : 𝔐.N) : 0 < hd (V W) ∨ hd (V W) = 0 ∧ t1 (V W) ≠ 0 := by
  rw [V_def]; split_ifs
  · right; rw [hd_mv, t1_mv]; exact ⟨rfl, gE_ne _⟩
  · left; rw [lfe_ne (gE_ne _), hd_mv]; exact _root_.zero_le.trans_lt (lt_succ_self _)
theorem bd_V (s W : 𝔐.N) : Bd s (V W) ↔ cE (gE s) (V W) = .lt := by rw [gE_bd (V_ne W) (V_shape W), Bd]
/-- A₀ is never ≡ to a single atom, but 0. -/
theorem A0_one (h : u ≠ 0) (W : 𝔐.N) : cC (A 0 W) (cons (at' u) 0) ≠ .eq := by
  refine strong1 (R := fun W => cC (A 0 W) (cons (at' u) 0) ≠ .eq) ((ofn_cC.app2 (fn_A 0) (.const _)).sig .eq).not (fun W ih => ?_) W
  by_cases k : W = 0
  · rw [k, A_nil.1, cC_cons, cT_at, cE_seed h]; simp
  · rw [A_ne k (by omega)]; split_ifs
    · exact ins_ne_one (A0_ne _) _ _
    · exact ih _ (tl_lt k)

/-- With a box with three free places there is only this one, and none with one or two. -/
def Iv (W : 𝔐.N) : Prop := A 3 W ≠ 0 → A 1 W = 0 ∧ A 2 W = 0 ∧ A 3 W = cons (at' (gE 0)) 0
theorem sig_iv : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Iv (v 0) := by unfold Iv; simp only [ne_eq]; rdd [(fn_A _).app1]
/-- **The atoms of the sums of W are below V(W).** -/
theorem bd_A (h : Iv W) {k : ℕ} (l : k < 3) : Bd (A k W) (V W) := by
  have lt {s u : 𝔐.N} (u0 : u ≠ 0) (a : cC (A 0 W) (cons (at' u) 0) ≠ .gt) : Bd (A 0 W) u := by
    have b := A0_one u0 W
    revert a b; unfold Bd; cases cC (A 0 W) (cons (at' u) 0) <;> simp
  by_cases a3 : A 3 W = 0
  · have e : V W = mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) := by rw [V_def, if_pos a3]
    obtain ⟨p1, p2, p3, p4⟩ := parts (V_ne W)
    have q1 : t1 (V W) = gE (A 2 W) := by rw [e, t1_mv]
    have q2 : t2 (V W) = gE (A 1 W) := by rw [e, t2_mv]
    have q3 : t3 (V W) = A 0 W := by rw [e, t3_mv]
    rw [q1] at p1; rw [q2] at p2 p3; rw [q3] at p3 p4
    have h0 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h0 with rfl | rfl | rfl
    · exact lt (s := 0) (V_ne W) p4
    · refine (bd_V _ _).mpr ?_
      have := fun e => A0_ne W (p3 e)
      revert p2 this; cases cE (gE (A 1 W)) (V W) <;> simp
    · exact (bd_V _ _).mpr p1
  · obtain ⟨a1, a2, -⟩ := h a3
    have h0 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h0 with rfl | rfl | rfl
    · refine lt (s := 0) (V_ne W) ?_
      rw [← gE_bd (V_ne W) (V_shape W), V_def, if_neg a3]
      exact (le_lf _).1
    · rw [a1]; exact bd_nil _
    · rw [a2]; exact bd_nil _

/-! ### Names -/

open Classical in
theorem he_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ W, P W ↔ W = 0 ∨
    ((t1 (hd W) ≠ 0 → P (pd (t1 (hd W))) ∧ Iv (pd (t1 (hd W)))) ∧ (t2 (hd W) ≠ 0 → P (pd (t2 (hd W))) ∧ Iv (pd (t2 (hd W)))) ∧ (t3 (hd W) ≠ 0 → P (pd (t3 (hd W))) ∧ Iv (pd (t3 (hd W))))) ∧ P (tl W) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 ∨
    ((¬ t1 (hd W) = 0 → ent s (pd (t1 (hd W))) = 1 ∧ Iv (pd (t1 (hd W)))) ∧ (¬ t2 (hd W) = 0 → ent s (pd (t2 (hd W))) = 1 ∧ Iv (pd (t2 (hd W)))) ∧ (¬ t3 (hd W) = 0 → ent s (pd (t3 (hd W))) = 1 ∧ Iv (pd (t3 (hd W))))) ∧
      ent s (tl W) = 1 then 1 else 0) (by tdd [sig_iv.ap1])
  refine ⟨fun W => F W = 1, by rdd [hF.app1], fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  beta_reduce
  by_cases W0 : W = 0
  · rw [h, if_pos (.inl W0)]; exact iff_of_true rfl (.inl W0)
  have c {a : 𝔐.N} (l : a ≤ hd W) : (a ≠ 0 → F (pd a) = 1 ∧ Iv (pd a)) ↔ (¬ a = 0 → ent s (pd a) = 1 ∧ Iv (pd a)) :=
    forall_congr' fun a0 => by rw [val _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))]
  rw [h, c (t1_le _), c (t2_le _), c (t3_le _), ← val _ (tl_lt W0)]
  split_ifs with k
  · exact iff_of_true rfl k
  · exact iff_of_false one_ne.symm k
/-- The names in the places of W satisfy `Nm`. -/
def He (W : 𝔐.N) : Prop := he_ex.choose W
theorem sig_he : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => He (v 0) := he_ex.choose_spec.1
/-- **The names that occur**: hereditarily with `Iv`. -/
def Nm (W : 𝔐.N) : Prop := He W ∧ Iv W
theorem sig_nm : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Nm (v 0) := sig_he.and sig_iv
/-- A place is free or holds such a name. -/
def Pn (a : 𝔐.N) : Prop := a ≠ 0 → Nm (pd a)
def Hb (b : 𝔐.N) : Prop := Pn (t1 b) ∧ Pn (t2 b) ∧ Pn (t3 b)
theorem he_nil : He (0 : 𝔐.N) := (he_ex.choose_spec.2 0).mpr (.inl rfl)
theorem he_ne (h : W ≠ 0) : He W ↔ Hb (hd W) ∧ He (tl W) := (he_ex.choose_spec.2 W).trans (or_iff_right h)
theorem he_cons : He (cons b r) ↔ Hb b ∧ He r := by rw [he_ne (cons_ne _ _), hd_cons, tl_cons]
theorem nm_nil : Nm (0 : 𝔐.N) := ⟨he_nil, fun h => absurd A_nil.2.2.2 h⟩
theorem pn_zero : Pn (0 : 𝔐.N) := fun h => absurd rfl h
theorem pn_succ : Pn (p + 1) ↔ Nm p := by rw [Pn, pd_succ]; exact ⟨fun h => h (succ_ne_zero _), fun h _ => h⟩
theorem nm_pl (h : Nm W) (k : Pn a) : Nm (pl W a) := by
  by_cases a0 : a = 0
  · rwa [a0, pl_zero]
  · rw [pl_ne a0]; exact k a0

/-! ### New boxes -/

theorem ad_zero (s : 𝔐.N) : ad V 0 s = s := if_pos rfl
theorem ad_ne (h : a ≠ 0) (s : 𝔐.N) : ad V a s = ins (at' (V (pd a))) s := if_neg h
theorem ad_cmp (a s t : 𝔐.N) : cC (ad V a s) (ad V a t) = cC s t := by unfold ad; split_ifs; exacts [rfl, ins_cmp _ _ _]
theorem ad_bd : Bd (ad V a s) u ↔ (a ≠ 0 → cE (V (pd a)) u = .lt) ∧ Bd s u := by
  by_cases a0 : a = 0
  · rw [a0, ad_zero]; simp
  · rw [ad_ne a0, bd_ins, cT_lt]; simp [a0]
theorem ad_lt (h : a ≠ 0) (k : cE (V p) (V (pd a)) = .lt) (s : 𝔐.N) : cC (ad V (p + 1) s) (ad V a s) = .lt := by
  rw [ad_ne h, ad_ne (succ_ne_zero _), pd_succ]; exact ins_lt (cT_lt.mpr k) s
/-- What the new boxes b′ for the old box b satisfy, with a bound u. -/
def New (u b b' : 𝔐.N) : Prop := (fr b' = fr b ∧ cE (mE b') (mE b) = .lt ∨ fr b' < fr b) ∧ Bd (mu V b') u ∧ Hb b'
/-- The hypothesis for the part t of the term, at the places a of names with `Nm`. -/
def Low (W t : 𝔐.N) : Prop := t ≠ cc → ∀ a, Pn a → Q t (pl W a) ≠ 0 → cE (V (qq t (pl W a))) (V (pl W a)) = .lt ∧ Nm (qq t (pl W a))

section
variable (hb : Hb b) (bd : Bd (mu V b) (V W))
include hb bd
theorem new1 (t0 : t1 t ≠ 0) (h : Low W (t1 t)) (m : Q (t1 t) (pl W (t1 b)) ≠ 0) (v : Q (t1 t) (pl W (t1 b)) ≠ 1) : New (V W) b (u1 Q t W b) := by
  have tc := (Q_one t0).not.mp v
  obtain ⟨l, n⟩ := h tc _ hb.1 m
  have e : u1 Q t W b = node (lb b) (qq (t1 t) (pl W (t1 b)) + 1) (t2 b) (t3 b) := by rw [u1, pd_Q t0 tc m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨?_, ?_, ?_⟩
  · by_cases a0 : t1 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mE, cE_gE, mu, t1_node, t2_node, t3_node]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨fun _ => ?_, bd'.2⟩
    by_cases a0 : t1 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨pn_succ.mpr n, hb.2⟩
theorem new2 (t0 : t2 t ≠ 0) (h : Low W (t2 t)) (m : Q (t2 t) (pl W (t2 b)) ≠ 0) (v : Q (t2 t) (pl W (t2 b)) ≠ 1) : New (V W) b (u2 Q t W b) := by
  have tc := (Q_one t0).not.mp v
  obtain ⟨l, n⟩ := h tc _ hb.2.1 m
  have e : u2 Q t W b = node (lb b) (t1 b) (qq (t2 t) (pl W (t2 b)) + 1) (t3 b) := by rw [u2, pd_Q t0 tc m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨?_, ?_, ?_⟩
  · by_cases a0 : t2 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mE, cE_gE, mu, t1_node, t2_node, t3_node, ad_cmp]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨bd'.1, fun _ => ?_, bd'.2.2⟩
    by_cases a0 : t2 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.2.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨hb.1, pn_succ.mpr n, hb.2.2⟩
theorem new3 (t0 : t3 t ≠ 0) (h : Low W (t3 t)) (m : Q (t3 t) (pl W (t3 b)) ≠ 0) (v : Q (t3 t) (pl W (t3 b)) ≠ 1) : New (V W) b (u3 Q t W b) := by
  have tc := (Q_one t0).not.mp v
  obtain ⟨l, n⟩ := h tc _ hb.2.2 m
  have e : u3 Q t W b = node (lb b) (t1 b) (t2 b) (qq (t3 t) (pl W (t3 b)) + 1) := by rw [u3, pd_Q t0 tc m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨?_, ?_, ?_⟩
  · by_cases a0 : t3 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mE, cE_gE, mu, t1_node, t2_node, t3_node, ad_cmp]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨bd'.1, bd'.2.1, fun _ => ?_, bd_nil _⟩
    by_cases a0 : t3 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.2.2.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨hb.1, hb.2.1, pn_succ.mpr n⟩
end

/-- The sums of a list with new boxes in front. -/
theorem A_put (v b' r : 𝔐.N) {k : ℕ} (l : k < 4) : ∃ L, A k (put v b' r) = insL L (A k r) ∧ ∀ x ∈ L, v ≠ 1 ∧ fr b' = k ∧ x = at' (mE b') := by
  unfold put; split_ifs with h
  · exact ⟨[], rfl, by simp⟩
  · rw [A_cons l]; split_ifs with f
    · exact ⟨[at' (mE b')], rfl, by simp [h, f]⟩
    · exact ⟨[], rfl, by simp⟩
theorem he_put (h : v ≠ 1 → Hb b) (k : He r) : He (put v b r) := by
  unfold put; split_ifs with g
  · exact k
  · exact he_cons.mpr ⟨h g, k⟩
/-- **The sums after a box is replaced.** -/
theorem A_nx (n1 : Q (t1 t) (pl W (t1 b)) ≠ 1 → New u b (u1 Q t W b)) (n2 : Q (t2 t) (pl W (t2 b)) ≠ 1 → New u b (u2 Q t W b)) (n3 : Q (t3 t) (pl W (t3 b)) ≠ 1 → New u b (u3 Q t W b))
    (r : 𝔐.N) {k : ℕ} (l : k < 4) : ∃ L, A k (nx Q t W b r) = insL L (A k r) ∧ ∀ x ∈ L, ∃ b', New u b b' ∧ fr b' = k ∧ x = at' (mE b') := by
  obtain ⟨L3, e3, h3⟩ := A_put (Q (t3 t) (pl W (t3 b))) (u3 Q t W b) r l
  obtain ⟨L2, e2, h2⟩ := A_put (Q (t2 t) (pl W (t2 b))) (u2 Q t W b) (put (Q (t3 t) (pl W (t3 b))) (u3 Q t W b) r) l
  obtain ⟨L1, e1, h1⟩ := A_put (Q (t1 t) (pl W (t1 b))) (u1 Q t W b) (put (Q (t2 t) (pl W (t2 b))) (u2 Q t W b) (put (Q (t3 t) (pl W (t3 b))) (u3 Q t W b) r)) l
  refine ⟨L1 ++ (L2 ++ L3), by rw [nx, e1, e2, e3]; simp [insL], fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a, b, c⟩ := h1 x hx; exact ⟨_, n1 a, b, c⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a, b, c⟩ := h2 x hx; exact ⟨_, n2 a, b, c⟩
  · obtain ⟨a, b, c⟩ := h3 x hx; exact ⟨_, n3 a, b, c⟩

/-! ### Lemma B -/

/-- What changes from R to R′, with a bound u: for one l the sum A_l gets smaller, those above stay, and those below keep their atoms below u. -/
def Dn (u R R' : 𝔐.N) : Prop := ∃ l, l < 4 ∧ (∀ k, k < 4 → l < k → A k R' = A k R) ∧ cC (A l R') (A l R) = .lt ∧ (∀ k, k < 4 → k < l → Bd (A k R') u) ∧ He R'
theorem sig_dn {n : ℕ} {f g h : (Fin n → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) (hh : Fn h) : Sig0 𝔐 fun v => Dn (f v) (g v) (h v) := by
  unfold Dn
  refine sig_exO (P := fun l v => (∀ k, k < 4 → l < k → A k (h v) = A k (g v)) ∧ cC (A l (h v)) (A l (g v)) = .lt ∧ (∀ k, k < 4 → k < l → Bd (A k (h v)) (f v)) ∧ He (h v)) (fun l => ?_) 4
  refine .and (sig_allO (fun k => (sig_out _).imp (((fn_A k).app1 hh).eqF ((fn_A k).app1 hg))) 4) (.and ((ofn_cC.app2 ((fn_A l).app1 hh) ((fn_A l).app1 hg)).sig .lt) (.and (sig_allO (fun k => (sig_out _).imp (sig_bd.ap2 ((fn_A k).app1 hh) hf)) 4) (sig_he.ap1 hh)))

theorem Tail.down {F : 𝔐.N → 𝔐.N} (T : Tail F t W) (t0 : t1 t ≠ 0 ∧ t2 t ≠ 0 ∧ t3 t ≠ 0) (L1 : Low W (t1 t)) (L2 : Low W (t2 t)) (L3 : Low W (t3 t))
    (l : R ≤ W) (h : F R ≠ 0) (he : He R) (bd : ∀ k, k < 3 → Bd (A k R) (V W)) : Dn (V W) R (pd (F R)) := by
  revert l h he bd
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → He R → (∀ k, k < 3 → Bd (A k R) (V W)) → Dn (V W) R (pd (F R)))
    (.imp (Fn.leF (.var 0) (.const _)) (.imp (Fn.eqF T.fn (.const _)).not (.imp sig_he (.imp (sig_allO (fun k => sig_bd.ap2 (fn_A k) (.const _)) 3) (sig_dn (.const _) (.var 0) (Fn.pd T.fn)))))) (fun R ih l h he bd => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  obtain ⟨hb, he'⟩ := (he_ne R0).mp he
  have bd' (k : ℕ) (l : k < 3) : Bd (A k (tl R)) (V W) := by
    have := bd k l
    rw [A_ne R0 (by omega)] at this
    split_ifs at this
    · exact (bd_ins.mp this).2
    · exact this
  by_cases g : ht Q t W (hd R)
  · have g' := g
    obtain ⟨g0, g1, g2, g3⟩ := g'
    -- the atoms of the box are below V(W)
    have bm : Bd (mu V (hd R)) (V W) := by
      by_cases f3 : fr (hd R) = 3
      · have : t1 (hd R) = 0 ∧ t2 (hd R) = 0 ∧ t3 (hd R) = 0 := by
          unfold fr at f3; split_ifs at f3 with a b c <;> first | exact ⟨a, b, c⟩ | omega
        rw [mu, this.1, this.2.1, this.2.2, ad_zero, ad_zero, ad_zero]; exact bd_nil _
      · have f := fr_le (hd R)
        have := bd (fr (hd R)) (by omega)
        rw [A_ne R0 f, if_pos rfl] at this
        exact (bd_V _ _).mpr (cT_lt.mp (bd_ins.mp this).1)
    have n1 := new1 (t := t) hb bm t0.1 L1 g1
    have n2 := new2 (t := t) hb bm t0.2.1 L2 g2
    have n3 := new3 (t := t) hb bm t0.2.2 L3 g3
    rw [T.hit R l R0 g, pd_succ]
    refine ⟨fr (hd R), fr_le _, fun k k4 kl => ?_, ?_, fun k k4 kl => ?_, ?_⟩
    · obtain ⟨L, e, hL⟩ := A_nx n1 n2 n3 (tl R) k4
      have : L = [] := by
        rcases L with _ | ⟨x, L⟩
        · rfl
        · obtain ⟨b', ⟨c, -⟩, f, -⟩ := hL x (by simp); omega
      rw [e, this, A_ne R0 k4, if_neg (by omega)]; rfl
    · obtain ⟨L, e, hL⟩ := A_nx n1 n2 n3 (tl R) (fr_le (hd R))
      rw [e, A_ne R0 (fr_le _), if_pos rfl]
      refine insL_lt L _ _ fun x hx => ?_
      obtain ⟨b', ⟨c, -⟩, f, rfl⟩ := hL x hx
      exact cT_lt.mpr (c.resolve_right (by omega)).2
    · obtain ⟨L, e, hL⟩ := A_nx n1 n2 n3 (tl R) k4
      rw [e]
      refine bd_insL L (fun x hx => ?_) (bd' k (by have := fr_le (hd R); omega))
      obtain ⟨b', ⟨-, c, -⟩, -, rfl⟩ := hL x hx
      exact cT_lt.mpr ((bd_V _ _).mp c)
    · exact he_put (fun h => (n1 h).2.2) (he_put (fun h => (n2 h).2.2) (he_put (fun h => (n3 h).2.2) he'))
  · obtain ⟨a, e⟩ := T.miss R l R0 g h
    obtain ⟨m, m4, k1, k2, k3, k4⟩ := ih _ (tl_lt R0) ((tl_le R).trans l) a he' bd'
    rw [e, pd_succ]
    refine ⟨m, m4, fun k k4 kl => ?_, ?_, fun k k4 kl => ?_, he_cons.mpr ⟨hb, k4⟩⟩
    · rw [A_cons k4, A_ne R0 k4, k1 k k4 kl]
    · rw [A_cons m4, A_ne R0 m4]; split_ifs
      · rw [ins_cmp]; exact k2
      · exact k2
    · rw [A_cons k4]; split_ifs with f
      · have := bd k (by omega)
        rw [A_ne R0 k4, if_pos f] at this
        exact bd_ins.mpr ⟨(bd_ins.mp this).1, k3 k k4 kl⟩
      · exact k3 k k4 kl

theorem fr3 (h : fr b = 3) : mE b = gE 0 := by
  have : t1 b = 0 ∧ t2 b = 0 ∧ t3 b = 0 := by unfold fr at h; split_ifs at h with a b c <;> first | exact ⟨a, b, c⟩ | omega
  rw [mE, mu, this.1, this.2.1, this.2.2, ad_zero, ad_zero, ad_zero]
/-- A₃ is empty or at least one atom. -/
theorem A3_ge (W : 𝔐.N) : A 3 W = 0 ∨ cC (cons (at' (gE 0)) 0) (A 3 W) ≠ .gt := by
  refine strong1 (R := fun W => A 3 W = 0 ∨ cC (cons (at' (gE 0)) 0) (A 3 W) ≠ .gt) (.or (Fn.eqF (fn_A 3) (.const _)) ((ofn_cC.app2 (.const _) (fn_A 3)).sig .gt).not) (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h]; exact .inl A_nil.2.2.2
  · rw [A_ne h (by omega)]; split_ifs with f
    · right; rw [fr3 f]; exact one_le_ins _ _
    · exact ih _ (tl_lt h)

/-- **From the sums to the values.** -/
theorem V_down {W' : 𝔐.N} (n : Nm W) (h : Dn (V W) W W') : cE (V W') (V W) = .lt ∧ Nm W' := by
  obtain ⟨l, l4, up, lt, dn, he⟩ := h
  obtain ⟨-, iv⟩ := n
  have B0 := bd_A iv (k := 0) (by omega)
  have pos {s : 𝔐.N} (h : cC s 0 = .lt) : False := by
    by_cases k : s = 0
    · rw [k, cC_refl] at h; cases h
    · rw [cC_nil _ k] at h; cases h
  have s3e (v u : 𝔐.N) : S3 cE v u = cC (t3 v) (cons (at' u) 0) := s3_bd v u
  -- the forms of the values
  have V0 {W : 𝔐.N} (h : A 3 W = 0) : V W = mv 0 (gE (A 2 W)) (gE (A 1 W)) (A 0 W) := by rw [V_def, if_pos h]
  by_cases a3 : A 3 W = 0
  · have l3 : l ≠ 3 := by rintro rfl; rw [a3] at lt; exact pos lt
    have a3' : A 3 W' = 0 := by rw [up 3 (by omega) (by omega), a3]
    refine ⟨?_, he, fun h => absurd a3' h⟩
    have e := V0 a3; have e' := V0 a3'
    rw [cE_ne (V_ne _) (V_ne _)]
    simp only [show hd (V W) = 0 by rw [e, hd_mv], show hd (V W') = 0 by rw [e', hd_mv], lt_irrefl, if_false, s2, S2, s3e]
    simp only [show t1 (V W) = gE (A 2 W) by rw [e, t1_mv], show t1 (V W') = gE (A 2 W') by rw [e', t1_mv], show t2 (V W) = gE (A 1 W) by rw [e, t2_mv], show t2 (V W') = gE (A 1 W') by rw [e', t2_mv],
      show t3 (V W) = A 0 W by rw [e, t3_mv], show t3 (V W') = A 0 W' by rw [e', t3_mv], cE_gE]
    have h0 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases h0 with rfl | rfl | rfl
    · rw [up 1 (by omega) (by omega), up 2 (by omega) (by omega), cC_refl, cC_refl]; exact lt
    · rw [up 2 (by omega) (by omega), cC_refl, lt, sel_eq, sel_lt]; exact dn 0 (by omega) (by omega)
    · rw [lt, sel_lt, (bd_V _ _).mp (dn 1 (by omega) (by omega)), sel_lt]; exact dn 0 (by omega) (by omega)
  · obtain ⟨a1, a2, a3e⟩ := iv a3
    have e : V W = lfe (gE (A 0 W)) := by rw [V_def, if_neg a3]
    have h0 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases h0 with rfl | rfl | rfl | rfl
    · have u3 := up 3 (by omega) (by omega)
      refine ⟨?_, he, fun _ => ⟨by rw [up 1 (by omega) (by omega), a1], by rw [up 2 (by omega) (by omega), a2], by rw [u3, a3e]⟩⟩
      rw [e, V_def, if_neg (by rw [u3]; exact a3), (lf_cmp _ _).1, cE_gE]; exact lt
    · rw [a1] at lt; exact (pos lt).elim
    · rw [a2] at lt; exact (pos lt).elim
    · have a3' : A 3 W' = 0 := by
        refine (A3_ge W').resolve_right fun k => ?_
        rw [a3e] at lt
        exact k (by rw [cC_swap, lt]; rfl)
      refine ⟨?_, he, fun h => absurd a3' h⟩
      have e' := V0 a3'
      have hh : hd (V W') < hd (V W) := by rw [e', hd_mv, e, lfe_ne (gE_ne _), hd_mv]; exact _root_.zero_le.trans_lt (lt_succ_self _)
      rw [cE_ne (V_ne _) (V_ne _), if_pos hh]
      simp only [s1, S1, S2, s3e]
      rw [show t1 (V W') = gE (A 2 W') by rw [e', t1_mv], show t2 (V W') = gE (A 1 W') by rw [e', t2_mv], show t3 (V W') = A 0 W' by rw [e', t3_mv],
        (bd_V _ _).mp (dn 2 (by omega) (by omega)), sel_lt, (bd_V _ _).mp (dn 1 (by omega) (by omega)), sel_lt]
      exact dn 0 (by omega) (by omega)

/-- **V(W/t) < V(W)**, and W/t is a name of the same kind. -/
theorem V_quo (ht' : Tgf t) (tc : t ≠ cc) (m : Q t W ≠ 0) (n : Nm W) : cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W) := by
  revert ht' tc m n
  refine strong2 (R := fun t W => Tgf t → t ≠ cc → Q t W ≠ 0 → Nm W → cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W))
    (.imp (sig_tgf.ap1 (.var 0)) (.imp (Fn.eqF (.var 0) (.const _)).not (.imp (Fn.eqF fn_Q (.const _)).not (.imp (sig_nm.ap1 (.var 1)) (.and ((ofn_cE.app2 (fn_V.app1 fn_qq) (fn_V.app1 (.var 1))).sig .lt) (sig_nm.ap1 fn_qq))))))
    (fun t ih W ht' tc m n => ?_) t W
  obtain ⟨F, T⟩ := tail_ex (tgf_ne ht') tc W
  rcases tgf_cases ht' with rfl | ⟨j, x, y, z, rfl, hx, hy, hz⟩
  · exact absurd rfl tc
  obtain ⟨l1, l2, l3⟩ := lt_node j x y z
  have low {s : 𝔐.N} (l : s < node j x y z) (hs : Tgf s) : Low W s := fun sc a pa mm => ih s l _ hs sc mm (nm_pl n pa)
  rw [T.quo]
  refine V_down n (T.down ?_ ?_ ?_ ?_ le_rfl (T.mem.mp m) n.1 fun k l => bd_A n.2 l) <;> simp only [t1_node, t2_node, t3_node]
  · exact ⟨tgf_ne hx, tgf_ne hy, tgf_ne hz⟩
  · exact low l1 hx
  · exact low l2 hy
  · exact low l3 hz

/-! ### The first step -/

theorem fr_bg : fr (bg : 𝔐.N) = 1 := by simp [fr, bg, one_ne]
theorem fr_bf : fr (bf : 𝔐.N) = 3 := by simp [fr, bf]
theorem hb_bg : Hb (bg : 𝔐.N) := by
  have : Pn (1 : 𝔐.N) := fun _ => by rw [show (1 : 𝔐.N) = 0 + 1 from (_root_.zero_add _).symm, pd_succ]; exact nm_nil
  simp only [Hb, bg, t1_node, t2_node, t3_node]; exact ⟨this, this, pn_zero⟩
theorem hb_bf : Hb (bf : 𝔐.N) := by simp only [Hb, bf, t1_node, t2_node, t3_node]; exact ⟨pn_zero, pn_zero, pn_zero⟩
theorem put_one (b r : 𝔐.N) : put 1 b r = r := if_pos rfl
/-- **The quotients of the name of all terms are names of this kind.** -/
theorem nm_top (h : Tgf t) (tc : t ≠ cc) : Nm (qq t top) := by
  revert h tc
  refine strong1 (R := fun t => Tgf t → t ≠ cc → Nm (qq t top)) (.imp sig_tgf (.imp (Fn.eqF (.var 0) (.const _)).not (sig_nm.ap1 (fn_qq.app2 (.var 0) (.const _))))) (fun t ih h tc => ?_) t
  have T0 : (top : 𝔐.N) ≠ 0 := cons_ne _ _
  have hd0 : hd (top : 𝔐.N) = bg := hd_cons _ _
  have tl0 : tl (top : 𝔐.N) = cons bf 0 := tl_cons _ _
  obtain ⟨F, T⟩ := tail_ex (tgf_ne h) tc top
  have m := mem_top h
  -- a new place for a part x of t
  have P {x : 𝔐.N} (l : x < t) (hx : Tgf x) (v : Q x top ≠ 1) : pd (Q x top) ≠ 0 ∧ Pn (pd (Q x top)) := by
    have xc := (Q_one (tgf_ne hx)).not.mp v
    rw [pd_Q (tgf_ne hx) xc (mem_top hx)]
    exact ⟨succ_ne_zero _, pn_succ.mpr (ih x l hx xc)⟩
  rcases tgf_iff.mp h with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · exact absurd rfl tc
  · have l := (lt_node (1 + 1 + 1) cc cc x).2.2
    have g : ht Q (gg x) top (hd top) := by
      rw [hd0]; simp only [ht, bg, gg, lb_node, t1_node, t2_node, t3_node, Q_cc, pl_zero]
      exact ⟨trivial, one_ne, one_ne, mem_top hx⟩
    rw [T.quo, T.hit top le_rfl T0 g, pd_succ, hd0, tl0]
    simp only [nx, bg, gg, t1_node, t2_node, t3_node, Q_cc, pl_zero, put_one, u3, lb_node]
    have hb : Q x top ≠ 1 → Hb (node (1 + 1 + 1) 1 1 (pd (Q x top))) := fun v => by
      have := hb_bg (𝔐 := 𝔐); simp only [Hb, bg, t1_node, t2_node, t3_node] at this ⊢; exact ⟨this.1, this.2.1, (P l hx v).2⟩
    refine ⟨he_put hb (he_cons.mpr ⟨hb_bf, he_nil⟩), fun _ => ?_⟩
    have base (k : ℕ) (k4 : k < 4) (k0 : k ≠ 0) : A k (put (Q x top) (node (1 + 1 + 1) 1 1 (pd (Q x top))) (cons bf 0)) = A k (cons bf 0) := by
      unfold put; split_ifs with v
      · rfl
      · rw [A_cons k4, if_neg]
        simp only [fr, t1_node, t2_node, t3_node, one_ne, (P l hx v).1, if_false]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [base 1 (by omega) (by omega), A_cons (by omega), fr_bf, if_neg (by omega), A_nil.2.1]
    · rw [base 2 (by omega) (by omega), A_cons (by omega), fr_bf, if_neg (by omega), A_nil.2.2.1]
    · rw [base 3 (by omega) (by omega), A_cons (by omega), fr_bf, if_pos rfl, A_nil.2.2.2, ins_nil, fr3 fr_bf]
  · obtain ⟨l1, l2, l3⟩ := lt_node (1 + 1) x y z
    have ng : ¬ ht Q (ff x y z) top (hd top) := by
      rw [hd0]; rintro ⟨e, -⟩
      rw [bg, ff, lb_node, lb_node] at e
      exact one_ne (add_left_cancel (e.trans (RCA0.add_zero (1 + 1 : 𝔐.N)).symm))
    obtain ⟨a, e⟩ := T.miss top le_rfl T0 ng (T.mem.mp m)
    have g : ht Q (ff x y z) top (hd (tl top)) := by
      rw [tl0, hd_cons]; simp only [ht, bf, ff, lb_node, t1_node, t2_node, t3_node, pl_zero]
      exact ⟨trivial, mem_top hx, mem_top hy, mem_top hz⟩
    rw [T.quo, e, pd_succ, T.hit _ (tl_le _) (by rw [tl0]; exact cons_ne _ _) g, pd_succ, hd0, tl0, hd_cons, tl_cons]
    simp only [nx, bf, ff, t1_node, t2_node, t3_node, pl_zero, u1, u2, u3, lb_node]
    refine ⟨he_cons.mpr ⟨hb_bg, he_put (fun v => ?_) (he_put (fun v => ?_) (he_put (fun v => ?_) he_nil))⟩, fun k => absurd ?_ k⟩
    · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨(P l1 hx v).2, pn_zero, pn_zero⟩
    · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨pn_zero, (P l2 hy v).2, pn_zero⟩
    · simp only [Hb, t1_node, t2_node, t3_node]; exact ⟨pn_zero, pn_zero, (P l3 hz v).2⟩
    · have no {v b r : 𝔐.N} (h : v ≠ 1 → fr b ≠ 3) : A 3 (put v b r) = A 3 r := by
        unfold put; split_ifs with k
        · rfl
        · rw [A_cons (by omega), if_neg (h k)]
      rw [A_cons (by omega), fr_bg, if_neg (by omega), no fun v => ?_, no fun v => ?_, no fun v => ?_, A_nil.2.2.2]
      · simp only [fr, t1_node, t2_node, t3_node, (P l3 hz v).1, if_true, if_false]; omega
      · simp only [fr, t1_node, t2_node, t3_node, (P l2 hy v).1, if_true, if_false]; omega
      · simp only [fr, t1_node, t2_node, t3_node, (P l1 hx v).1, if_true, if_false]; omega

/-! ### The values are printable -/

theorem hp_gE {i : 𝔐.N} (h : i = 0) (k : HS 0 s ∧ Go s) : HP i (gE s) := by subst h; exact hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, k.1, k.2⟩
/-- **The values are printable and sorted.** -/
theorem hp_V (W : 𝔐.N) : (∀ k, k < 4 → HS 0 (A k W) ∧ Go (A k W)) ∧ HP 0 (V W) := by
  refine strong1 (R := fun W => (∀ k, k < 4 → HS 0 (A k W) ∧ Go (A k W)) ∧ HP 0 (V W)) (.and (sig_allO (fun k => .and (sig_hs.ap2 (.const _) (fn_A k)) (sig_go.ap1 (fn_A k))) 4) (sig_hp.ap2 (.const _) fn_V)) (fun W ih => ?_) W
  have a (k : ℕ) (k4 : k < 4) : HS 0 (A k W) ∧ Go (A k W) := by
    by_cases W0 : W = 0
    · subst W0
      have h0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
      rcases h0 with rfl | rfl | rfl | rfl
      · rw [a0]; exact ⟨hs_cons.mpr ⟨hp_seed _, hs_nil _⟩, go_cons.mpr ⟨.inl rfl, go_nil⟩⟩
      · rw [a1]; exact ⟨hs_nil _, go_nil⟩
      · rw [a2]; exact ⟨hs_nil _, go_nil⟩
      · rw [a3]; exact ⟨hs_nil _, go_nil⟩
    · have i := (ih _ (tl_lt W0)).1 k k4
      rw [A_ne W0 k4]; split_ifs with f
      · have d {a s : 𝔐.N} (l : a ≤ hd W) (h : HS 0 s ∧ Go s) : HS 0 (ad V a s) ∧ Go (ad V a s) := by
          by_cases a0 : a = 0
          · rwa [a0, ad_zero]
          · rw [ad_ne a0]; exact ⟨hs_ins (ih _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))).2 h.1, go_ins _ h.2⟩
        have := d (t1_le _) (d (t2_le _) (d (t3_le _) ⟨hs_nil _, go_nil⟩))
        exact ⟨hs_ins (hp_gE rfl this) i.1, go_ins _ i.2⟩
      · exact i
  refine ⟨a, ?_⟩
  rw [V_def]; split_ifs
  · exact hp_mv.mpr ⟨le_rfl, hp_gE rfl (a 2 (by omega)), hp_gE rfl (a 1 (by omega)), a 0 (by omega)⟩
  · exact hp_mono _root_.zero_le ((hp_lf _ 0).1 (hp_gE rfl (a 0 (by omega))))

end LogicUnity.CrossRepo.WeakBase.Wob
