import LogicUnity.CrossRepo.RoadWeakBaseKtUpName
import LogicUnity.CrossRepo.RoadWeakBaseKtUpLow

/-!
# WEAK BASE, the upper side for Kruskal's theorem over Σ, part 2: the values of the names, in the system K⁺

In every model of RCA₀. The plan is that of `RoadWeakBaseSwapOrdVal`; the kinds and the values are new.
* `mE b`: the value of a box; `A i W`: the sum of the values of the boxes of W with i free places, for i = 0 with the atoms of W and with the atom 0 added. `Nf W`: the number of boxes with three free places; `Nc W`: the number of atoms; `Nb W`: the number of all other boxes.
* **`V W`**: ⟨n; G(A₂), G(A₁); A₀⟩ with n = `Nf W`, if n < 4. For n ≥ 4 only the number of atoms counts: the seed, w₀, w₁, w₂ for none, one, two, at least three atoms (`om`).
* `Nm W`: for W and each name in it: there are at most four boxes with three free places, and with four of them only atoms besides, at most three.
* **`V_quoT`**: for such names W and t in S(W): V(W/t) < V(W), and W/t is such a name. `nm_topT`: the quotients of `topT` are such names. `kp_V`: the values are in K⁺.
-/

namespace LogicUnity.CrossRepo.WeakBase.Wob.Ktu
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a b d e i j p q r s t u v w x y z R W : 𝔐.N}
open RCA0 Ktc Kcn Ksw
open Ktp (Kp Kps kp_iff kps_iff sig_kp sig_kps kp_mv kp_seed kps_nil kp_wm w0 w1 w2)

set_option autoImplicit false

/-! ### Counting boxes -/

open Classical in
theorem cnt_ex (P : 𝔐.N → Prop) : ∃ C : 𝔐.N → 𝔐.N, (Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) → Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ ∀ W, C W = if W = 0 then 0 else if P (hd W) then C (tl W) + 1 else C (tl W) := by
  by_cases h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)
  swap; · exact ⟨id, fun k => absurd k h⟩
  obtain ⟨C, hC, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then 0 else if P (hd W) then ent s (tl W) + 1 else ent s (tl W)) (by tdd [h.ap1])
  refine ⟨C, fun _ => ⟨hC, fun W => ?_⟩⟩
  obtain ⟨s, k, val⟩ := e W
  rw [k]
  by_cases W0 : W = 0
  · rw [if_pos W0, if_pos W0]
  · rw [val _ (tl_lt W0)]
/-- The number of the boxes with P. -/
noncomputable def cnt (P : 𝔐.N → Prop) (W : 𝔐.N) : 𝔐.N := (cnt_ex P).choose W
section
variable {P : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0))
include h
theorem fn_cnt : Fn fun v : Fin 1 → 𝔐.N => cnt P (v 0) := ((cnt_ex P).choose_spec h).1
theorem cnt_nil : cnt P 0 = 0 := by rw [cnt, ((cnt_ex P).choose_spec h).2, if_pos rfl]
open Classical in
theorem cnt_cons : cnt P (cons b r) = if P b then cnt P r + 1 else cnt P r := by
  rw [cnt, ((cnt_ex P).choose_spec h).2, if_neg (cons_ne _ _), hd_cons, tl_cons]; rfl
theorem cnt_mb (m : Mb b W) (k : P b) : cnt P W ≠ 0 := by
  classical
  revert m
  refine strong1 (R := fun W => Mb b W → cnt P W ≠ 0) (by rdd [sig_mb.ap2, (fn_cnt h).app1]) (fun W ih m => ?_) W
  by_cases W0 : W = 0
  · rw [W0] at m; exact absurd m mb_nil
  have e : cnt P W = if P (hd W) then cnt P (tl W) + 1 else cnt P (tl W) := by rw [cnt, ((cnt_ex P).choose_spec h).2, if_neg W0]; rfl
  rw [e]
  rcases (mb_ne W0).mp m with rfl | m
  · rw [if_pos k]; exact succ_ne_zero _
  · split_ifs
    · exact succ_ne_zero _
    · exact ih _ (tl_lt W0) m
end

/-! ### Boxes -/

open Classical in
/-- The number of free places of a box; 0 for an atom. -/
noncomputable def fk (b : 𝔐.N) : ℕ := if hd b = 0 then 0 else fr b
theorem sig_fk (i : ℕ) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => fk (v 0) = i := by
  have : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => (hd (v 0) = 0 ∧ 0 = i) ∨ (¬ hd (v 0) = 0 ∧ fr (v 0) = i) :=
    .or (.and (Fn.eqF (Fn.hd (.var 0)) (.const _)) (sig_out _)) (.and (Fn.eqF (Fn.hd (.var 0)) (.const _)).not (sig_fr i))
  refine this.of_iff fun v => ?_
  unfold fk; split_ifs with h <;> simp [h]
theorem sig_fk' {n i : ℕ} {f : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn f) : Sig0 𝔐 fun v => fk (f v) = i := Sig0.ap1 (P := fun b => fk b = i) (sig_fk i) h
theorem fk_at (h : hd b = 0) : fk b = 0 := if_pos h
theorem fk_nd (h : hd b ≠ 0) : fk b = fr b := if_neg h
theorem fk_le (b : 𝔐.N) : fk b < 4 := by unfold fk; split_ifs; exacts [by omega, fr_le b]
theorem fr3 (h : fr b = 3) : t1 b = 0 ∧ t2 b = 0 ∧ t3 b = 0 := by unfold fr at h; split_ifs at h with a b c <;> first | exact ⟨a, b, c⟩ | omega
open Classical in
/-- The values of the names in a box; none for an atom. -/
noncomputable def muk (g : 𝔐.N → 𝔐.N) (b : 𝔐.N) : 𝔐.N := if hd b = 0 then 0 else mu g b

/-- Boxes with three free places; atoms; all other boxes. -/
def Pf (b : 𝔐.N) : Prop := fk b = 3
def Pa (b : 𝔐.N) : Prop := hd b = 0
def Pb (b : 𝔐.N) : Prop := ¬ hd b = 0 ∧ ¬ fk b = 3
theorem sig_pf : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pf (v 0) := sig_fk 3
theorem sig_pa : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pa (v 0) := Fn.eqF (Fn.hd (.var 0)) (.const _)
theorem sig_pb : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Pb (v 0) := .and (Fn.eqF (Fn.hd (.var 0)) (.const _)).not (sig_fk 3).not
noncomputable def Nf (W : 𝔐.N) : 𝔐.N := cnt Pf W
noncomputable def Nc (W : 𝔐.N) : 𝔐.N := cnt Pa W
noncomputable def Nb (W : 𝔐.N) : 𝔐.N := cnt Pb W
theorem fn_Nf : Fn fun v : Fin 1 → 𝔐.N => Nf (v 0) := fn_cnt sig_pf
theorem fn_Nc : Fn fun v : Fin 1 → 𝔐.N => Nc (v 0) := fn_cnt sig_pa
theorem fn_Nb : Fn fun v : Fin 1 → 𝔐.N => Nb (v 0) := fn_cnt sig_pb
theorem nf_yes (h : fk b = 3) : Nf (cons b r) = Nf r + 1 := by unfold Nf; rw [cnt_cons sig_pf]; exact if_pos h
theorem nf_no (h : fk b ≠ 3) : Nf (cons b r) = Nf r := by unfold Nf; rw [cnt_cons sig_pf]; exact if_neg h
theorem nc_yes (h : hd b = 0) : Nc (cons b r) = Nc r + 1 := by unfold Nc; rw [cnt_cons sig_pa]; exact if_pos h
theorem nc_no (h : hd b ≠ 0) : Nc (cons b r) = Nc r := by unfold Nc; rw [cnt_cons sig_pa]; exact if_neg h
theorem nb_yes (h : hd b ≠ 0) (k : fk b ≠ 3) : Nb (cons b r) = Nb r + 1 := by unfold Nb; rw [cnt_cons sig_pb]; exact if_pos ⟨h, k⟩
theorem nb_no (h : hd b = 0 ∨ fk b = 3) : Nb (cons b r) = Nb r := by
  unfold Nb; rw [cnt_cons sig_pb]; refine if_neg ?_
  rintro ⟨a, b⟩; exact h.elim a b
open Classical in
theorem cnt_ne {P : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (k : R ≠ 0) : cnt P R = cnt P (cons (hd R) (tl R)) := by
  rw [cnt_cons h, cnt, ((cnt_ex P).choose_spec h).2, if_neg k]; rfl

/-! ### The sums and the value -/

open Classical in
/-- The value for four boxes with free places and j atoms. -/
noncomputable def om (j : 𝔐.N) : 𝔐.N := if j = 0 then 0 else if j = 1 then w0 else if j = 1 + 1 then w1 else w2
open Classical in
/-- The value of W from the table of W. -/
noncomputable def Vt (W c : 𝔐.N) : 𝔐.N := if Nf W < sig4 then mv (Nf W) (gE (pr 2 c)) (gE (pr 1 c)) (pr 0 c) else om (Nc W)
theorem fn_Vt : Fn fun v : Fin 2 → 𝔐.N => Vt (v 0) (v 1) := by unfold Vt om gE; rdd [Fn.mv, (fn_pr _).app1, fn_Nf.app1, fn_Nc.app1]
open Classical in
/-- One new box in the table. -/
noncomputable def upd (g : 𝔐.N → 𝔐.N) (b c : 𝔐.N) (i : ℕ) : 𝔐.N := if fk b = i then ins (at' (gE (muk g b))) (pr i c) else pr i c
open Classical in
theorem tb_ex : ∃ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) ∧ ∀ W, T W = if W = 0 then pair (cons (at' 0) 0) (pair 0 (pair 0 0)) else
    pair (upd (fun p => Vt p (T p)) (hd W) (T (tl W)) 0) (pair (upd (fun p => Vt p (T p)) (hd W) (T (tl W)) 1) (pair (upd (fun p => Vt p (T p)) (hd W) (T (tl W)) 2) (upd (fun p => Vt p (T p)) (hd W) (T (tl W)) 3))) := by
  obtain ⟨T, hT, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 then pair (cons (at' 0) 0) (pair 0 (pair 0 0)) else
    pair (upd (fun p => Vt p (ent s p)) (hd W) (ent s (tl W)) 0) (pair (upd (fun p => Vt p (ent s p)) (hd W) (ent s (tl W)) 1) (pair (upd (fun p => Vt p (ent s p)) (hd W) (ent s (tl W)) 2) (upd (fun p => Vt p (ent s p)) (hd W) (ent s (tl W)) 3))))
    (by simp only [upd, muk, mu, ad, at', gE]; tdd [Fn.mv, sig_fk', fn_ins.app2, (fn_pr _).app1, fn_Vt.app2])
  refine ⟨T, hT, fun W => ?_⟩
  obtain ⟨s, h, val⟩ := e W
  rw [h]
  split_ifs with W0
  · rfl
  have c {a b : 𝔐.N} (l : a ≤ hd W) : ad (fun p => Vt p (ent s p)) a b = ad (fun p => Vt p (T p)) a b := by
    unfold ad; split_ifs with a0
    · rfl
    · beta_reduce; rw [val _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))]
  have m : muk (fun p => Vt p (ent s p)) (hd W) = muk (fun p => Vt p (T p)) (hd W) := by
    unfold muk; split_ifs
    · rfl
    · rw [mu, c (t1_le _), c (t2_le _), c (t3_le _), mu]
  simp only [upd, m, val _ (tl_lt W0)]
noncomputable def tb (W : 𝔐.N) : 𝔐.N := tb_ex.choose W
theorem fn_tb : Fn fun v : Fin 1 → 𝔐.N => tb (v 0) := tb_ex.choose_spec.1
/-- **The sum of the values of the boxes with i free places.** -/
noncomputable def A (i : ℕ) (W : 𝔐.N) : 𝔐.N := pr i (tb W)
theorem fn_A (i : ℕ) : Fn fun v : Fin 1 → 𝔐.N => A i (v 0) := (fn_pr i).app1 fn_tb
/-- **The value of a name.** -/
noncomputable def V (W : 𝔐.N) : 𝔐.N := Vt W (tb W)
theorem fn_V : Fn fun v : Fin 1 → 𝔐.N => V (v 0) := fn_Vt.app2 (.var 0) fn_tb
/-- The value of a box. -/
noncomputable def mE (b : 𝔐.N) : 𝔐.N := gE (muk V b)
theorem VF (h : Nf W < sig4) : V W = mv (Nf W) (gE (A 2 W)) (gE (A 1 W)) (A 0 W) := if_pos h
theorem VF4 (h : ¬ Nf W < sig4) : V W = om (Nc W) := if_neg h
theorem A_nil : A 0 (0 : 𝔐.N) = cons (at' 0) 0 ∧ A 1 (0 : 𝔐.N) = 0 ∧ A 2 (0 : 𝔐.N) = 0 ∧ A 3 (0 : 𝔐.N) = 0 := by
  have : tb (0 : 𝔐.N) = _ := tb_ex.choose_spec.2 0
  rw [if_pos rfl] at this
  simp [A, this, pr]
open Classical in
theorem A_ne (h : W ≠ 0) {i : ℕ} (l : i < 4) : A i W = if fk (hd W) = i then ins (at' (mE (hd W))) (A i (tl W)) else A i (tl W) := by
  have e : tb W = _ := tb_ex.choose_spec.2 W
  rw [if_neg h] at e
  have : A i W = upd V (hd W) (tb (tl W)) i := by
    rw [A, e]; rcases i with _ | _ | _ | _ | i <;> first | omega | (simp only [pr, fst_pair, snd_pair]; rfl)
  rw [this]; rfl
theorem A_yes {i : ℕ} (h : fk b = i) : A i (cons b r) = ins (at' (mE b)) (A i r) := by rw [A_ne (cons_ne _ _) (h ▸ fk_le b), hd_cons, tl_cons, if_pos h]
theorem A_no {i : ℕ} (l : i < 4) (h : fk b ≠ i) : A i (cons b r) = A i r := by rw [A_ne (cons_ne _ _) l, hd_cons, tl_cons, if_neg h]
/-- The numbers and sums of R depend only on the first box and the rest. -/
structure Eqv (R R' : 𝔐.N) : Prop where
  f : Nf R = Nf R'
  c : Nc R = Nc R'
  b : Nb R = Nb R'
  a : ∀ i, A i R = A i R'
theorem list_eq (h : R ≠ 0) : ∃ b r, Eqv R (cons b r) ∧ hd R = b ∧ tl R = r := by
  refine ⟨hd R, tl R, ⟨cnt_ne sig_pf h, cnt_ne sig_pa h, cnt_ne sig_pb h, fun i => ?_⟩, rfl, rfl⟩
  have e : tb R = tb (cons (hd R) (tl R)) := by
    have e1 : tb R = _ := tb_ex.choose_spec.2 R
    have e2 : tb (cons (hd R) (tl R)) = _ := tb_ex.choose_spec.2 (cons (hd R) (tl R))
    rw [if_neg h] at e1
    rw [if_neg (cons_ne _ _), hd_cons, tl_cons] at e2
    exact e1.trans e2.symm
  rw [A, e]; rfl
theorem A0_ne (W : 𝔐.N) : A 0 W ≠ 0 := by
  refine strong1 (R := fun W => A 0 W ≠ 0) (by simp only [ne_eq]; rdd [(fn_A 0).app1]) (fun W ih => ?_) W
  by_cases h : W = 0
  · rw [h, A_nil.1]; exact cons_ne _ _
  · rw [A_ne h (by omega)]; split_ifs
    · exact ins_ne _ _
    · exact ih _ (tl_lt h)

/-! ### Atoms below the value -/

theorem om_ne (h : j ≠ 0) : om j ≠ 0 ∧ hd (om j) = sig4 := by
  unfold om; rw [if_neg h]; split_ifs <;> exact ⟨mv_ne _ _ _ _, hd_mv _ _ _ _⟩
theorem s4_pos : (0 : 𝔐.N) < sig4 := lt_sig4.1
theorem V_shape (h : V W ≠ 0) : 0 < hd (V W) ∨ hd (V W) = 0 ∧ t1 (V W) ≠ 0 := by
  by_cases k : Nf W < sig4
  · rw [VF k, hd_mv, t1_mv]
    by_cases c : Nf W = 0
    · exact .inr ⟨c, gE_ne _⟩
    · exact .inl (pos_iff_ne_zero.mpr c)
  · left
    rw [VF4 k] at h ⊢
    rw [(om_ne fun c => h (by rw [c, om, if_pos rfl])).2]; exact s4_pos
theorem bd_V (h : V W ≠ 0) (s : 𝔐.N) : Bd s (V W) ↔ cE (gE s) (V W) = .lt := by rw [gE_bd h (V_shape h), Bd]
/-- A₀ is never ≡ to a single atom, but 0. -/
theorem A0_one (h : u ≠ 0) (W : 𝔐.N) : cC (A 0 W) (cons (at' u) 0) ≠ .eq := by
  refine strong1 (R := fun W => cC (A 0 W) (cons (at' u) 0) ≠ .eq) ((ofn_cC.app2 (fn_A 0) (.const _)).sig .eq).not (fun W ih => ?_) W
  by_cases k : W = 0
  · rw [k, A_nil.1, Wob.cC_cons, cT_at, cE_seed h]; simp
  · rw [A_ne k (by omega)]; split_ifs
    · exact ins_ne_one (A0_ne _) _ _
    · exact ih _ (tl_lt k)
/-- With only atoms and boxes with three free places, A₁ and A₂ are empty, and A₀ is below each value of a stage above 0. -/
theorem four_A (h : Nb W = 0) : A 1 W = 0 ∧ A 2 W = 0 ∧ ∀ u, u ≠ 0 → 0 < hd u → Bd (A 0 W) u := by
  have key : ∀ u, Nb W = 0 → A 1 W = 0 ∧ A 2 W = 0 ∧ (u ≠ 0 → 0 < hd u → Bd (A 0 W) u) := by
    intro u
    refine strong1 (R := fun W => Nb W = 0 → A 1 W = 0 ∧ A 2 W = 0 ∧ (u ≠ 0 → 0 < hd u → Bd (A 0 W) u)) (by rdd [fn_Nb.app1, (fn_A _).app1, sig_bd.ap2]) (fun W ih h => ?_) W
    obtain ⟨n0, n1, n2, -⟩ := A_nil (𝔐 := 𝔐)
    by_cases W0 : W = 0
    · rw [W0, n0, n1, n2]
      refine ⟨rfl, rfl, fun u0 _ => ?_⟩
      rw [← ins_nil, bd_ins, cT_lt]; exact ⟨cE_seed u0, bd_nil _⟩
    obtain ⟨b, r, E, -, e2⟩ := list_eq W0
    have l : r < W := by rw [← e2]; exact tl_lt W0
    rw [E.b] at h; rw [E.a, E.a, E.a]
    by_cases k : hd b = 0 ∨ fk b = 3
    · rw [nb_no k] at h
      obtain ⟨i1, i2, i3⟩ := ih r l h
      rcases k with k | k
      · have f := fk_at k
        rw [A_no (by omega) (by omega), A_no (by omega) (by omega), A_yes f]
        refine ⟨i1, i2, fun u0 up => bd_ins.mpr ⟨cT_lt.mpr ?_, i3 u0 up⟩⟩
        rw [mE, muk, if_pos k, gE_bd u0 (.inl up)]; exact cC_zero (cons_ne _ _)
      · rw [A_no (by omega) (by omega), A_no (by omega) (by omega), A_no (by omega) (by omega)]; exact ⟨i1, i2, i3⟩
    · rw [nb_yes (fun c => k (.inl c)) (fun c => k (.inr c))] at h; exact absurd h (succ_ne_zero _)
  exact ⟨(key 0 h).1, (key 0 h).2.1, fun u => (key u h).2.2⟩

/-- At most four boxes with three free places, and with four of them only atoms besides, at most three. -/
def Iv (W : 𝔐.N) : Prop := Nf W < sig4 ∨ (Nf W = sig4 ∧ Nb W = 0 ∧ Nc W < sig4)
theorem sig_iv : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Iv (v 0) := by unfold Iv; rdd [fn_Nf.app1, fn_Nb.app1, fn_Nc.app1]
/-- **The atoms of the sums of W are below V(W).** -/
theorem bd_A (h : Iv W) (v0 : V W ≠ 0) {k : ℕ} (l : k < 3) : Bd (A k W) (V W) := by
  have h0 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with h | ⟨h, b, -⟩
  · obtain ⟨p1, p2, p3, p4⟩ := parts v0
    rw [show t3 (V W) = A 0 W by rw [VF h, t3_mv]] at p3 p4
    rcases h0 with rfl | rfl | rfl
    · have b := A0_one v0 W
      change cC (A 0 W) (cons (at' (V W)) 0) ≠ .gt at p4
      revert p4 b; unfold Bd; cases cC (A 0 W) (cons (at' (V W)) 0) <;> simp
    · rw [show t2 (V W) = gE (A 1 W) by rw [VF h, t2_mv]] at p2 p3
      refine (bd_V v0 _).mpr ?_
      have := fun e => A0_ne W (p3 e)
      revert p2 this; cases cE (gE (A 1 W)) (V W) <;> simp
    · refine (bd_V v0 _).mpr ?_
      rwa [show t1 (V W) = gE (A 2 W) by rw [VF h, t1_mv]] at p1
  · obtain ⟨a1, a2, a0⟩ := four_A b
    have nl : ¬ Nf W < sig4 := by rw [h]; exact lt_irrefl _
    rcases h0 with rfl | rfl | rfl
    · refine a0 _ v0 ?_
      rw [VF4 nl] at v0 ⊢
      rw [(om_ne fun c => v0 (by rw [c, om, if_pos rfl])).2]; exact s4_pos
    · rw [a1]; exact bd_nil _
    · rw [a2]; exact bd_nil _

/-! ### Names -/

open Classical in
theorem he_ex : ∃ P : 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 1 → 𝔐.N => P (v 0)) ∧ ∀ W, P W ↔ W = 0 ∨
    (hd (hd W) = 0 ∨ (t1 (hd W) ≠ 0 → P (pd (t1 (hd W))) ∧ Iv (pd (t1 (hd W)))) ∧ (t2 (hd W) ≠ 0 → P (pd (t2 (hd W))) ∧ Iv (pd (t2 (hd W)))) ∧ (t3 (hd W) ≠ 0 → P (pd (t3 (hd W))) ∧ Iv (pd (t3 (hd W))))) ∧ P (tl W) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun W s => if W = 0 ∨
    (hd (hd W) = 0 ∨ (¬ t1 (hd W) = 0 → ent s (pd (t1 (hd W))) = 1 ∧ Iv (pd (t1 (hd W)))) ∧ (¬ t2 (hd W) = 0 → ent s (pd (t2 (hd W))) = 1 ∧ Iv (pd (t2 (hd W)))) ∧ (¬ t3 (hd W) = 0 → ent s (pd (t3 (hd W))) = 1 ∧ Iv (pd (t3 (hd W))))) ∧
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
def Hb (b : 𝔐.N) : Prop := hd b = 0 ∨ Pn (t1 b) ∧ Pn (t2 b) ∧ Pn (t3 b)
theorem he_nil : He (0 : 𝔐.N) := (he_ex.choose_spec.2 0).mpr (.inl rfl)
theorem he_cons : He (cons b r) ↔ Hb b ∧ He r := by
  refine ((he_ex.choose_spec.2 _).trans (or_iff_right (cons_ne b r))).trans ?_
  rw [hd_cons, tl_cons]; rfl
theorem he_ne (h : R ≠ 0) (e1 : hd R = b) (e2 : tl R = r) : He R ↔ He (cons b r) := by
  rw [he_cons, ← e1, ← e2]
  exact (he_ex.choose_spec.2 R).trans (or_iff_right h)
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
def New (u b b' : 𝔐.N) : Prop := hd b' ≠ 0 ∧ fr b' < 3 ∧ (fr b' = fr b ∧ cC (mu V b') (mu V b) = .lt ∨ fr b' < fr b) ∧ Bd (mu V b') u ∧ Hb b'
/-- The hypothesis for the part t of the tree, at the places a of names with `Nm`. -/
def Low (W t : 𝔐.N) : Prop := ∀ a, Pn a → Q t (pl W a) ≠ 0 → cE (V (qq t (pl W a))) (V (pl W a)) = .lt ∧ Nm (qq t (pl W a))

section
variable (hb : Pn (t1 b) ∧ Pn (t2 b) ∧ Pn (t3 b)) (bd : Bd (mu V b) (V W))
include hb bd
theorem new1 (t0 : t1 t ≠ 0) (h : Low W (t1 t)) (m : Q (t1 t) (pl W (t1 b)) ≠ 0) : New (V W) b (u1 Q t W b) := by
  obtain ⟨l, n⟩ := h _ hb.1 m
  have e : u1 Q t W b = node (lb b) (qq (t1 t) (pl W (t1 b)) + 1) (t2 b) (t3 b) := by rw [u1, pd_Q t0 m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨hd_node_ne _ _ _ _, ?_, ?_, ?_, ?_⟩
  · simp only [fr, t1_node, t2_node, t3_node, succ_ne_zero, if_false]; split_ifs <;> omega
  · by_cases a0 : t1 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mu, t1_node, t2_node, t3_node]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨fun _ => ?_, bd'.2⟩
    by_cases a0 : t1 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact .inr ⟨pn_succ.mpr n, hb.2⟩
theorem new2 (t0 : t2 t ≠ 0) (h : Low W (t2 t)) (m : Q (t2 t) (pl W (t2 b)) ≠ 0) : New (V W) b (u2 Q t W b) := by
  obtain ⟨l, n⟩ := h _ hb.2.1 m
  have e : u2 Q t W b = node (lb b) (t1 b) (qq (t2 t) (pl W (t2 b)) + 1) (t3 b) := by rw [u2, pd_Q t0 m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨hd_node_ne _ _ _ _, ?_, ?_, ?_, ?_⟩
  · simp only [fr, t1_node, t2_node, t3_node, succ_ne_zero, if_false]; split_ifs <;> omega
  · by_cases a0 : t2 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mu, t1_node, t2_node, t3_node, ad_cmp]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨bd'.1, fun _ => ?_, bd'.2.2⟩
    by_cases a0 : t2 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.2.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact .inr ⟨hb.1, pn_succ.mpr n, hb.2.2⟩
theorem new3 (t0 : t3 t ≠ 0) (h : Low W (t3 t)) (m : Q (t3 t) (pl W (t3 b)) ≠ 0) : New (V W) b (u3 Q t W b) := by
  obtain ⟨l, n⟩ := h _ hb.2.2 m
  have e : u3 Q t W b = node (lb b) (t1 b) (t2 b) (qq (t3 t) (pl W (t3 b)) + 1) := by rw [u3, pd_Q t0 m]
  rw [e]
  have bd' := bd
  simp only [mu, ad_bd] at bd'
  refine ⟨hd_node_ne _ _ _ _, ?_, ?_, ?_, ?_⟩
  · simp only [fr, t1_node, t2_node, t3_node, succ_ne_zero, if_false]; split_ifs <;> omega
  · by_cases a0 : t3 b = 0
    · right; simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_true, if_false]; omega
    · left
      refine ⟨by simp only [fr, t1_node, t2_node, t3_node, a0, succ_ne_zero, if_false], ?_⟩
      rw [pl_ne a0] at l ⊢
      simp only [mu, t1_node, t2_node, t3_node, ad_cmp]
      exact ad_lt a0 l _
  · simp only [mu, ad_bd, t1_node, t2_node, t3_node, pd_succ]
    refine ⟨bd'.1, bd'.2.1, fun _ => ?_, bd_nil _⟩
    by_cases a0 : t3 b = 0
    · rw [a0, pl_zero] at l ⊢; exact l
    · rw [pl_ne a0] at l ⊢; exact cE_lt_trans l (bd'.2.2.1 a0)
  · simp only [Hb, t1_node, t2_node, t3_node]; exact .inr ⟨hb.1, hb.2.1, pn_succ.mpr n⟩
end

/-- The sums after one new box. -/
theorem A_put (n : New u b x) (r : 𝔐.N) {k : ℕ} (l : k < 4) : ∃ L, A k (cons x r) = insL L (A k r) ∧ ∀ y ∈ L, fr x = k ∧ y = at' (mE x) := by
  have f : fk x = fr x := fk_nd n.1
  by_cases h : fk x = k
  · exact ⟨[at' (mE x)], A_yes h, by simp [← f, h]⟩
  · exact ⟨[], A_no l h, by simp⟩
/-- **The sums after a box is replaced.** -/
theorem A_nx (n1 : New u b x) (n2 : New u b y) (n3 : New u b z) (r : 𝔐.N) {k : ℕ} (l : k < 4) :
    ∃ L, A k (cons x (cons y (cons z r))) = insL L (A k r) ∧ ∀ d ∈ L, ∃ b', New u b b' ∧ fr b' = k ∧ d = at' (mE b') := by
  obtain ⟨L3, e3, h3⟩ := A_put n3 r l
  obtain ⟨L2, e2, h2⟩ := A_put n2 (cons z r) l
  obtain ⟨L1, e1, h1⟩ := A_put n1 (cons y (cons z r)) l
  refine ⟨L1 ++ (L2 ++ L3), by rw [e1, e2, e3]; simp [insL], fun d hd => ?_⟩
  rcases List.mem_append.mp hd with hx | hx
  · exact ⟨_, n1, h1 d hx⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact ⟨_, n2, h2 d hx⟩
  · exact ⟨_, n3, h3 d hx⟩
theorem nf_new (n : New u b x) : Nf (cons x r) = Nf r := nf_no (by rw [fk_nd n.1]; have := n.2.1; omega)

/-! ### One step along the list -/

/-- What changes if an atom is taken away. -/
def Da (R R' : 𝔐.N) : Prop := Nf R' = Nf R ∧ Nc R' + 1 = Nc R ∧ Nb R' = Nb R ∧ A 1 R' = A 1 R ∧ A 2 R' = A 2 R ∧ cC (A 0 R') (A 0 R) = .lt ∧ He R'
theorem sig_da {n : ℕ} {g h : (Fin n → 𝔐.N) → 𝔐.N} (hg : Fn g) (hh : Fn h) : Sig0 𝔐 fun v => Da (g v) (h v) :=
  .and (Fn.eqF (fn_Nf.app1 hh) (fn_Nf.app1 hg)) (.and (Fn.eqF ((fn_Nc.app1 hh).add (.const _)) (fn_Nc.app1 hg)) (.and (Fn.eqF (fn_Nb.app1 hh) (fn_Nb.app1 hg))
    (.and (Fn.eqF ((fn_A 1).app1 hh) ((fn_A 1).app1 hg)) (.and (Fn.eqF ((fn_A 2).app1 hh) ((fn_A 2).app1 hg)) (.and ((ofn_cC.app2 ((fn_A 0).app1 hh) ((fn_A 0).app1 hg)).sig .lt) (sig_he.ap1 hh))))))
theorem Eqv.da {R'' : 𝔐.N} (E : Eqv R R'') : Da R x ↔ Da R'' x := by simp only [Da, E.f, E.c, E.b, E.a]
theorem downA {F : 𝔐.N → 𝔐.N} (T : Tail F t W) (ta : hd t = 0) (l : R ≤ W) (h : F R ≠ 0) (he : He R) : Da R (pd (F R)) := by
  revert l h he
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → He R → Da R (pd (F R))) (.imp (Fn.leF (.var 0) (.const _)) (.imp (Fn.eqF T.fn (.const _)).not (.imp sig_he (sig_da (.var 0) (Fn.pd T.fn))))) (fun R ih l h he => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  obtain ⟨b, r, E, e1, e2⟩ := list_eq R0
  have lr : r < R := by rw [← e2]; exact tl_lt R0
  rw [he_ne R0 e1 e2] at he
  obtain ⟨hb, he'⟩ := he_cons.mp he
  by_cases g : Ht Q t W (hd R)
  · rw [T.hit R l R0 g, pd_succ, nx_at ta, e2]
    rw [ht_at ta, e1] at g
    have b0 : hd b = 0 := by rw [g]; exact ta
    have f := fk_at b0
    rw [E.da]
    exact ⟨(nf_no (by omega)).symm, (nc_yes b0).symm, (nb_no (.inl b0)).symm, (A_no (by omega) (by omega)).symm, (A_no (by omega) (by omega)).symm, by rw [A_yes f]; exact lt_ins _ _, he'⟩
  · obtain ⟨a, k⟩ := T.miss R l R0 g h
    rw [e2] at a k
    rw [k, pd_succ, e1]
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih r lr (lr.le.trans l) a he'
    rw [E.da]
    have a {i : ℕ} (i4 : i < 4) (s : A i (pd (F r)) = A i r) : A i (cons b (pd (F r))) = A i (cons b r) := by
      by_cases f : fk b = i
      · rw [A_yes f, A_yes f, s]
      · rw [A_no i4 f, A_no i4 f, s]
    refine ⟨?_, ?_, ?_, a (by omega) i4, a (by omega) i5, ?_, he_cons.mpr ⟨hb, i7⟩⟩
    · by_cases f : fk b = 3
      · rw [nf_yes f, nf_yes f, i1]
      · rw [nf_no f, nf_no f, i1]
    · by_cases f : hd b = 0
      · rw [nc_yes f, nc_yes f, i2]
      · rw [nc_no f, nc_no f, i2]
    · by_cases f : hd b = 0 ∨ fk b = 3
      · rw [nb_no f, nb_no f, i3]
      · rw [nb_yes (fun c => f (.inl c)) (fun c => f (.inr c)), nb_yes (fun c => f (.inl c)) (fun c => f (.inr c)), i3]
    · by_cases f : fk b = 0
      · rw [A_yes f, A_yes f, ins_cmp]; exact i6
      · rw [A_no (by omega) f, A_no (by omega) f]; exact i6

/-- What changes if a box with places is replaced, with a bound u: a box with three free places goes; or for one l < 3 the sum A_l gets smaller, those above stay, and those below keep their atoms below u. -/
def Dn (u R R' : 𝔐.N) : Prop := He R' ∧ ((Nf R' + 1 = Nf R ∧ ∀ k, k < 3 → Bd (A k R') u) ∨
  (Nf R' = Nf R ∧ Nb R ≠ 0 ∧ ∃ l, l < 3 ∧ (∀ k, k < 3 → l < k → A k R' = A k R) ∧ cC (A l R') (A l R) = .lt ∧ (∀ k, k < 3 → k < l → Bd (A k R') u)))
theorem sig_dn {n : ℕ} {f g h : (Fin n → 𝔐.N) → 𝔐.N} (hf : Fn f) (hg : Fn g) (hh : Fn h) : Sig0 𝔐 fun v => Dn (f v) (g v) (h v) := by
  unfold Dn
  refine .and (sig_he.ap1 hh) (.or (.and (Fn.eqF ((fn_Nf.app1 hh).add (.const _)) (fn_Nf.app1 hg)) (sig_allO (fun k => sig_bd.ap2 ((fn_A k).app1 hh) hf) 3))
    (.and (Fn.eqF (fn_Nf.app1 hh) (fn_Nf.app1 hg)) (.and (Fn.eqF (fn_Nb.app1 hg) (.const _)).not ?_)))
  refine sig_exO (P := fun l v => (∀ k, k < 3 → l < k → A k (h v) = A k (g v)) ∧ cC (A l (h v)) (A l (g v)) = .lt ∧ (∀ k, k < 3 → k < l → Bd (A k (h v)) (f v))) (fun l => ?_) 3
  exact .and (sig_allO (fun k => (sig_out _).imp (((fn_A k).app1 hh).eqF ((fn_A k).app1 hg))) 3) (.and ((ofn_cC.app2 ((fn_A l).app1 hh) ((fn_A l).app1 hg)).sig .lt) (sig_allO (fun k => (sig_out _).imp (sig_bd.ap2 ((fn_A k).app1 hh) hf)) 3))

theorem Eqv.dn {R'' : 𝔐.N} (E : Eqv R R'') : Dn u R x ↔ Dn u R'' x := by simp only [Dn, E.f, E.b, E.a]
theorem downN {F : 𝔐.N → 𝔐.N} (T : Tail F t W) (tn : hd t ≠ 0) (v0 : V W ≠ 0) (t0 : t1 t ≠ 0 ∧ t2 t ≠ 0 ∧ t3 t ≠ 0) (L1 : Low W (t1 t)) (L2 : Low W (t2 t)) (L3 : Low W (t3 t))
    (l : R ≤ W) (h : F R ≠ 0) (he : He R) (bd : ∀ k, k < 3 → Bd (A k R) (V W)) : Dn (V W) R (pd (F R)) := by
  revert l h he bd
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → He R → (∀ k, k < 3 → Bd (A k R) (V W)) → Dn (V W) R (pd (F R)))
    (.imp (Fn.leF (.var 0) (.const _)) (.imp (Fn.eqF T.fn (.const _)).not (.imp sig_he (.imp (sig_allO (fun k => sig_bd.ap2 (fn_A k) (.const _)) 3) (sig_dn (.const _) (.var 0) (Fn.pd T.fn)))))) (fun R ih l h he bd => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  obtain ⟨b, r, E, e1, e2⟩ := list_eq R0
  have lr : r < R := by rw [← e2]; exact tl_lt R0
  rw [he_ne R0 e1 e2] at he; simp only [E.a] at bd
  obtain ⟨hb, he'⟩ := he_cons.mp he
  have bd' (k : ℕ) (l : k < 3) : Bd (A k r) (V W) := by
    have := bd k l
    by_cases f : fk b = k
    · rw [A_yes f] at this; exact (bd_ins.mp this).2
    · rwa [A_no (by omega) f] at this
  by_cases g : Ht Q t W (hd R)
  · rw [T.hit R l R0 g, pd_succ, nx_nd tn, e1, e2]
    rw [ht_nd tn, e1] at g
    obtain ⟨b0, g0, g1, g2, g3⟩ := g
    have f := fk_nd b0
    have hb := hb.resolve_left b0
    have mb : muk V b = mu V b := if_neg b0
    -- the atoms of the box are below V(W)
    have bm : Bd (mu V b) (V W) := by
      by_cases f3 : fr b = 3
      · obtain ⟨c1, c2, c3⟩ := fr3 f3
        rw [mu, c1, c2, c3, ad_zero, ad_zero, ad_zero]; exact bd_nil _
      · have fl := fr_le b
        have := bd (fr b) (by omega)
        rw [A_yes f, mE, mb] at this
        exact (bd_V v0 _).mpr (cT_lt.mp (bd_ins.mp this).1)
    have n1 := new1 (t := t) hb bm t0.1 L1 g1
    have n2 := new2 (t := t) hb bm t0.2.1 L2 g2
    have n3 := new3 (t := t) hb bm t0.2.2 L3 g3
    rw [E.dn]
    refine ⟨he_cons.mpr ⟨n1.2.2.2.2, he_cons.mpr ⟨n2.2.2.2.2, he_cons.mpr ⟨n3.2.2.2.2, he'⟩⟩⟩, ?_⟩
    have nf : Nf (cons (u1 Q t W b) (cons (u2 Q t W b) (cons (u3 Q t W b) r))) = Nf r := by rw [nf_new n1, nf_new n2, nf_new n3]
    have low {k : ℕ} (k3 : k < 3) : Bd (A k (cons (u1 Q t W b) (cons (u2 Q t W b) (cons (u3 Q t W b) r)))) (V W) := by
      obtain ⟨L, eL, hL⟩ := A_nx n1 n2 n3 r (k := k) (by omega)
      rw [eL]
      refine bd_insL L (fun x hx => ?_) (bd' k k3)
      obtain ⟨b', n, -, rfl⟩ := hL x hx
      rw [cT_lt, mE, muk, if_neg n.1]; exact (bd_V v0 _).mp n.2.2.2.1
    rw [nf]
    by_cases f3 : fr b = 3
    · left; exact ⟨(nf_yes (f.trans f3)).symm, fun k => low⟩
    · right
      have fl := fr_le b
      refine ⟨(nf_no (by omega)).symm, by rw [nb_yes b0 (by omega)]; exact succ_ne_zero _, fr b, by omega, fun k k3 kl => ?_, ?_, fun k k3 _ => low k3⟩
      · obtain ⟨L, eL, hL⟩ := A_nx n1 n2 n3 r (k := k) (by omega)
        have : L = [] := by
          rcases L with _ | ⟨x, L⟩
          · rfl
          · obtain ⟨b', ⟨-, -, c, -⟩, f', -⟩ := hL x (by simp); omega
        rw [eL, this, A_no (by omega) (by omega)]; rfl
      · obtain ⟨L, eL, hL⟩ := A_nx n1 n2 n3 r (k := fr b) (by omega)
        rw [eL, A_yes f]
        refine insL_lt L _ _ fun x hx => ?_
        obtain ⟨b', ⟨c0, -, c, -⟩, f', rfl⟩ := hL x hx
        rw [cT_lt, mE, mE, muk, muk, if_neg c0, if_neg b0, cE_gE]
        exact (c.resolve_right (by omega)).2
  · obtain ⟨a, k⟩ := T.miss R l R0 g h
    rw [e2] at a k
    rw [k, pd_succ, e1, E.dn]
    obtain ⟨hr, i⟩ := ih r lr (lr.le.trans l) a he' bd'
    refine ⟨he_cons.mpr ⟨hb, hr⟩, ?_⟩
    have nf {x y : 𝔐.N} (n : x + 1 = y) (c : Nf (pd (F r)) = x) (c' : Nf r = y) : Nf (cons b (pd (F r))) + 1 = Nf (cons b r) := by
      by_cases f : fk b = 3
      · rw [nf_yes f, nf_yes f, c, c', n]
      · rw [nf_no f, nf_no f, c, c', n]
    have low {k : ℕ} (k3 : k < 3) (s : Bd (A k (pd (F r))) (V W)) : Bd (A k (cons b (pd (F r)))) (V W) := by
      by_cases f : fk b = k
      · have := bd k k3
        rw [A_yes f] at this ⊢; exact bd_ins.mpr ⟨(bd_ins.mp this).1, s⟩
      · rwa [A_no (by omega) f]
    rcases i with ⟨i1, i2⟩ | ⟨i1, i2, m, m3, k1, k2, k3⟩
    · left; exact ⟨nf i1 rfl rfl, fun k k3 => low k3 (i2 k k3)⟩
    · right
      refine ⟨?_, ?_, m, m3, fun k k4 kl => ?_, ?_, fun k k4 kl => low k4 (k3 k k4 kl)⟩
      · by_cases f : fk b = 3
        · rw [nf_yes f, nf_yes f, i1]
        · rw [nf_no f, nf_no f, i1]
      · by_cases f : hd b = 0 ∨ fk b = 3
        · rw [nb_no f]; exact i2
        · rw [nb_yes (fun c => f (.inl c)) (fun c => f (.inr c))]; exact succ_ne_zero _
      · by_cases f : fk b = k
        · rw [A_yes f, A_yes f, k1 k k4 kl]
        · rw [A_no (by omega) f, A_no (by omega) f, k1 k k4 kl]
      · by_cases f : fk b = m
        · rw [A_yes f, A_yes f, ins_cmp]; exact k2
        · rw [A_no (by omega) f, A_no (by omega) f]; exact k2

/-! ### From the sums to the values -/

theorem om_lt (h : j + 1 < sig4) : cE (om j) (om (j + 1)) = .lt := by
  obtain ⟨c1, c2, c3⟩ := three_ne (𝔐 := 𝔐)
  have o0 : om (0 : 𝔐.N) = 0 := if_pos rfl
  have o1 : om (1 : 𝔐.N) = w0 := by rw [om, if_neg one_ne, if_pos rfl]
  have o2 : om (1 + 1 : 𝔐.N) = w1 := by rw [om, if_neg two_ne.1, if_neg two_ne.2, if_pos rfl]
  have o3 : om (1 + 1 + 1 : 𝔐.N) = w2 := by rw [om, if_neg c1, if_neg c2, if_neg c3]
  have up {s s' : 𝔐.N} (k : cC s s' = .lt) : cE (mv sig4 0 0 s) (mv sig4 0 0 s') = .lt := by
    rw [cE_ne (mv_ne _ _ _ _) (mv_ne _ _ _ _)]
    simp only [hd_mv, lt_irrefl, if_false, t1_mv, t2_mv, t3_mv, cE_refl, sel_eq]; exact k
  rcases lt4 ((lt_succ_self j).trans h) with rfl | rfl | rfl | rfl
  · rw [o0, _root_.zero_add, o1]; exact cE_seed (mv_ne _ _ _ _)
  · rw [o1, o2]; exact up (cC_zero (tm_ne _ _ _))
  · rw [o2, o3]
    refine up ?_
    change cC (cons (at' 0) 0) (cons (at' 0) (cons (at' 0) 0)) = .lt
    rw [Wob.cC_cons, Wob.cT_refl, sel_eq]; exact cC_zero (cons_ne _ _)
  · exact absurd h (lt_irrefl _)

/-- A name with a tree in its set has a value above the seed. -/
theorem V_of_mem (ht' : Tr sig4 sig4 t) (n : Nm W) (m : Q t W ≠ 0) : V W ≠ 0 := by
  rcases n.2 with h | ⟨h, b, -⟩
  · rw [VF h]; exact mv_ne _ _ _ _
  rw [VF4 (by rw [h]; exact lt_irrefl _)]
  refine (om_ne ?_).1
  revert ht' m
  refine strong1 (R := fun t => Tr sig4 sig4 t → Q t W ≠ 0 → Nc W ≠ 0) (by rdd [(sig_tr (P := sig4) (Q := sig4)).ap1, fn_Q.app2]) (fun t ih ht' m => ?_) t
  rcases tr_cases ht' with ⟨i, -, rfl⟩ | ⟨j, x, y, z, -, hx, -, -, rfl⟩
  · exact cnt_mb sig_pa (Q_atom.mp m) (hd_atom i)
  · obtain ⟨c, mc, c0, -, g, -⟩ := Q_node.mp m
    have f : fk c = 3 := by
      by_contra f
      exact cnt_mb sig_pb mc ⟨c0, f⟩ b
    rw [fk_nd c0] at f
    rw [(fr3 f).1, pl_zero] at g
    exact ih x (lt_node _ _ _ _).1 hx g

section
variable {W' : 𝔐.N}
theorem s3e (h : Nf W < sig4) (u : 𝔐.N) : S3 cE (V W) u = cC (A 0 W) (cons (at' u) 0) := (s3_bd _ u).trans (by rw [VF h, t3_mv])
/-- Two values of the same stage. -/
theorem same (h : Nf W < sig4) (e : Nf W' = Nf W) (c : sel (cC (A 2 W') (A 2 W)) (S2 cE (V W') (V W)) (sel (cC (A 1 W') (A 1 W)) (cC (A 0 W') (cons (at' (V W)) 0)) (cC (A 0 W') (A 0 W)) .gt) .gt = .lt) : cE (V W') (V W) = .lt := by
  have h' : Nf W' < sig4 := by rw [e]; exact h
  rw [cE_ne (by rw [VF h']; exact mv_ne _ _ _ _) (by rw [VF h]; exact mv_ne _ _ _ _)]
  have g : hd (V W') = hd (V W) := by rw [VF h, VF h', hd_mv, hd_mv, e]
  simp only [g, lt_irrefl, if_false, s2, s3, s3e h']
  simp only [show t1 (V W) = gE (A 2 W) by rw [VF h, t1_mv], show t1 (V W') = gE (A 2 W') by rw [VF h', t1_mv], show t2 (V W) = gE (A 1 W) by rw [VF h, t2_mv], show t2 (V W') = gE (A 1 W') by rw [VF h', t2_mv],
    show t3 (V W) = A 0 W by rw [VF h, t3_mv], show t3 (V W') = A 0 W' by rw [VF h', t3_mv], cE_gE]
  revert c
  cases cC (A 2 W') (A 2 W) <;> simp
  cases cC (A 1 W') (A 1 W) <;> simp
/-- A value of a smaller stage. -/
theorem less (v0 : V W ≠ 0) (h' : Nf W' < sig4) (l : Nf W' < hd (V W)) (b : ∀ k, k < 3 → Bd (A k W') (V W)) : cE (V W') (V W) = .lt := by
  rw [cE_ne (by rw [VF h']; exact mv_ne _ _ _ _) v0, if_pos (by rw [VF h', hd_mv]; exact l)]
  simp only [s1, S1, S2, s3e h']
  rw [show t1 (V W') = gE (A 2 W') by rw [VF h', t1_mv], show t2 (V W') = gE (A 1 W') by rw [VF h', t2_mv], (bd_V v0 _).mp (b 2 (by omega)), (bd_V v0 _).mp (b 1 (by omega)), sel_lt, sel_lt]; exact b 0 (by omega)

theorem V_downA (n : Nm W) (h : Da W W') : cE (V W') (V W) = .lt ∧ Nm W' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases n.2 with k | ⟨k, k1, k2⟩
  · refine ⟨same k h1 ?_, h7, .inl (by rw [h1]; exact k)⟩
    rw [h4, h5, cC_refl, cC_refl, sel_eq, sel_eq]; exact h6
  · refine ⟨?_, h7, .inr ⟨h1.trans k, h3.trans k1, ?_⟩⟩
    · rw [VF4 (by rw [h1, k]; exact lt_irrefl _), VF4 (by rw [k]; exact lt_irrefl _), ← h2]; exact om_lt (by rw [h2]; exact k2)
    · exact (lt_succ_self _).trans (by rw [h2]; exact k2)
theorem V_downN (n : Nm W) (v0 : V W ≠ 0) (h : Dn (V W) W W') : cE (V W') (V W) = .lt ∧ Nm W' := by
  obtain ⟨he, ⟨h1, h2⟩ | ⟨h1, h2, l, l3, up, lt, dn⟩⟩ := h
  · have lt : Nf W' < Nf W := by rw [← h1]; exact lt_succ_self _
    have e : hd (V W) = Nf W := by
      rcases n.2 with k | ⟨k, -, -⟩
      · rw [VF k, hd_mv]
      · have nl : ¬ Nf W < sig4 := by rw [k]; exact lt_irrefl _
        rw [VF4 nl] at v0 ⊢
        rw [(om_ne fun c => v0 (by rw [c, om, if_pos rfl])).2, k]
    have h' : Nf W' < sig4 := lt.trans_le (n.2.elim le_of_lt fun k => k.1.le)
    exact ⟨less v0 h' (by rw [e]; exact lt) h2, he, .inl h'⟩
  · rcases n.2 with k | ⟨-, k, -⟩
    swap; · exact absurd k h2
    refine ⟨same k h1 ?_, he, .inl (by rw [h1]; exact k)⟩
    have h' : Nf W' < sig4 := by rw [h1]; exact k
    have h0 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    rcases h0 with rfl | rfl | rfl
    · rw [up 1 (by omega) (by omega), up 2 (by omega) (by omega), cC_refl, cC_refl, sel_eq, sel_eq]; exact lt
    · rw [up 2 (by omega) (by omega), cC_refl, lt, sel_eq, sel_lt]; exact dn 0 (by omega) (by omega)
    · rw [lt, sel_lt, S2, show t2 (V W') = gE (A 1 W') by rw [VF h', t2_mv], (bd_V v0 _).mp (dn 1 (by omega) (by omega)), sel_lt, s3e h']; exact dn 0 (by omega) (by omega)
end

/-- **V(W/t) < V(W)**, and W/t is again such a name. -/
theorem V_quoT (ht' : Tr sig4 sig4 t) (m : Q t W ≠ 0) (n : Nm W) : cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W) := by
  revert ht' m n
  refine strong2 (R := fun t W => Tr sig4 sig4 t → Q t W ≠ 0 → Nm W → cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W))
    (.imp ((sig_tr (P := sig4) (Q := sig4)).ap1 (.var 0)) (.imp (Fn.eqF fn_Q (.const _)).not (.imp (sig_nm.ap1 (.var 1)) (.and ((ofn_cE.app2 (fn_V.app1 fn_qq) (fn_V.app1 (.var 1))).sig .lt) (sig_nm.ap1 fn_qq)))))
    (fun t ih W ht' m n => ?_) t W
  have v0 := V_of_mem ht' n m
  obtain ⟨F, T⟩ := tail_ex (tr_ne ht') W
  rw [T.quo]
  rcases tr_cases ht' with ⟨i, -, rfl⟩ | ⟨j, x, y, z, -, hx, hy, hz, rfl⟩
  · exact V_downA n (downA T (hd_atom i) le_rfl (T.mem.mp m) n.1)
  obtain ⟨l1, l2, l3⟩ := lt_node j x y z
  have low {s : 𝔐.N} (l : s < node j x y z) (hs : Tr sig4 sig4 s) : Low W s := fun a pa mm => ih s l _ hs mm (nm_pl n pa)
  refine V_downN n v0 (downN T (hd_node_ne _ _ _ _) v0 ?_ ?_ ?_ ?_ le_rfl (T.mem.mp m) n.1 fun k l => bd_A n.2 v0 l) <;> simp only [t1_node, t2_node, t3_node]
  · exact ⟨tr_ne hx, tr_ne hy, tr_ne hz⟩
  · exact low l1 hx
  · exact low l2 hy
  · exact low l3 hz

/-! ### The first step -/

/-- With only atoms and boxes with three free places in R, one of these boxes goes. -/
theorem down0 {F : 𝔐.N → 𝔐.N} (T : Tail F t W) (tn : hd t ≠ 0) (t0 : t1 t ≠ 0 ∧ t2 t ≠ 0 ∧ t3 t ≠ 0) (L1 : Q (t1 t) W ≠ 0 → Nm (qq (t1 t) W)) (L2 : Q (t2 t) W ≠ 0 → Nm (qq (t2 t) W)) (L3 : Q (t3 t) W ≠ 0 → Nm (qq (t3 t) W))
    (l : R ≤ W) (h : F R ≠ 0) (he : He R) (nb : Nb R = 0) : Nf (pd (F R)) + 1 = Nf R ∧ He (pd (F R)) := by
  revert l h he nb
  refine strong1 (R := fun R => R ≤ W → F R ≠ 0 → He R → Nb R = 0 → Nf (pd (F R)) + 1 = Nf R ∧ He (pd (F R)))
    (.imp (Fn.leF (.var 0) (.const _)) (.imp (Fn.eqF T.fn (.const _)).not (.imp sig_he (.imp (Fn.eqF fn_Nb (.const _)) (.and (Fn.eqF ((fn_Nf.app1 (Fn.pd T.fn)).add (.const _)) fn_Nf) (sig_he.ap1 (Fn.pd T.fn))))))) (fun R ih l h he nb => ?_) R
  by_cases R0 : R = 0
  · rw [R0, T.nil] at h; exact absurd rfl h
  obtain ⟨b, r, E, e1, e2⟩ := list_eq R0
  have lr : r < R := by rw [← e2]; exact tl_lt R0
  rw [he_ne R0 e1 e2] at he; rw [E.b] at nb
  obtain ⟨hb, he'⟩ := he_cons.mp he
  have k : hd b = 0 ∨ fk b = 3 := by
    by_contra k
    rw [nb_yes (fun c => k (.inl c)) (fun c => k (.inr c))] at nb; exact succ_ne_zero _ nb
  rw [nb_no k] at nb
  by_cases g : Ht Q t W (hd R)
  · rw [T.hit R l R0 g, pd_succ, nx_nd tn, e1, e2]
    rw [ht_nd tn, e1] at g
    obtain ⟨b0, g0, g1, g2, g3⟩ := g
    have f := k.resolve_left b0
    obtain ⟨c1, c2, c3⟩ := fr3 ((fk_nd b0).symm.trans f)
    rw [c1, pl_zero] at g1; rw [c2, pl_zero] at g2; rw [c3, pl_zero] at g3
    have q1 : u1 Q t W b = node (lb b) (qq (t1 t) W + 1) 0 0 := by rw [u1, c1, c2, c3, pl_zero, pd_Q t0.1 g1]
    have q2 : u2 Q t W b = node (lb b) 0 (qq (t2 t) W + 1) 0 := by rw [u2, c1, c2, c3, pl_zero, pd_Q t0.2.1 g2]
    have q3 : u3 Q t W b = node (lb b) 0 0 (qq (t3 t) W + 1) := by rw [u3, c1, c2, c3, pl_zero, pd_Q t0.2.2 g3]
    have no {x y z : 𝔐.N} (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : fk (node (lb b) x y z) ≠ 3 := fun c => by
      rw [fk_nd (hd_node_ne _ _ _ _)] at c
      have := fr3 c
      simp only [t1_node, t2_node, t3_node] at this; tauto
    rw [q1, q2, q3, nf_no (no (.inl (succ_ne_zero _))), nf_no (no (.inr (.inl (succ_ne_zero _)))), nf_no (no (.inr (.inr (succ_ne_zero _)))), E.f, nf_yes f]
    refine ⟨rfl, he_cons.mpr ⟨.inr ?_, he_cons.mpr ⟨.inr ?_, he_cons.mpr ⟨.inr ?_, he'⟩⟩⟩⟩ <;> simp only [t1_node, t2_node, t3_node]
    · exact ⟨pn_succ.mpr (L1 g1), pn_zero, pn_zero⟩
    · exact ⟨pn_zero, pn_succ.mpr (L2 g2), pn_zero⟩
    · exact ⟨pn_zero, pn_zero, pn_succ.mpr (L3 g3)⟩
  · obtain ⟨a, k'⟩ := T.miss R l R0 g h
    rw [e2] at a k'
    rw [k', pd_succ, e1, E.f]
    obtain ⟨i1, i2⟩ := ih r lr (lr.le.trans l) a he' nb
    refine ⟨?_, he_cons.mpr ⟨hb, i2⟩⟩
    by_cases f : fk b = 3
    · rw [nf_yes f, nf_yes f, i1]
    · rw [nf_no f, nf_no f, i1]
theorem fb_f (j : 𝔐.N) : fk (fb j) = 3 := by rw [fb, fk_nd (hd_node_ne _ _ _ _)]; simp [fr]
theorem hb_fb (j : 𝔐.N) : Hb (fb j) := by simp only [Hb, fb, t1_node, t2_node, t3_node]; exact .inr ⟨pn_zero, pn_zero, pn_zero⟩
theorem hb_atom (i : 𝔐.N) : Hb (atom i) := .inl (hd_atom i)
theorem fk_atom (i : 𝔐.N) : fk (atom i) ≠ 3 := by rw [fk_at (hd_atom i)]; omega
theorem top_num : Nf (topT : 𝔐.N) = sig4 ∧ Nc (topT : 𝔐.N) = sig4 ∧ Nb (topT : 𝔐.N) = 0 ∧ He (topT : 𝔐.N) := by
  have n (j : 𝔐.N) : hd (fb j) ≠ 0 := hd_node_ne j 0 0 0
  have z : Nf (0 : 𝔐.N) = 0 ∧ Nc (0 : 𝔐.N) = 0 ∧ Nb (0 : 𝔐.N) = 0 := ⟨cnt_nil sig_pf, cnt_nil sig_pa, cnt_nil sig_pb⟩
  unfold topT topF
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nf_no (fk_atom _), nf_no (fk_atom _), nf_no (fk_atom _), nf_no (fk_atom _), nf_yes (fb_f _), nf_yes (fb_f _), nf_yes (fb_f _), nf_yes (fb_f _), z.1, _root_.zero_add]; rfl
  · rw [nc_yes (hd_atom _), nc_yes (hd_atom _), nc_yes (hd_atom _), nc_yes (hd_atom _), nc_no (n _), nc_no (n _), nc_no (n _), nc_no (n _), z.2.1, _root_.zero_add]; rfl
  · rw [nb_no (.inl (hd_atom _)), nb_no (.inl (hd_atom _)), nb_no (.inl (hd_atom _)), nb_no (.inl (hd_atom _)), nb_no (.inr (fb_f _)), nb_no (.inr (fb_f _)), nb_no (.inr (fb_f _)), nb_no (.inr (fb_f _)), z.2.2]
  · simp only [he_cons]; exact ⟨hb_atom _, hb_atom _, hb_atom _, hb_atom _, hb_fb _, hb_fb _, hb_fb _, hb_fb _, he_nil⟩
/-- **The quotients of the name of all trees are names of this kind.** -/
theorem nm_topT (h : Tr sig4 sig4 t) : Nm (qq t topT) := by
  revert h
  refine strong1 (R := fun t => Tr sig4 sig4 t → Nm (qq t topT)) (.imp (sig_tr (P := sig4) (Q := sig4)) (sig_nm.ap1 (fn_qq.app2 (.var 0) (.const _)))) (fun t ih h => ?_) t
  obtain ⟨F, T⟩ := tail_ex (tr_ne h) topT
  have m := T.mem.mp (mem_topT h)
  obtain ⟨a1, a2, a3, a4⟩ := top_num (𝔐 := 𝔐)
  rw [T.quo]
  rcases tr_cases h with ⟨i, -, rfl⟩ | ⟨j, x, y, z, -, hx, hy, hz, rfl⟩
  · obtain ⟨h1, h2, h3, -, -, -, h7⟩ := downA T (hd_atom i) le_rfl m a4
    exact ⟨h7, .inr ⟨h1.trans a1, h3.trans a3, by rw [← a2, ← h2]; exact lt_succ_self _⟩⟩
  · obtain ⟨l1, l2, l3⟩ := lt_node j x y z
    have k := down0 T (hd_node_ne _ _ _ _) (by simp only [t1_node, t2_node, t3_node]; exact ⟨tr_ne hx, tr_ne hy, tr_ne hz⟩)
      (by simp only [t1_node]; exact fun _ => ih x l1 hx) (by simp only [t2_node]; exact fun _ => ih y l2 hy) (by simp only [t3_node]; exact fun _ => ih z l3 hz) le_rfl m a4 a3
    exact ⟨k.2, .inl (by rw [← a1, ← k.1]; exact lt_succ_self _)⟩

/-! ### The values are in K⁺ -/

theorem kps_at : Kps (cons (at' d) s) ↔ (s = 0 ∨ Wob.cT (hd s) (at' d) ≠ .gt) ∧ Kp d ∧ Kps s := by
  rw [kps_iff, Wob.ST_cT, tl_cons, hd_cons]
  have o : op (cons (at' d) s) = d + 1 := by simp [op, at']
  have e : cons (at' d) s = tm (d + 1) 0 s := rfl
  rw [ato, o, pd_succ]
  have c := succ_ne_zero d
  exact ⟨fun h => ((h.resolve_left (cons_ne _ _)).2).2, fun h => .inr ⟨c, e, h⟩⟩
theorem kps_ins (h : Kp d) (k : Kps s) : Kps (ins (at' d) s) := by
  refine strong1 (R := fun s => Kps s → Kps (ins (at' d) s)) (by rdd [sig_kps.ap1, fn_ins.app2]) (fun s ih k => ?_) s k
  by_cases s0 : s = 0
  · rw [s0, ins_nil]; exact kps_at.mpr ⟨.inl rfl, h, kps_nil⟩
  by_cases c : Wob.cT (at' d) (hd s) = .gt
  · rw [ins_gt s0 c]; exact kps_at.mpr ⟨.inr (by rw [cT_swap, c]; simp), h, k⟩
  · obtain ⟨o, e, b, a1, a2⟩ := (kps_iff.mp k).resolve_left s0
    have eh : hd s = at' (ato s) := by
      have : hd s = cons (op s) 0 := by conv_lhs => rw [e]
                                        simp [tm]
      rw [this, at', ato, pd_add o]
    rw [ins_le s0 c, eh, kps_at]
    refine ⟨.inr ?_, a1, ih _ (tl_lt s0) a2⟩
    rw [← eh]
    rcases hd_ins (at' d) (tl s) with q | ⟨n, q⟩ <;> rw [q]
    · exact c
    · rw [← Wob.ST_cT]; exact b.resolve_left n
theorem kp_gE (h : Kps s) : Kp (gE s) := kp_mv s4_pos kp_seed kp_seed h
theorem kp_om (j : 𝔐.N) : Kp (om j) := by
  unfold om; split_ifs
  · exact kp_seed
  · exact kp_wm (.inl rfl)
  · exact kp_wm (.inr (.inl rfl))
  · exact kp_wm (.inr (.inr rfl))
/-- **The values are in K⁺.** -/
theorem kp_V (W : 𝔐.N) : (∀ k, k < 4 → Kps (A k W)) ∧ Kp (V W) := by
  refine strong1 (R := fun W => (∀ k, k < 4 → Kps (A k W)) ∧ Kp (V W)) (.and (sig_allO (fun k => sig_kps.ap1 (fn_A k)) 4) (sig_kp.ap1 fn_V)) (fun W ih => ?_) W
  have a (k : ℕ) (k4 : k < 4) : Kps (A k W) := by
    by_cases W0 : W = 0
    · subst W0
      have h0 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      obtain ⟨a0, a1, a2, a3⟩ := A_nil (𝔐 := 𝔐)
      rcases h0 with rfl | rfl | rfl | rfl
      · rw [a0]; exact kps_at.mpr ⟨.inl rfl, kp_seed, kps_nil⟩
      · rw [a1]; exact kps_nil
      · rw [a2]; exact kps_nil
      · rw [a3]; exact kps_nil
    · have i := (ih _ (tl_lt W0)).1 k k4
      rw [A_ne W0 k4]; split_ifs with f
      · have d {a s : 𝔐.N} (l : a ≤ hd W) (h : Kps s) : Kps (ad V a s) := by
          by_cases a0 : a = 0
          · rwa [a0, ad_zero]
          · rw [ad_ne a0]; exact kps_ins (ih _ ((pd_lt a0).trans (l.trans_lt (hd_lt W0)))).2 h
        refine kps_ins (kp_gE ?_) i
        unfold muk; split_ifs
        · exact kps_nil
        · exact d (t1_le _) (d (t2_le _) (d (t3_le _) kps_nil))
      · exact i
  refine ⟨a, ?_⟩
  by_cases h : Nf W < sig4
  · rw [VF h]; exact kp_mv h (kp_gE (a 2 (by omega))) (kp_gE (a 1 (by omega))) (a 0 (by omega))
  · rw [VF4 h]; exact kp_om _

end LogicUnity.CrossRepo.WeakBase.Wob.Ktu
