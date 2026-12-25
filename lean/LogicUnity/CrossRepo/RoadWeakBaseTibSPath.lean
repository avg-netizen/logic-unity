import LogicUnity.CrossRepo.RoadWeakBaseTibSDesc
import LogicUnity.CrossRepo.RoadWeakBaseSoundPath

/-!
# WEAK BASE, the system S + TI along canonical codes, with clauses for the order: the reduction along false formulas, in every model of RCA₀

`RoadWeakBaseTibCPath` for the system of `RoadWeakBaseRasDrv`, with transfinite induction along each canonical code; the same names, in the namespace `Ras.Tib`.
* **`safe_desc`**: a derivation whose end sequent lies in W 0, W a set of false formulas, gives a descent of heights; the expression of the number i has at most 2^(k^(i+1)) symbols.
* **`no_safe`**: by the finite form of Kruskal's theorem for the terms over c, g, f (`Fin3 Tgf`) there is no such derivation. **`s_of_ftm`**: in particular none of the empty sequent.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ras.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero pw_succ pw_one pw_add pw_mul one_le_pw pw_le pw_base lt_pw mx_zero)
open LogicUnity.CrossRepo.WeakBase.Gts.Fns (bB cz bd VV oneR oneB le_VV qd qd_mono kk two_step)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3)
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf)
open LogicUnity.CrossRepo.WeakBase.Sound (pick_ex)
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Sets of false formulas -/

/-- The conditions on a set of false formulas, with a bound S for the numbers that were put in, and constants p, C for the number of the part of a conjunction. -/
structure Cls (p C : 𝔐.N) (W : 𝔐.N → 𝔐.N → Prop) : Prop where
  mono {S S' X : 𝔐.N} : S ≤ S' → W S X → W S' X
  ntru {S X : 𝔐.N} : W S X → ¬ Tru X
  cj {S P : 𝔐.N} : W S P → Cj P → ∃ m, m ≤ pw (S + p) C ∧ W (S + m) (Sub P m)
  dj {S P : 𝔐.N} : W S P → Dj P → ∀ m, W (S + m) (Sub P m)
/-- **A set of false formulas.** -/
structure Safe (p C : 𝔐.N) (W : 𝔐.N → 𝔐.N → Prop) : Prop extends Cls p C W where
  sig : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => W (v 0) (v 1)

/-! ### The arithmetic of one step -/

section
variable {p C D R S V : 𝔐.N}
/-- (S + p)^C is at most the bound for the values, if D is large. -/
theorem pick_VV (h : (p + 1) * C ≤ D) (hS : S ≤ R) : pw (S + p) C ≤ VV D R := by
  have R2 := oneR R
  have R1 : 1 ≤ R + cz := le_self_add.trans R2
  have a : S + p ≤ pw (R + cz) (p + 1) := by
    have b : p + 1 ≤ pw (R + cz) p := lt_pw R2 p
    have c : S + 1 ≤ R + cz := add_le_add hS ((le_add_self : (1 : 𝔐.N) ≤ 1 + 1 + 1).trans le_add_self)
    rw [pw_succ]
    exact ((le_iff _ _).mpr ⟨p * S + 1, by ring⟩ : S + p ≤ (p + 1) * (S + 1)).trans (mul_le _ _ _ _ b c)
  refine (pw_base a C).trans ?_
  rw [pw_mul]
  exact pw_le R1 (h.trans (le_self_add.trans (lt_pw oneB D)))
/-- Four times the bound for D is at most the bound for D + 1. -/
theorem VV_four (D R : 𝔐.N) : VV D R + VV D R + VV D R + VV D R ≤ VV (D + 1) R := by
  have R2 := oneR R
  have R1 : 1 ≤ R + cz := le_self_add.trans R2
  have E1 := one_le_pw (le_self_add.trans oneB : (1 : 𝔐.N) ≤ bB) D
  have a : VV D R * ((1 + 1) * (1 + 1)) ≤ pw (R + cz) (pw bB D + 1 + 1) := by rw [pw_succ, pw_succ, mul_assoc]; exact mul_le _ _ _ _ le_rfl (mul_le _ _ _ _ R2 R2)
  refine ((le_of_eq (by ring)).trans a).trans (pw_le R1 ?_)
  rw [pw_succ]
  exact ((add_le_add (add_le_add_right E1 _) E1).trans ((le_iff _ _).mpr ⟨pw bB D, by ring⟩)).trans (mul_le _ _ _ _ le_rfl ((le_iff _ _).mpr ⟨(1 + 1) * ((1 + 1) * ((1 + 1) * (1 + 1) + (1 + 1) + 1)), by unfold bB; ring⟩ : (1 : 𝔐.N) + 1 + 1 + 1 ≤ bB))
end

/-! ### The descent along false formulas -/

/-- The start: all cuts lowered. -/
noncomputable def T0 (d : 𝔐.N) : 𝔐.N := sE (Rn (sL d 0) (dh d))
theorem t0_spec {Λ d : 𝔐.N} (hd : Der Λ d) (X : 𝔐.N) : Gd Λ true (T0 d) ∧ (In (T0 d) X → In (sL d 0) X) ∧ tb true (T0 d) = 0 ∧ lD (T0 d) = d ∧ lR (T0 d) = 0 ∧ wg (T0 d) = d + dh d + 1 := by
  have gd : Gd Λ false (sL d 0) := gd_L.mpr hd
  have r := rn_spec (X := X) gd (lt_ve (vn_tO _ gd).1) (dh d)
  have b : tb false (Rn (sL d 0) (dh d)) = 0 := by have := rn_tb gd; rwa [tb_L] at this
  obtain ⟨r1, r2, r3⟩ := ms_Rn (T := sL d 0) (dh d)
  unfold T0
  exact ⟨gd_E.mpr ⟨r.1, b⟩, fun k => r.2.1.mp (in_E.mp k), tb_E, by rw [lD_E, r1, lD_L], by rw [lR_E, r2, lR_L, mx_zero], by rw [wg_E, r3, wg_L]⟩

/-- **The descent along false formulas.** -/
theorem safe_desc {p C : 𝔐.N} {W : 𝔐.N → 𝔐.N → Prop} (w : Safe p C W) {Λ d : 𝔐.N} (hΛ : Val Λ) (hd : Der Λ d) (h0 : ∀ Y, Mem Y (need d) → W 0 (ev 0 Y)) :
    ∃ k : 𝔐.N, ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ (∀ i, Vn (G i) ∧ vLt (G (i + 1)) (G i)) ∧ ∀ i, Feq.si (gE (G i)) ≤ Fnl.hh k i := by
  classical
  have hW := w.sig
  -- the premise that is taken; a state is a pair of a tree and a bound
  obtain ⟨M, hM, pk⟩ := pick_ex (𝔐 := 𝔐) (P := fun q m => W (snd q + m) (Sub (pr (fst q)) m)) (by gdd [hW.ap2, fn_Sub.app2, fn_pr.app1])
  let mm (q : 𝔐.N) : 𝔐.N := if kd (fst q) = L 1 then M q (pw (snd q + p) C) else 0
  have hmm : Fn fun v : Fin 1 → 𝔐.N => mm (v 0) := by simp only [mm]; gdd [fn_kd.app1, hM.app2, fn_pw.app2]
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := fun q => pair (ch (mm q) (fst q)) (snd q + mm q + wt (fst q))) (by gdd [fn_ch.app2, hmm.app1, fn_wt.app1]) (pair (T0 d) 0)
  have mb (q : 𝔐.N) : mm q ≤ pw (snd q + p) C := by
    simp only [mm]; split_ifs; exacts [(pk _ _).1, zero_le]
  have nl {i j : ℕ} (h : i ≠ j) : ¬ (L i : 𝔐.N) = L j := one_ne' h
  have one {q : 𝔐.N} (g : Gd Λ true (fst q)) (t : tb true (fst q) = 0) (h : ∀ X, In (fst q) X → W (snd q) X) :
      ¬ kd (fst q) = L 0 ∧ ∀ X, In (ch (mm q) (fst q)) X → W (snd q + mm q + wt (fst q)) X := by
    have st := step hΛ (fst q) g (mm q)
    have k0 : ¬ kd (fst q) = L 0 := by
      rcases (st 0).1 with ⟨a, b, c⟩ | ⟨a, -⟩ | ⟨a, -⟩ | a | ⟨a, -⟩
      · exact absurd b (w.ntru (h _ c))
      all_goals rw [a]; exact nl (by norm_num)
    refine ⟨k0, fun X hX => ?_⟩
    obtain ⟨-, -, -, c⟩ := (st X).2 k0
    rcases c hX with c | ⟨k3, rfl⟩
    · exact w.mono (le_self_add.trans le_self_add) (h X c)
    rcases (st 0).1 with ⟨a, -⟩ | ⟨a, b, i⟩ | ⟨a, b, i⟩ | a | ⟨a, b⟩
    · exact absurd a k0
    · have e : mm q = M q (pw (snd q + p) C) := if_pos a
      rw [Adf, if_pos a]
      refine w.mono le_self_add ?_
      rw [e]; exact (pk q _).2 (w.cj (h _ i) b)
    · have e : mm q = 0 := if_neg (by rw [a]; exact nl (by norm_num))
      rw [Adf, if_neg (by rw [a]; exact nl (by norm_num)), if_pos a, e, _root_.add_zero]
      exact w.dj (h _ i) b _
    · exact absurd a k3
    · exact absurd (show fr (pr (fst q)) < tb true (fst q) from b.2) (by rw [t]; exact not_lt_zero _)
  -- the bound for the derivations
  let D : 𝔐.N := d + (p + 1) * C
  have dD : d ≤ D := le_self_add
  -- one step, with the sizes
  have szs {q : 𝔐.N} (g : Gd Λ true (fst q)) (l : lD (fst q) ≤ D) : Sm (VV D (lR (fst q) + snd q)) D (fst q) (mm q) ∧ mm q ≤ VV D (lR (fst q) + snd q) := by
    have m1 : mm q ≤ VV D (lR (fst q) + snd q) := (mb q).trans (pick_VV le_add_self le_add_self)
    exact ⟨step_wg hΛ D (lR (fst q) + snd q) (fst q) g (mm q) l le_self_add m1, m1⟩
  have P (n : 𝔐.N) : ∀ X, Gd Λ true (fst (F n)) ∧ (In (fst (F n)) X → W (snd (F n)) X) ∧ tb true (fst (F n)) = 0 ∧ lD (fst (F n)) ≤ D := by
    refine strong2 (R := fun n X => Gd Λ true (fst (F n)) ∧ (In (fst (F n)) X → W (snd (F n)) X) ∧ tb true (fst (F n)) = 0 ∧ lD (fst (F n)) ≤ D)
      (by gdd [(sig_gd _).ap1, sig_in.ap2, (fn_tb _).app1, hF.app1, hW.ap2, fn_lD.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · obtain ⟨a, b, c, e, -, -⟩ := t0_spec hd X
      rw [F0, fst_pair, snd_pair]
      refine ⟨a, fun h => ?_, c, e.le.trans dD⟩
      obtain ⟨-, Y, m, rfl⟩ := in_L.mp (b h)
      exact h0 Y m
    · have i := ih n (lt_succ_self n)
      obtain ⟨g, -, t, l⟩ := i 0
      obtain ⟨k0, c⟩ := one g t fun X => (i X).2.1
      obtain ⟨a, b, e, -⟩ := (step hΛ _ g (mm (F n)) X).2 k0
      rw [Fs, fst_pair, snd_pair]
      exact ⟨a, c X, le_antisymm (e.trans t.le) zero_le, (szs g l).1.2.1⟩
  let k : 𝔐.N := kk (D + 1) + (1 + 1 + 1) * (d + dh d + 1) + D
  have T : (1 : 𝔐.N) + 1 ≤ 1 + 1 := le_rfl
  have hk : kk (D + 1) ≤ k := le_self_add.trans le_self_add
  have k1 : 1 ≤ k := ((le_add_self.trans le_add_self).trans le_add_self : (1 : 𝔐.N) ≤ kk (D + 1)).trans hk
  have kz : cz ≤ k := (le_add_self.trans le_self_add : cz ≤ kk (D + 1)).trans hk
  have sz (i : 𝔐.N) : lR (fst (F i)) + snd (F i) + cz ≤ pw (1 + 1) (pw k (i + 1)) ∧ (1 + 1 + 1) * wg (fst (F i)) ≤ pw (1 + 1) (pw k (i + 1)) := by
    refine strong1 (R := fun i => lR (fst (F i)) + snd (F i) + cz ≤ pw (1 + 1) (pw k (i + 1)) ∧ (1 + 1 + 1) * wg (fst (F i)) ≤ pw (1 + 1) (pw k (i + 1)))
      (by ddd [fn_lR.app1, fn_wg.app1, fn_pw.app2, hF.app1]) (fun i ih => ?_) i
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · obtain ⟨-, -, -, -, e2, e3⟩ := t0_spec hd 0
      rw [_root_.zero_add, pw_one, F0, fst_pair, snd_pair, e2, e3, _root_.zero_add, _root_.zero_add]
      have := le_self_add.trans (lt_pw T k)
      exact ⟨kz.trans this, ((le_add_self.trans le_self_add : _ ≤ k)).trans this⟩
    · obtain ⟨b, e⟩ := ih i (lt_succ_self i)
      obtain ⟨⟨s0, -, s2, -, s3, -⟩, m1⟩ := szs (P i 0).1 (P i 0).2.2.2
      obtain ⟨t1, t2⟩ := two_step (one_le_pw k1 (i + 1)) hk b e
      have v3 := VV_four D (lR (fst (F i)) + snd (F i))
      have rV : snd (F i) ≤ VV D (lR (fst (F i)) + snd (F i)) := le_add_self.trans (le_self_add.trans (le_VV D _).1)
      rw [Fs, fst_pair, snd_pair, pw_succ k (i + 1), mul_comm (pw k (i + 1)) k]
      refine ⟨le_trans (add_le_add_left ?_ _) t1, le_trans (mul_le _ _ _ _ le_rfl (s3.trans (qd_mono (add_le_add_right ?_ _)))) t2⟩
      · exact (add_le_add s2 (add_le_add (add_le_add rV m1) s0)).trans ((le_of_eq (by ring)).trans v3)
      · have vv := ((le_self_add.trans le_self_add).trans le_self_add : VV D (lR (fst (F i)) + snd (F i)) ≤ _).trans v3
        unfold bd
        exact mul_le _ _ _ _ (add_le_add_left (add_le_add vv le_self_add) _) (add_le_add_left vv _)
  have kD (i : 𝔐.N) : D ≤ Fnl.hh k i := by
    refine (le_add_self : D ≤ k).trans (le_trans ?_ (le_self_add.trans (lt_pw T (pw k (i + 1)))))
    rw [pw_succ]; exact (_root_.one_mul k).symm.le.trans (mul_le _ _ _ _ (one_le_pw k1 i) le_rfl)
  refine ⟨24 * (k * k), fun i => tO (fst (F i)), by gdd [fn_tO.app1, hF.app1], fun i => ⟨(vn_tO _ (P i 0).1).1, ?_⟩, fun i => si_tO k1 (P i 0).1 ((P i 0).2.2.2.trans (kD i)) ((le_self_add.trans le_self_add).trans (sz i).1) (le_trans ?_ (sz i).2)⟩
  rotate_left
  · exact (_root_.one_mul _).symm.le.trans (mul_le _ _ _ _ (le_self_add.trans le_self_add) le_rfl)
  beta_reduce; rw [Fs, fst_pair]
  exact ((step hΛ _ (P i 0).1 _ 0).2 (one (P i 0).1 (P i 0).2.2.1 fun X => (P i X).2.1).1).2.1

/-- **A derivation in S + TI whose end sequent consists of false formulas** does not exist, by the finite form of Kruskal's theorem. -/
theorem no_safe (f : Fin3 (𝔐 := 𝔐) Tgf) {p C : 𝔐.N} {W : 𝔐.N → 𝔐.N → Prop} (w : Safe p C W) {Λ : 𝔐.N} (hΛ : Val Λ) : ¬ ∃ d : 𝔐.N, Der Λ d ∧ ∀ Y, Mem Y (need d) → W 0 (ev 0 Y) := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨k, G, hG, nf, sm⟩ := safe_desc w hΛ hd h0
  exact dsc_of_ftm f hG nf sm
/-- **The finite form of Kruskal's theorem for terms over c, g, f with k + i symbols excludes a derivation of the empty sequent in S + TI along canonical codes**, whatever valid sequents are added, in every model of RCA₀. -/
theorem s_of_ftm (f : Fin3 (𝔐 := 𝔐) Tgf) {Λ : 𝔐.N} (hΛ : Val Λ) : ¬ ∃ d : 𝔐.N, Der Λ d ∧ need d = 0 := by
  rintro ⟨d, hd, h0⟩
  refine no_safe f (p := 0) (C := 0) (W := fun _ _ => False) ⟨⟨fun _ => id, fun h => h.elim, fun h => h.elim, fun h => h.elim⟩, (Fn.eqF (.const (0 : 𝔐.N)) (.const 1)).of_iff fun _ => ⟨fun h => h.elim, fun h => one_ne h.symm⟩⟩ hΛ ⟨d, hd, fun Y m => ?_⟩
  rw [h0] at m; exact mem_nil m
end LogicUnity.CrossRepo.WeakBase.Ras.Tib
