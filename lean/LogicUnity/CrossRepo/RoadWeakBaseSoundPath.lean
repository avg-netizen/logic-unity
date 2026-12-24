import LogicUnity.CrossRepo.RoadWeakBaseFnfMain
import LogicUnity.CrossRepo.RoadWeakBaseFiniteTermsMap

/-!
# WEAK BASE, the system PAT: the reduction along false formulas, in every model of RCA₀

* `Safe W`: W S is a set of evaluated closed formulas, growing with S. No true equation or inequation is in it; with a conjunction or ∀ P some part `Sub P m`, m ≤ P, is in it; with a disjunction or ∃ all parts are in it. (S bounds the numbers that were put in so far.)
* `ev_code`: the code of `ev ρ Y` is at most (mx ρ + 2)^(16^Y). `in_code`: the same for the formulas of a tree.
* **`safe_desc`**: a derivation d whose end sequent lies in W 0 gives a function of the model with values in the notations below ε₀, which descends at every place, and whose value at i has at most the length 2^(k^(i+1)).
  The old theorem `small_desc` is the case of the empty end sequent. Its step (`Gtz.step`) and its bounds (`Fnf.step_wg`) are used as they are.
* **`no_safe`**: by the finite form of the tree theorem (`Fin3 Tcf`) there is no such derivation.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Sound
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz LogicUnity.CrossRepo.WeakBase.Fnf RCA0
variable {𝔐 : Model.{u}} {n : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The size of an evaluated formula -/

theorem pr_le (x y : 𝔐.N) : cons x y + 1 ≤ (x + y + (1 + 1)) * (x + y + (1 + 1)) := by
  unfold cons pair
  exact (le_iff _ _).mpr ⟨(1 + 1 + 1) * (x + y) + y + (1 + 1), by ring⟩
/-- Two bounded parts give a bounded pair. -/
theorem cons_pw {b x y p q : 𝔐.N} (B : 1 + 1 ≤ b) (hp : 1 ≤ p) (hq : 1 ≤ q) (hx : x + 1 ≤ pw b p) (hy : y + 1 ≤ pw b q) : cons x y + 1 ≤ pw b ((p + q) + (p + q)) := by
  have two {p : 𝔐.N} (h : 1 ≤ p) : 1 + 1 ≤ pw b p := B.trans ((pw_one b).symm.le.trans (pw_le (le_self_add.trans B) h))
  have s : x + y + (1 + 1) ≤ pw b (p + q) := by
    rw [pw_add]
    refine ((le_of_eq (by ring) : x + y + (1 + 1) ≤ (x + 1) + (y + 1)).trans (add_le_add hx hy)).trans ?_
    obtain ⟨u, hu⟩ := (le_iff _ _).mp (two hp); obtain ⟨v, hv⟩ := (le_iff _ _).mp (two hq)
    rw [hu, hv]; exact (le_iff _ _).mpr ⟨u + v + u * v, by ring⟩
  rw [pw_add]; exact (pr_le x y).trans (mul_le _ _ _ _ s s)
theorem ndN_pw {b l u v p q r : 𝔐.N} (B : 1 + 1 ≤ b) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hl : l + 1 ≤ pw b r) (hu : u + 1 ≤ pw b p) (hv : v + 1 ≤ pw b q) :
    ndN l u v + 1 ≤ pw b ((r + ((p + q) + (p + q))) + (r + ((p + q) + (p + q)))) :=
  cons_pw B hr (hp.trans (le_self_add.trans le_self_add)) hl (cons_pw B hp hq hu hv)

/-- 16, as a sum. -/
def c16 : 𝔐.N := (1 + 1) * (1 + 1) * ((1 + 1) * (1 + 1))
theorem one_c16 : (1 : 𝔐.N) + 1 ≤ c16 := (le_iff _ _).mpr ⟨(1 + 1) * ((1 + 1) * (1 + 1)) + ((1 + 1) * (1 + 1) + (1 + 1)), by unfold c16; ring⟩
/-- The exponents fit: Y > x, y. -/
theorem fit {x y Y : 𝔐.N} (hx : x < Y) (hy : y < Y) : (Y + ((pw c16 x + pw c16 y + pw c16 y) + (pw c16 x + pw c16 y + pw c16 y))) + (Y + ((pw c16 x + pw c16 y + pw c16 y) + (pw c16 x + pw c16 y + pw c16 y))) ≤ pw c16 Y := by
  have K := one_c16 (𝔐 := 𝔐)
  have K1 : 1 ≤ (c16 : 𝔐.N) := le_self_add.trans K
  obtain ⟨z, rfl⟩ := (zero_or_succ Y).resolve_left (by rintro rfl; exact not_lt_zero _ hx)
  have a : z + 1 ≤ pw c16 z := lt_pw K z
  have b : pw c16 x ≤ pw c16 z := pw_le K1 ((lt_succ_le _ _).mp hx)
  have c : pw c16 y ≤ pw c16 z := pw_le K1 ((lt_succ_le _ _).mp hy)
  rw [pw_succ]
  have s := add_le_add (add_le_add b c) c
  refine (add_le_add (add_le_add a (add_le_add s s)) (add_le_add a (add_le_add s s))).trans ((le_iff _ _).mpr ⟨pw c16 z * (1 + 1), ?_⟩)
  unfold c16; ring
/-- **The code of an evaluated formula** is at most (mx ρ + 2)^(16^Y). -/
theorem ev_code (ρ Y : 𝔐.N) : ev ρ Y + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 Y) := by
  have B : 1 + 1 ≤ mx ρ + (1 + 1) := le_add_self
  have B1 : 1 ≤ mx ρ + (1 + 1) := le_self_add.trans B
  have K1 : 1 ≤ (c16 : 𝔐.N) := le_self_add.trans one_c16
  have E (Y : 𝔐.N) : 1 ≤ pw c16 Y := one_le_pw K1 Y
  -- a node whose parts are bounded
  have key {Y l u v x y : 𝔐.N} (Y0 : Y ≠ 0) (hx : x < Y) (hy : y < Y) (hl : l ≤ Y) (hu : u + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 x + pw c16 y)) (hv : v + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 y)) :
      ndN l u v + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 Y) :=
    (ndN_pw B ((E x).trans le_self_add) (E y) (Gtz.one_le Y0) ((add_le_add_left hl 1).trans (lt_pw B Y)) hu hv).trans (pw_le B1 (fit hx hy))
  -- the nodes built by `mk`
  have mkb {Y x y a b : 𝔐.N} (Y0 : Y ≠ 0) (hx : x < Y) (hy : y < Y) (ha : a + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 x)) (hb : b + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 y)) :
      Gtz.mk (hd Y) a b + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 Y) := by
    have h0 : (0 : 𝔐.N) + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 y) := by rw [_root_.zero_add]; exact one_le_pw B1 _
    have two : 1 + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 y) := B.trans ((pw_one _).symm.le.trans (pw_le B1 (E y)))
    have pl (a : 𝔐.N) : p1 a ≤ a := (hd_le _).trans (tl_le _)
    have ha' := (add_le_add_left (pl a) 1).trans ha
    have hb' := (add_le_add_left (pl b) 1).trans hb
    have cs {u : 𝔐.N} (hu : u + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 x + pw c16 y)) : cst u + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 Y) := by
      have := key (l := L 0) Y0 hx hy (by rw [show (L 0 : 𝔐.N) = 0 from Nat.cast_zero]; exact zero_le) hu h0
      rwa [ndN_L] at this
    unfold Gtz.mk; split_ifs with h1 h2 h3
    · refine cs ?_
      rw [pw_add]
      refine le_trans ?_ (mul_le _ _ _ _ ha' two)
      exact (le_iff _ _).mpr ⟨p1 a, by ring⟩
    · refine cs ?_
      rw [pw_add]
      refine le_trans ?_ (mul_le _ _ _ _ ha' hb')
      exact (le_iff _ _).mpr ⟨p1 a * p1 b, by ring⟩
    · refine cs ?_
      rw [pw_add]
      refine le_trans ?_ (mul_le _ _ _ _ ha' hb')
      exact (le_iff _ _).mpr ⟨p1 a + p1 b, by ring⟩
    · exact key Y0 hx hy (hd_le _) (ha.trans (pw_le B1 le_self_add)) hb
  refine sb_ind (R := fun Y _ => ev ρ Y + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 Y)) (by gdd [fn_ev.app2, fn_pw.app2]) ?_ ?_ ?_ ?_ ?_ Y 0
  · intro _; rw [ev_zero, _root_.zero_add]; exact one_le_pw B1 _
  · intro Y _ Y0 h
    have Yp : 0 < Y := pos_iff_ne_zero.mpr Y0
    have z : ∀ {j : ℕ} {u : 𝔐.N}, (L j : 𝔐.N) ≤ hd Y → u ≤ mx ρ + p1 Y → nd j u 0 + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 Y) := fun {j u} hj hu => by
      rw [← ndN_L]
      refine key Y0 (p1_lt Y0) (p1_lt Y0) (hj.trans (hd_le _)) ?_ (by rw [_root_.zero_add]; exact one_le_pw B1 _)
      rw [pw_add]
      have a : mx ρ + (1 + 1) ≤ pw (mx ρ + (1 + 1)) (pw c16 (p1 Y)) := (pw_one _).symm.le.trans (pw_le B1 (E _))
      have b : p1 Y + 1 ≤ pw (mx ρ + (1 + 1)) (pw c16 (p1 Y)) := (le_self_add.trans (lt_pw one_c16 _) |> fun h => (add_le_add_left h 1)).trans (lt_pw B _)
      refine le_trans ?_ (mul_le _ _ _ _ a b)
      exact (add_le_add_left hu 1).trans ((le_iff _ _).mpr ⟨mx ρ * p1 Y + p1 Y + 1, by ring⟩)
    rw [ev_lf Y0 h, evG]
    split_ifs with h1 h2
    · exact z h1.symm.le le_add_self
    · exact z (by rw [show (L 0 : 𝔐.N) = 0 from Nat.cast_zero]; exact zero_le) ((get_le _ _).trans le_self_add)
    · have : hd Y = L 2 := (h.resolve_left h1).resolve_left h2
      exact z this.symm.le le_add_self
  · intro Y _ Y0 h a b
    rw [ev_bin Y0 h]; exact mkb Y0 (p1_lt Y0) (p2_lt Y0) a b
  · intro Y _ Y0 h a
    rw [ev_qu Y0 h]; exact mkb Y0 (p1_lt Y0) (p1_lt Y0) a (by rw [_root_.zero_add]; exact one_le_pw B1 _)
  · intro Y _ h1 h2 h3
    rw [ev_junk h1 h2 h3, _root_.zero_add]; exact one_le_pw B1 _

/-- **The formulas of a tree**: N bounds the end sequents of the derivations ≤ d. -/
theorem in_code {d N : 𝔐.N} (hN : ∀ e, e ≤ d → need e ≤ N) (T X : 𝔐.N) : Gd T → In T X → lD T ≤ d → X ≤ pw (lR T + (1 + 1)) (pw c16 N) := by
  have K1 : 1 ≤ (c16 : 𝔐.N) := le_self_add.trans one_c16
  have V1 (R : 𝔐.N) : 1 ≤ R + (1 + 1) := le_self_add.trans le_add_self
  refine strong2 (R := fun T X => Gd T → In T X → lD T ≤ d → X ≤ pw (lR T + (1 + 1)) (pw c16 N)) (by gdd [sig_gd.ap1, sig_in.ap2, fn_lD.app1, fn_lR.app1, fn_pw.app2]) (fun T ih X g h l => ?_) T X
  · rcases gd_cases g with ⟨e, ρ, rfl⟩ | ⟨T, rfl⟩ | ⟨C, T, U, rfl⟩
    · obtain ⟨-, Y, m, rfl⟩ := in_L.mp h
      rw [lD_L] at l; rw [lR_L]
      exact (le_self_add.trans (ev_code ρ Y)).trans (pw_le (V1 _) (pw_le K1 ((mem_lt m).le.trans (hN e l))))
    · rw [lD_R] at l; rw [lR_R]; exact ih T (lt_R T) X (gd_R.mp g) (in_R.mp h) l
    · rw [lD_K] at l; rw [lR_K]
      rcases in_K.mp h with ⟨h, -⟩ | ⟨h, -⟩
      · exact (ih T (lt_K C T U).1 X (gd_K.mp g).1 h ((le_max_left _ _).trans l)).trans (pw_base (add_le_add_left (le_max_left _ _) _) _)
      · exact (ih U (lt_K C T U).2 X (gd_K.mp g).2 h ((le_max_right _ _).trans l)).trans (pw_base (add_le_add_left (le_max_right _ _) _) _)

/-! ### A least number, as a function -/

open Classical in
/-- **A choice function** for a relation with a bound. -/
theorem pick_ex {P : 𝔐.N → 𝔐.N → Prop} (hP : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => P (v 0) (v 1)) : ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => F (v 0) (v 1)) ∧ ∀ q b, F q b ≤ b ∧ ((∃ m, m ≤ b ∧ P q m) → P q (F q b)) := by
  obtain ⟨F, hF, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun q b s => if b = 0 then 0 else if P q (ent s (pair q (pd b))) then ent s (pair q (pd b)) else b) (by gdd [hP.ap2])
  have e' (q b : 𝔐.N) : F q b = if b = 0 then 0 else if P q (F q (pd b)) then F q (pd b) else b := by
    obtain ⟨s, h, val⟩ := e q b
    rw [h]; by_cases b0 : b = 0
    · rw [if_pos b0, if_pos b0]
    · rw [if_neg b0, if_neg b0, val _ _ (add_lt_add_right (pd_lt b0) q)]
  refine ⟨F, hF, fun q b => ?_⟩
  suffices ∀ m, F q b ≤ b ∧ (m ≤ b → P q m → P q (F q b)) from ⟨(this 0).1, fun ⟨m, l, h⟩ => (this m).2 l h⟩
  refine strong2 (R := fun b m => F q b ≤ b ∧ (m ≤ b → P q m → P q (F q b))) (by gdd [hF.app2, hP.ap2]) (fun b ih m => ?_) b
  rcases zero_or_succ b with rfl | ⟨b, rfl⟩
  · rw [e', if_pos rfl]; exact ⟨le_rfl, fun l h => by rwa [le_antisymm l zero_le] at h⟩
  · have a := (ih b (lt_succ_self b) 0).1
    rw [e', if_neg (succ_ne_zero _), pd_succ]
    by_cases h : P q (F q b)
    · rw [if_pos h]; exact ⟨a.trans le_self_add, fun _ _ => h⟩
    · rw [if_neg h]
      refine ⟨le_rfl, fun l hm => ?_⟩
      rcases l.lt_or_eq with l | rfl
      · exact absurd ((ih b (lt_succ_self b) m).2 ((lt_succ_le _ _).mp l) hm) h
      · exact hm

/-! ### Sets of false formulas -/

/-- The conditions on a set of false formulas, with a bound S for the numbers that were put in. -/
structure Cls (W : 𝔐.N → 𝔐.N → Prop) : Prop where
  mono {S S' X : 𝔐.N} : S ≤ S' → W S X → W S' X
  ntru {S X : 𝔐.N} : W S X → ¬ Tru X
  cj {S P : 𝔐.N} : W S P → Cj P → ∃ m, m ≤ P ∧ W (S + m) (Sub P m)
  dj {S P : 𝔐.N} : W S P → Dj P → ∀ m, W (S + m) (Sub P m)
/-- **A set of false formulas.** -/
structure Safe (W : 𝔐.N → 𝔐.N → Prop) : Prop extends Cls W where
  sig : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => W (v 0) (v 1)

/-- **The descent along false formulas.** -/
theorem safe_desc {W : 𝔐.N → 𝔐.N → Prop} (w : Safe W) {d : 𝔐.N} (hd : Der d) (h0 : ∀ Y, Mem Y (need d) → W 0 (ev 0 Y)) :
    ∃ k : 𝔐.N, ∃ G : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => G (v 0)) ∧ (∀ i, NF (G i)) ∧ (∀ i, nLt (G (i + 1)) (G i)) ∧ ∀ i, lw (G i) ≤ Fnl.hh k i := by
  classical
  -- lower the rank bound to 0
  obtain ⟨R, hR, R0, Rs⟩ := iter_ex (𝔐 := 𝔐) (G := sR) (by ddd) (sL d 0)
  have r (n X : 𝔐.N) : Gd (R n) ∧ (In (R n) X → In (sL d 0) X) ∧ (n ≤ dg d → tg (R n) + n = dg d) ∧ lD (R n) = d ∧ lR (R n) = 0 ∧ wg (R n) = d + n := by
    refine strong1 (R := fun n => Gd (R n) ∧ (In (R n) X → In (sL d 0) X) ∧ (n ≤ dg d → tg (R n) + n = dg d) ∧ lD (R n) = d ∧ lR (R n) = 0 ∧ wg (R n) = d + n)
      (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, hR.app1, fn_lD.app1, fn_lR.app1, fn_wg.app1]) (fun n ih => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [R0]
      exact ⟨gd_L.mpr hd, id, fun _ => by rw [tg_L, _root_.add_zero], lD_L _ _, by rw [lR_L, mx_zero], by rw [wg_L, _root_.add_zero]⟩
    · obtain ⟨a, b, c, e1, e2, e3⟩ := ih n (lt_succ_self n)
      rw [Rs]
      refine ⟨gd_R.mpr a, fun k => b (in_R.mp k), fun l => ?_, by rw [lD_R, e1], by rw [lR_R, e2], by rw [wg_R, e3, add_assoc]⟩
      have c := c ((lt_succ_self n).le.trans l)
      rcases zero_or_succ (tg (R n)) with e | ⟨z, e⟩
      · rw [e, _root_.zero_add] at c; exact absurd ((lt_succ_self n).trans_le (l.trans c.symm.le)) (lt_irrefl _)
      · rw [tg_R, e, pd_succ, ← c, e, add_assoc, add_comm 1 n]
  have g0 : tg (R (dg d)) = 0 := by
    have := (r (dg d) 0).2.2.1 le_rfl
    exact add_right_cancel (this.trans (_root_.zero_add _).symm)
  have hW := w.sig
  -- the premise that is taken; a state is a pair of a tree and a bound
  obtain ⟨M, hM, pk⟩ := pick_ex (𝔐 := 𝔐) (P := fun q m => W (snd q + m) (Sub (pr (fst q)) m)) (by gdd [hW.ap2, fn_Sub.app2, fn_pr.app1])
  let mm (q : 𝔐.N) : 𝔐.N := if kd (fst q) = L 1 then M q (pr (fst q)) else 0
  have hmm : Fn fun v : Fin 1 → 𝔐.N => mm (v 0) := by simp only [mm]; gdd [fn_kd.app1, hM.app2, fn_pr.app1]
  obtain ⟨F, hF, F0, Fs⟩ := iter_ex (𝔐 := 𝔐) (G := fun q => pair (ch (mm q) (fst q)) (snd q + mm q + wt (fst q))) (by gdd [fn_ch.app2, hmm.app1, fn_wt.app1]) (pair (R (dg d)) 0)
  have one {q : 𝔐.N} (g : Gd (fst q)) (t : tg (fst q) = 0) (h : ∀ X, In (fst q) X → W (snd q) X) :
      ¬ kd (fst q) = L 0 ∧ ∀ X, In (ch (mm q) (fst q)) X → W (snd q + mm q + wt (fst q)) X := by
    have st := step (fst q) (mm q)
    have k0 : ¬ kd (fst q) = L 0 := by
      rcases (st 0 g).1 with ⟨a, b, c⟩ | ⟨a, -⟩ | ⟨a, -⟩ | a | ⟨a, -⟩
      · exact absurd b (w.ntru (h _ c))
      all_goals rw [a]; simp
    refine ⟨k0, fun X hX => ?_⟩
    obtain ⟨-, -, -, c⟩ := (st X g).2 k0
    rcases c hX with c | ⟨k3, rfl⟩
    · exact w.mono (le_self_add.trans le_self_add) (h X c)
    rcases (st 0 g).1 with ⟨a, -⟩ | ⟨a, b, i⟩ | ⟨a, b, i⟩ | a | ⟨a, b⟩
    · exact absurd a k0
    · have e : mm q = M q (pr (fst q)) := if_pos a
      rw [Adf, if_pos a]
      refine w.mono le_self_add ?_
      rw [e]; exact (pk q _).2 (w.cj (h _ i) b)
    · have e : mm q = 0 := if_neg (by rw [a]; simp)
      rw [Adf, if_neg (by rw [a]; simp), if_pos a, e, _root_.add_zero]
      exact w.dj (h _ i) b _
    · exact absurd a k3
    · rw [t] at b; exact absurd b (not_lt_zero _)
  -- a bound for the end sequents
  obtain ⟨N, hN⟩ : ∃ N : 𝔐.N, ∀ e, e ≤ d → need e ≤ N := by
    obtain ⟨-, -, val⟩ := mkS_spec (g := need) (𝔐 := 𝔐) fn_need (d + 1)
    exact ⟨_, fun e l => (val e ((lt_succ_le _ _).mpr l)).symm.le.trans (ent_le _ _)⟩
  have d0 : d ≠ 0 := by rintro rfl; exact derT_zero (der_iff.mp hd)
  have p (n : 𝔐.N) : ∀ X, Gd (fst (F n)) ∧ (In (fst (F n)) X → W (snd (F n)) X) ∧ tg (fst (F n)) = 0 ∧ lD (fst (F n)) ≤ d := by
    refine strong2 (R := fun n X => Gd (fst (F n)) ∧ (In (fst (F n)) X → W (snd (F n)) X) ∧ tg (fst (F n)) = 0 ∧ lD (fst (F n)) ≤ d)
      (by gdd [sig_gd.ap1, sig_in.ap2, fn_tg.app1, hF.app1, hW.ap2, fn_lD.app1]) (fun n ih X => ?_) n
    rcases zero_or_succ n with rfl | ⟨n, rfl⟩
    · rw [F0, fst_pair, snd_pair]
      refine ⟨(r _ X).1, fun h => ?_, g0, (r _ X).2.2.2.1.le⟩
      obtain ⟨-, Y, m, rfl⟩ := in_L.mp ((r _ X).2.1 h)
      exact h0 Y m
    · have i := ih n (lt_succ_self n)
      obtain ⟨g, -, t, l⟩ := i 0
      obtain ⟨k0, c⟩ := one g t fun X => (i X).2.1
      obtain ⟨a, b, e, -⟩ := (step _ (mm (F n)) X g).2 k0
      rw [Fs, fst_pair, snd_pair]
      refine ⟨a, c X, le_antisymm (e.trans t.le) zero_le, ?_⟩
      -- the bound for the derivations does not depend on the premise
      have D1 : 1 ≤ d := one_le_of d0
      exact (step_wg d (lR (fst (F n)) + mm (F n)) (fst (F n)) (mm (F n)) g l le_self_add ((le_add_self.trans le_self_add).trans (le_V D1 _)) D1).2.1
  -- the sizes
  let D : 𝔐.N := pw c16 N + d
  have D1 : 1 ≤ D := (one_le_of d0).trans le_add_self
  have mb (i : 𝔐.N) : mm (F i) ≤ pw (lR (fst (F i)) + (1 + 1)) D := by
    obtain ⟨g, -, t, l⟩ := p i 0
    by_cases a : kd (fst (F i)) = L 1
    · have e : mm (F i) = M (F i) (pr (fst (F i))) := if_pos a
      have j : In (fst (F i)) (pr (fst (F i))) := by
        rcases (step _ 0 0 g).1 with ⟨b, -⟩ | ⟨-, -, j⟩ | ⟨b, -⟩ | b | ⟨b, -⟩
        · rw [a] at b; simp at b
        · exact j
        all_goals rw [a] at b; simp at b
      rw [e]
      exact ((pk _ _).1.trans (in_code hN _ _ g j l)).trans (pw_le (le_self_add.trans le_add_self) le_self_add)
    · rw [show mm (F i) = 0 from if_neg a]; exact zero_le
  let k : 𝔐.N := D + D + (1 + 1 + 1) + (d + dg d)
  have T2 : (1 : 𝔐.N) + 1 ≤ 1 + 1 := le_rfl
  have hk : D + D + (1 + 1 + 1) ≤ k := le_self_add
  have k2 : 1 + 1 ≤ k := ((le_self_add : (1 : 𝔐.N) + 1 ≤ 1 + 1 + 1).trans le_add_self).trans hk
  have k1 : 1 ≤ k := le_self_add.trans k2
  have sz (i : 𝔐.N) : lR (fst (F i)) + (1 + 1) ≤ pw (1 + 1) (pw k (i + 1)) ∧ wg (fst (F i)) + 0 ≤ pw (1 + 1) (pw k (i + 1)) := by
    refine strong1 (R := fun i => lR (fst (F i)) + (1 + 1) ≤ pw (1 + 1) (pw k (i + 1)) ∧ wg (fst (F i)) + 0 ≤ pw (1 + 1) (pw k (i + 1)))
      (by gdd [fn_lR.app1, fn_wg.app1, fn_pw.app2, hF.app1]) (fun i ih => ?_) i
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · obtain ⟨-, -, -, -, e2, e3⟩ := r (dg d) 0
      rw [_root_.zero_add, pw_one, F0, fst_pair, e2, e3, _root_.zero_add, _root_.add_zero]
      have := le_self_add.trans (lt_pw T2 k)
      exact ⟨k2.trans this, le_add_self.trans this⟩
    · obtain ⟨b, e⟩ := ih i (lt_succ_self i)
      obtain ⟨-, -, s2, -, s3⟩ := step_wg D (lR (fst (F i))) (fst (F i)) (mm (F i)) (p i 0).1 ((p i 0).2.2.2.trans le_add_self) le_rfl (mb i) D1
      obtain ⟨t1, t2⟩ := two_step D1 (one_le_pw k1 (i + 1)) hk b rfl e
      rw [Fs, fst_pair, pw_succ k (i + 1), mul_comm (pw k (i + 1)) k]
      exact ⟨(add_le_add_left s2 _).trans t1, (add_le_add_left s3 0).trans t2⟩
  refine ⟨k, fun i => tO (fst (F i)), by gdd [fn_tO.app1, hF.app1], fun i => (nf_tO _ (p i 0).1).1, fun i => ?_, fun i => (lw_tO _ (p i 0).1).trans (le_self_add.trans (sz i).2)⟩
  beta_reduce; rw [Fs, fst_pair]
  exact ((step _ _ 0 (p i 0).1).2 (one (p i 0).1 (p i 0).2.2.1 fun X => (p i X).2.1).1).2.1

open Ktc Kcn WoK in
/-- A descent whose lengths are at most 2^(k^(i+1)) is excluded by the finite form of the tree theorem for terms over a constant and one symbol with three places. (The argument of `Ftm.pat_of_fin`.) -/
theorem no_desc (w : Ftm.Fin3 (𝔐 := 𝔐) Ftm.Tcf) {k : 𝔐.N} {G : 𝔐.N → 𝔐.N} (hG : Fn fun v : Fin 1 → 𝔐.N => G (v 0)) (nf : ∀ i, NF (G i)) (de : ∀ i, nLt (G (i + 1)) (G i)) (sm : ∀ i, lw (G i) ≤ Fnl.hh k i) : False := by
  obtain ⟨K, G, hG, nf, de, sm⟩ := Fnl.slow (k := k) hG nf de sm
  obtain ⟨S, C, hS, hC, h⟩ := Ftm.beat (1 + 1 : 𝔐.N)
  let B (t : 𝔐.N) : 𝔐.N := om (G (S t)) (C t) 0
  have hB : Fn fun v : Fin 1 → 𝔐.N => B (v 0) := by simp only [B]; rdd [hG.app1, hS.app1, hC.app1, Fn.om]
  have nB t : NF (B t) := nf_om.mpr ⟨nf _, nf_zero, .inl rfl⟩
  have dB t : nLt (B (t + 1)) (B t) := by
    simp only [B, nLt, cN_om]
    rcases (h t).2.2 with e | ⟨e, l⟩
    · rw [e, show cN (G (S t + 1)) (G (S t)) = .lt from de _]; rfl
    · rw [e, cN_refl, cO_lt.mpr l]; rfl
  obtain ⟨i, j, l, e⟩ := w.pair (B := fun t => EE (B t)) (fn_EE.app1 hB) (fun t => Ftm.cf_EE _) ((1 + 1 + 1) * K + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) fun t => by
    obtain ⟨a, b, -⟩ := h t
    simp only [B]
    rw [EE_om, EE_zero, Ftm.sy_ff, Ftm.sy_cc, Ftm.sy_NU]
    calc _ ≤ 1 + ((1 + 1 + 1) * (1 + 1) + 1) + (1 + (1 + 1 + 1) * (K + S t)) + 1 := add_le_add_left (add_le_add (add_le_add_right (add_le_add_left (mul_le _ _ _ _ le_rfl b) 1) 1) ((Ftm.sy_EE _ (nf _)).trans (add_le_add_right (mul_le _ _ _ _ le_rfl (sm _)) 1))) 1
      _ = (1 + 1 + 1) * K + (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + S t * (1 + 1 + 1) := by ring
      _ ≤ _ := add_le_add_right a _
  refine EE_refl (nB i) (nB j) e ?_
  rw [cN_swap, show cN (B j) (B i) = .lt from Fnf.desc_lt hB nB dB l]; rfl

/-- **A derivation in PAT whose end sequent consists of false formulas** does not exist, by the finite form of the tree theorem. -/
theorem no_safe (f : Ftm.Fin3 (𝔐 := 𝔐) Ftm.Tcf) {W : 𝔐.N → 𝔐.N → Prop} (w : Safe W) : ¬ ∃ d : 𝔐.N, Der d ∧ ∀ Y, Mem Y (need d) → W 0 (ev 0 Y) := by
  rintro ⟨d, hd, h0⟩
  obtain ⟨k, G, hG, nf, de, sm⟩ := safe_desc w hd h0
  exact no_desc f hG nf de sm
end LogicUnity.CrossRepo.WeakBase.Sound
#print axioms LogicUnity.CrossRepo.WeakBase.Sound.no_safe
