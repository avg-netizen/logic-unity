import LogicUnity.CrossRepo.RoadWeakBaseTibCNd
import LogicUnity.CrossRepo.RoadWeakBaseExactRfn

/-!
# WEAK BASE: the finite statement gives 1-consistency of S with "the codes below c are a well-order" for each c

`TP`, `RfT`, `RFN` are those of `RoadWeakBaseExactSen`, `RoadWeakBaseExactRfn`. S is ACA₀ with full induction; `TP x`: x is derivable from S and the formulas `Nd c` ("no sequence of codes below c descends") at the numerals of canonical codes c.

* `Cls.exf`, `nn_cls`: the false parts of ∃x θ, and those of ¬U (`NN` of `RoadWeakBaseTibCNd`); U is true (`chi_one`), so ¬U may stay in the end sequent.
* **`tp_true`**: in every model of RCA₀ with the finite form of Kruskal's theorem for terms over c, g, f: if ∃x θ(x, numeral of y) is derivable from S and the `Nd c`, then it is true, for each bounded θ and each y of the model. The negations of the `Nd c` in the end sequent are cut away one after another, by induction in the model.
* **`fnd_rft`**, **`ftm_rft`**: RCA₀ derives `fndSent ⟹ RfT θ` and `ftmSent ⟹ RfT θ`, for each bounded θ. `fnd_rft_pa`: so does Peano arithmetic.
* **`rfn_eqv`**: RCA₀ + `fndSent` and RCA₀ + {`RfT θ` : θ bounded} have the same theorems. So over RCA₀ the finite statement is equivalent to 1-consistency of S with the formulas `Nd c`, c each canonical code, as a scheme with one sentence for each θ.

The function symbol χ, U and the rule TI occur only in the proof, not in the statements. Not claimed: one sentence for all θ together.
-/

namespace LogicUnity.CrossRepo.WeakBase.Rac.Tib
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Unprov (cT bnd nm nm_zero nm_succ PAx cons_rca ar_and)
open LogicUnity.CrossRepo.WeakBase.Rac.Tib.Unp
open LogicUnity.CrossRepo.WeakBase.Exact (ndF at1 fm_at1 TP Nds RfT RFN tru_RfT ar_RfT rfn_fnd)
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_zero one_le_pw pw_le pw_base)
open LogicUnity.CrossRepo.WeakBase.Ftm (Fin3 ftmSent tru_ftmSent)
open LogicUnity.CrossRepo.WeakBase.Kcn (Tgf)
open LogicUnity.CrossRepo.WeakBase.Feq (fndSent ar_fnd)

set_option autoImplicit false
set_option linter.unusedVariables false

/-! ### False parts -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {C : Fin k → 𝔐.N} {V : Fin k → 𝔐.sets}
/-- **The false parts of ∃x θ.** -/
theorem Cls.exf {θ : Fml Syn.Tm (n+1) k} {B : 𝔐.N} {Q : 𝔐.N → (Fin (n+1) → 𝔐.N) → 𝔐.N → Prop} (q : Fam C V θ B Q) (HC : ∀ i, CdX (C i)) {p : 𝔐.N} (p2 : 1 + 1 ≤ p) {v : Fin n → 𝔐.N} (hp : ∀ i, v i ≤ p) :
    Cls p (B + B) fun S X => (X = E C v θ.ex ∧ ¬ Syn.Sat θ.ex v V) ∨ ∃ x, x ≤ S ∧ Q S (cns x v) X := by
  have ee : E C v θ.ex = Ex' (Rac.ev 0 (gn C (fun i => cst (v i)) θ)) := E_ex C v θ
  refine (Cls.ex (W := fun x S X => Q S (cns x v) X) p2 fun x => q.cls (p + x) (cns x v) (p2.trans le_self_add) fun i => Fin.cases le_add_self (fun i => (hp i).trans le_self_add) i).add p2 ?_ ?_ ?_
  · rintro X ⟨rfl, -⟩; rw [ee]; exact cj_ntru (.inr dj_Ex)
  · rintro P ⟨rfl, -⟩ c; rw [ee] at c; exact absurd dj_Ex (cj_dj c)
  · rintro P ⟨rfl, H⟩ c m
    exact ⟨m, le_rfl, q.own _ _ _ (.inl ⟨by rw [ee, sub_Ex, part _ _ _ _ HC], fun h => H (sat_ex.mpr ⟨m, h⟩)⟩)⟩
/-- A bounded ∃. -/
theorem sig_exle {m : ℕ} {R : (Fin m → 𝔐.N) → 𝔐.N → Prop} {F : (Fin m → 𝔐.N) → 𝔐.N} (hF : Fn F) (h : Sig0 𝔐 fun w : Fin (m+1) → 𝔐.N => R (fun i => w i.succ) (w 0)) : Sig0 𝔐 fun w => ∃ x, x ≤ F w ∧ R w x :=
  (Fn.exF (F := fun w => F w + 1) (.add hF (.const 1)) (R := R) h).of_iff fun w => exists_congr fun x => and_congr_left fun _ => (lt_succ_le _ _).symm
/-- A false inequation of a constant with itself. -/
def Lne (X : 𝔐.N) : Prop := X = Ne' (cst (p1 (p1 X))) (cst (p1 (p1 X)))
theorem lne (a : 𝔐.N) : Lne (Ne' (cst a) (cst a) : 𝔐.N) := by simp [Lne]
theorem lne_cls (p B : 𝔐.N) : Cls p B fun _ X => Lne X := lit_cls fun X h => ⟨_, _, .inr ⟨h, rfl⟩⟩
theorem ev_N0 (x y : 𝔐.N) : Sub (Rac.ev 0 NN) x = Rac.ev 0 (N1 (cst x)) ∧ Sub (Sub (Rac.ev 0 NN) x) y = Rac.ev 0 (N2 (cst y) (cst x)) := by
  have kx : Cd (cst x : 𝔐.N) := cd_tm tm_cst
  have a : Sub (Rac.ev 0 NN) x = Rac.ev 0 (N1 (cst x)) := by rw [NN, ev_Ex, sub_Ex, ← Rac.ev_ins (Rac.ev_cst _ x), ins_N0 kx]
  refine ⟨a, ?_⟩
  rw [a, N1, ev_Ex, sub_Ex, ← Rac.ev_ins (Rac.ev_cst _ y), ins_N1 kx]
theorem ev_N2 (x y : 𝔐.N) : Rac.ev 0 (N2 (cst y) (cst x)) = An (E nil (cns y (cns x nil)) ltF) (Ne' (cst (chi y x)) (cst (0 + 1))) := by
  rw [N2, ev_An, ev_Ne, ev_Ch (Rac.ev_cst _ _) (Rac.ev_cst _ _), ev_Sc (Rac.ev_cst _ _)]
  congr 1
  exact ev_gC (fun i => by refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) i <;> exact Rac.ev_cst _ _) ltF
theorem ltF_eq : ltF = ltT.ex := by unfold ltF; rfl
theorem sig_lne {m : ℕ} {F : (Fin m → 𝔐.N) → 𝔐.N} (hF : Fn F) : Sig0 𝔐 fun w => Lne (F w) := by unfold Lne; gdd
/-- **The false parts of ¬U.** -/
theorem nn_cls : ∃ (B : 𝔐.N) (W : 𝔐.N → 𝔐.N → Prop), Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => W (v 0) (v 1)) ∧ (∀ p, 1 + 1 ≤ p → Cls p B W) ∧ W 0 (Rac.ev 0 NN) := by
  obtain ⟨B, Q, q⟩ := fam ltT_bdd (fun i => i.elim0) (C := (nil : Fin 0 → 𝔐.N)) (V := nil)
  let F (x y S X : 𝔐.N) : Prop := (X = E nil (cns y (cns x nil)) ltT.ex ∧ ¬ Syn.Sat ltT.ex (cns y (cns x nil)) (nil : Fin 0 → 𝔐.sets)) ∨ ∃ z, z ≤ S ∧ Q S (cns z (cns y (cns x nil))) X
  let G (x y S X : 𝔐.N) : Prop := X = Sub (Sub (Rac.ev 0 NN) x) y ∨ (F x y S X ∨ Lne X)
  let H (x S X : 𝔐.N) : Prop := X = Sub (Rac.ev 0 NN) x ∨ ∃ y, y ≤ S ∧ G x y S X
  refine ⟨B + B + (B + B) + (B + B + (B + B)), fun S X => X = Rac.ev 0 NN ∨ ∃ x, x ≤ S ∧ H x S X, ?_, fun p p2 => ?_, .inl rfl⟩
  · have sQ : Sig0 𝔐 fun v : Fin 5 → 𝔐.N => Q (v 3) (cns (v 0) (cns (v 2) (cns (v 1) nil))) (v 4) :=
      (q.app (σ := Fin.cons (fun w : Fin 5 → 𝔐.N => w 0) (Fin.cons (fun w => w 2) (Fin.cons (fun w => w 1) nil))) (fun i => Fin.cases (.var 0) (fun i => Fin.cases (.var 2) (fun i => Fin.cases (.var 1) (fun i => i.elim0) i) i) i) (.var 3) (.var 4)).of_iff fun w =>
        iff_of_eq (congrArg (fun u => Q (w 3) u (w 4)) (funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i) i))
    have sE : Fn fun v : Fin 4 → 𝔐.N => E nil (cns (v 1) (cns (v 0) nil)) ltT.ex := by
      have := (fn_E (𝔐 := 𝔐) (nil : Fin 0 → 𝔐.N) ltT.ex).comp (σ := Fin.cons (fun w : Fin 4 → 𝔐.N => w 1) (Fin.cons (fun w => w 0) nil)) (fun i => Fin.cases (.var 1) (fun i => Fin.cases (.var 0) (fun i => i.elim0) i) i)
      refine cast (congrArg Fn (funext fun w => congrArg (fun u => E nil u ltT.ex) (funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun i => i.elim0) i) i))) this
    have sF : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => F (v 0) (v 1) (v 2) (v 3) := by
      refine Sig0.or (Sig0.and (Fn.eqF (.var 3) sE) ?_) (sig_exle (R := fun w z => Q (w 2) (cns z (cns (w 1) (cns (w 0) nil))) (w 3)) (.var 2) sQ)
      have := (sig_cod (𝔐 := 𝔐))
      refine (Sig0.not (Sig0.and (Sig0.and (this.ap1 (.var 1)) (this.ap1 (.var 0))) (sig_clt.ap2 (.var 1) (.var 0)))).of_iff fun w => not_congr ?_
      rw [← ltF_eq, sat_ltF]; rfl
    have sN : Fn fun v : Fin 3 → 𝔐.N => Sub (Rac.ev 0 NN) (v 0) := fn_Sub.app2 (.const _) (.var 0)
    have sH : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => H (v 0) (v 1) (v 2) := by
      refine Sig0.or (Fn.eqF (.var 2) sN) (sig_exle (R := fun w y => G (w 0) y (w 1) (w 2)) (.var 1) ?_)
      refine Sig0.or (Fn.eqF (.var 3) (fn_Sub.app2 (fn_Sub.app2 (.const _) (.var 1)) (.var 0))) (Sig0.or ?_ (sig_lne (.var 3)))
      exact sF.fn (σ := ![fun w : Fin 4 → 𝔐.N => w 1, fun w => w 0, fun w => w 2, fun w => w 3]) (by intro i; fin_cases i; exacts [.var 1, .var 0, .var 2, .var 3])
    refine Sig0.or (Fn.eqF (.var 1) (.const _)) (sig_exle (R := fun w x => H x (w 0) (w 1)) (.var 0) ?_)
    exact sH.fn (σ := ![fun w : Fin 3 → 𝔐.N => w 0, fun w => w 1, fun w => w 2]) (by intro i; fin_cases i; exacts [.var 0, .var 1, .var 2])
  · have c1 (x y : 𝔐.N) : Cls (p + x + y) (B + B) (G x y) := by
      have p2' : 1 + 1 ≤ p + x + y := (p2.trans le_self_add).trans le_self_add
      refine ((Cls.exf q x0 p2' (v := cns y (cns x nil)) fun i => ?_).or (lne_cls _ _)).add p2' ?_ ?_ ?_
      · exact Fin.cases le_add_self (fun i => Fin.cases (le_add_self.trans le_self_add) (fun i => i.elim0) i) i
      · rintro X rfl; rw [(ev_N0 x y).2, ev_N2]; exact cj_ntru (.inl cj_An)
      · rintro P rfl -
        rw [(ev_N0 x y).2, ev_N2]
        by_cases s : Syn.Sat ltF (cns y (cns x nil)) (nil : Fin 0 → 𝔐.sets)
        · refine ⟨1, one_le_pw ((le_trans le_self_add p2' : (1 : 𝔐.N) ≤ _)) _, .inr ?_⟩
          obtain ⟨⟨a, b⟩, l⟩ := (sat_ltF 𝔐 _ _).mp s
          have e : chi y x = 1 := chi_one.mpr ⟨a, b, l⟩
          rw [sub_An, if_neg one_ne, e, _root_.zero_add]; exact lne 1
        · refine ⟨0, _root_.zero_le, .inl (.inl ⟨by rw [sub_An, if_pos rfl, ltF_eq], by rwa [← ltF_eq]⟩)⟩
      · rintro P rfl c; rw [(ev_N0 x y).2, ev_N2] at c; exact absurd c (cj_dj cj_An)
    have c2 (x : 𝔐.N) : Cls (p + x) (B + B + (B + B)) (H x) := by
      have p2' : 1 + 1 ≤ p + x := p2.trans le_self_add
      refine (Cls.ex (W := G x) p2' (c1 x)).add p2' ?_ ?_ ?_
      · rintro X rfl; rw [(ev_N0 x 0).1, N1, ev_Ex]; exact cj_ntru (.inr dj_Ex)
      · rintro P rfl c; rw [(ev_N0 x 0).1, N1, ev_Ex] at c; exact absurd dj_Ex (cj_dj c)
      · rintro P rfl - m; exact ⟨m, le_rfl, .inl rfl⟩
    refine (Cls.ex (W := H) p2 c2).add p2 ?_ ?_ ?_
    · rintro X rfl; rw [NN, ev_Ex]; exact cj_ntru (.inr dj_Ex)
    · rintro P rfl c; rw [NN, ev_Ex] at c; exact absurd dj_Ex (cj_dj c)
    · rintro P rfl - m; exact ⟨m, le_rfl, .inl rfl⟩
end

/-! ### The derivation -/

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
theorem ev_nm (x : 𝔐.N) : Rac.ev 0 (nm x) = cst x := by
  refine strong1 (R := fun x => Rac.ev 0 (nm x) = cst x) (by rdd [Rac.fn_ev.app2, Unprov.fn_nm.app1]) (fun x ih => ?_) x
  rcases zero_or_succ x with rfl | ⟨x, rfl⟩
  · rw [nm_zero]; exact (Rac.ev_cst _ _)
  · rw [nm_succ, Rac.ev_Ad (ih x (lt_succ_self x)) (Rac.ev_Sc (Rac.ev_cst _ _)), _root_.zero_add]
theorem ev_at1 (φ : Fml Syn.Tm 1 0) (y : 𝔐.N) : Rac.ev 0 (at1 φ y) = E nil (fun _ => y) φ := by
  rw [← gC_emb1]
  exact ev_gC (fun i => by rw [Fin.fin_one_eq_zero i]; exact ev_nm y) φ
/-- **The negations of the `Nd c` are cut away.** W contains ¬U, the false inequations and x. -/
theorem cut_nd {W : 𝔐.N → Prop} (hW : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => W (v 0)) (hN : W (Rac.ev 0 NN)) (hl : ∀ c, W (Ne' (cst c) (cst c))) {x : 𝔐.N} (hx : W (Rac.ev 0 x)) (h : TP x) :
    ∃ d : 𝔐.N, Der 0 d ∧ ∀ Y, Mem Y (need d) → W (Rac.ev 0 Y) := by
  obtain ⟨e, he, m⟩ := h
  set l := Gts.need e with hel
  have key : ∀ n, ∃ d : 𝔐.N, Der 0 d ∧ ∀ Y, Y < need d → Mem Y (need d) → W (Rac.ev 0 Y) ∨ (Mem Y l ∧ n ≤ Y) := by
    refine RCA0.induction (fun n => ∃ d : 𝔐.N, Der 0 d ∧ ∀ Y, Y < need d → Mem Y (need d) → W (Rac.ev 0 Y) ∨ (Mem Y l ∧ n ≤ Y))
      (Sig1.mk (R := fun v d => Der 0 d ∧ ∀ Y, Y < need d → Mem Y (need d) → W (Rac.ev 0 Y) ∨ (Mem Y l ∧ v 0 ≤ Y)) (by gdd [sig_der.ap2, sig_mem.ap2, hW.ap1, fn_need.app1, Rac.fn_ev.app2])) ?_ ?_
    · obtain ⟨d, hd, k⟩ := dv_emb (V := 0) (Γ := {Y | Mem Y l}) ⟨e, he, fun X r => r⟩
      exact ⟨d, hd, fun Y _ y => .inr ⟨k Y y, _root_.zero_le⟩⟩
    · rintro n ⟨d, hd, k⟩
      have D : DV 0 {Y : 𝔐.N | W (Rac.ev 0 Y) ∨ (Mem Y l ∧ n ≤ Y)} := ⟨d, hd, fun Y y => k Y (mem_lt y) y⟩
      suffices D' : DV 0 {Y : 𝔐.N | W (Rac.ev 0 Y) ∨ (Mem Y l ∧ n + 1 ≤ Y)} by
        obtain ⟨d, hd, k⟩ := D'; exact ⟨d, hd, fun Y _ y => k Y y⟩
      have st (Y : 𝔐.N) (h : n ≤ Y) : Y = n ∨ n + 1 ≤ Y := (h.eq_or_lt).imp Eq.symm fun l => (lt_succ_le _ _).mp (add_lt_add_left l 1)
      by_cases r : Mem n l
      · rcases m n r with rfl | ⟨c, hc, e⟩
        · refine D.mono ?_
          rintro Y (w | ⟨a, b⟩)
          · exact .inl w
          · rcases st Y b with rfl | b; exacts [.inl hx, .inr ⟨a, b⟩]
        · have fc := fm_at1 ndF c
          refine DV.cut (C := at1 ndF c) ((nd_at hc).mono ?_) (D.mono ?_) (fm_emb fc)
          · rintro Y (rfl | rfl | rfl)
            · exact .inl rfl
            · exact .inr (.inl hN)
            · exact .inr (.inl (by rw [ev_Ne, ev_nm, Rac.ev_cst]; exact hl c))
          · rintro Y (w | ⟨a, b⟩)
            · exact .inr (.inl w)
            · rcases st Y b with rfl | b
              · exact .inl (e.trans (ng_emb fc).symm)
              · exact .inr (.inr ⟨a, b⟩)
      · refine D.mono ?_
        rintro Y (w | ⟨a, b⟩)
        · exact .inl w
        · rcases st Y b with rfl | b; exacts [absurd a r, .inr ⟨a, b⟩]
  obtain ⟨d, hd, k⟩ := key l
  exact ⟨d, hd, fun Y y => (k Y (mem_lt y) y).resolve_right fun ⟨a, b⟩ => absurd (mem_lt a) (not_lt.mpr b)⟩
theorem val_nil : Val (0 : 𝔐.N) := fun G h => absurd h mem_nil
/-- **1-consistency of S with the formulas `Nd c`**: from the finite form of Kruskal's theorem for terms over c, g, f, in every model of RCA₀. -/
theorem tp_true (f : Fin3 (𝔐 := 𝔐) Tgf) {θ : Fml Syn.Tm 2 0} (b : Bdd θ) {y : 𝔐.N} (h : TP (at1 θ.ex y)) : Syn.Sat θ.ex (fun _ => y) nil := by
  by_contra H
  obtain ⟨B, Q, q⟩ := fam b (fun i => i.elim0) (C := (nil : Fin 0 → 𝔐.N)) (V := nil)
  obtain ⟨B', W', s', c', n'⟩ := nn_cls (𝔐 := 𝔐)
  have p2 : (1 : 𝔐.N) + 1 ≤ 1 + 1 + y := le_self_add
  let W (S X : 𝔐.N) : Prop := (((X = E nil (fun _ => y) θ.ex ∧ ¬ Syn.Sat θ.ex (fun _ => y) (nil : Fin 0 → 𝔐.sets)) ∨ ∃ x, x ≤ S ∧ Q S (cns x fun _ => y) X) ∨ W' S X) ∨ Lne X
  have c : Cls (1 + 1 + y) (B + B + B') W := (((Cls.exf q x0 p2 (v := fun _ => y) fun _ => le_add_self).wide p2 le_self_add).or ((c' _ p2).wide p2 le_add_self)).or (lne_cls _ _)
  have w : Safe (1 + 1 + y) (B + B + B') W := ⟨c, by
    refine Sig0.or (Sig0.or (Sig0.or ((Fn.eqF (.var 1) (.const (E nil (fun _ => y) θ.ex))).of_iff fun _ => and_iff_left H) (sig_exle (R := fun w x => Q (w 0) (cns x fun _ => y) (w 1)) (.var 0) ?_)) s') (sig_lne (.var 1))
    refine (q.app (σ := Fin.cons (fun w : Fin 3 → 𝔐.N => w 0) fun i _ => y) (fun i => Fin.cases (.var 0) (fun i => .const _) i) (.var 1) (.var 2)).of_iff fun w => ?_
    exact iff_of_eq (congrArg (fun u => Q (w 1) u (w 2)) (funext fun i => Fin.cases rfl (fun _ => rfl) i))⟩
  exact no_safe f w val_nil (cut_nd (W := W 0) (w.sig.ap2 (.const 0) (.var 0)) (.inl (.inr n')) (fun c => .inr (lne c)) (.inl (.inl (.inl ⟨ev_at1 _ _, H⟩))) h)
theorem ftm_fnd (h : Syn.Tru 𝔐 fndSent) : Fin3 (𝔐 := 𝔐) Tgf := (tru_ftmSent 𝔐).mp ((Syn.sat_iff.mp (Feq.ftm_fnd_iff_prv.sound 𝔐 (rca_iff.mpr inferInstance))).mpr h)
end

/-! ### The sentences -/

/-- **RCA₀ derives: the finite statement on canonical codes gives the truth of each ∃x θ(x, y) that is derivable from S and the `Nd c`**, for each bounded θ. -/
theorem fnd_rft {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (fndSent ⟹ RfT θ) := Fnf.Pit.prv_impl fun 𝔐 _ h => (tru_RfT 𝔐 θ).mpr fun y k => tp_true (ftm_fnd h) b k
/-- **The same from the finite form of Kruskal's theorem for terms over c, g, f.** -/
theorem ftm_rft {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv RCA (ftmSent ⟹ RfT θ) := Fnf.Pit.prv_impl fun 𝔐 _ h => (tru_RfT 𝔐 θ).mpr fun y k => tp_true ((tru_ftmSent 𝔐).mp h) b k
/-- The derivation in Peano arithmetic. -/
theorem fnd_rft_pa {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Prv PAx (fndSent ⟹ RfT θ) := cons_rca (fnd_rft b) (ar_and.mpr ⟨ar_fnd, ar_RfT b⟩)
/-- **RCA₀ with the finite statement and RCA₀ with the scheme `RFN` have the same theorems.** -/
theorem rfn_eqv {φ : Sentence} : Prv (RCA ∪ {fndSent}) φ ↔ Prv (RCA ∪ RFN) φ := by
  constructor
  · intro h
    refine prv_iff.{0}.mpr fun 𝔐 M => h.sound 𝔐 ?_
    rintro χ (r | rfl)
    · exact M χ (.inl r)
    · exact rfn_fnd.sound 𝔐 M
  · intro h
    refine prv_iff.{0}.mpr fun 𝔐 M => h.sound 𝔐 ?_
    rintro χ (r | ⟨θ, b, rfl⟩)
    · exact M χ (.inl r)
    · exact sat_imp.mp ((fnd_rft b).sound 𝔐 fun χ r => M χ (.inl r)) (M _ (.inr rfl))
/-- All sentences `RfT θ` are true on ℕ. -/
theorem rfn_nat {θ : Fml Syn.Tm 2 0} (b : Bdd θ) : Syn.Tru standard (RfT θ) := sat_imp.mp ((fnd_rft b).sound standard (rca_iff.mpr inferInstance)) Feq.fndSent_nat
end LogicUnity.CrossRepo.WeakBase.Rac.Tib
