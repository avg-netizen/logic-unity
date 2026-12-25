import LogicUnity.CrossRepo.RoadWeakBaseFinCodMain
import LogicUnity.CrossRepo.RoadWeakBaseExactDec
import LogicUnity.CrossRepo.RoadWeakBasePitSen

/-!
# WEAK BASE: the finite forms for terms and for canonical codes as sentences ∀k ∃w θ with bounded θ

As `RoadWeakBasePitSen` for all recognized tapes.
* `Goo`, `goo_iff`: if the members within the bound have codes ≤ c, "each sequence of n members within the bound has a good pair" is equivalent to the same for the lists with a code ≤ Rp c n; so the quantifier over the sequences is bounded.
* `tc m`, `le_tc`: a term over c, g, h, f with at most m symbols has a code ≤ tc m, an explicit function.
* **`flcPi2`**, **`fouPi2`**, **`ftmPi2`**: sentences ∀k ∃w θ; **`pi2_shape`**: θ is bounded (`Bdd`) and has no set variable. **`flc_pi2_prv`**, **`fou_pi2_prv`**, **`ftm_pi2_prv`**: RCA₀ derives that they are equivalent to `flcArSent`, `fouSent`, `ftmSent`. `sml_pi2_prv`: `flcPi2` is also equivalent to `smlSent`.

In the sentences w bounds n together with a witness that n is good.
Not claimed: a sentence in which w is the number n itself; anything on the size of n; that no simpler form exists.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinCod
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit RCA0 Urd
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh ff Cx cx_iff sig_cx sig_all All Shp)
open LogicUnity.CrossRepo.WeakBase.Ftm (sy fn_sy sy_def sy_cc sy_gg sy_ff ftmSent tru_ftmSent Fin3)
open LogicUnity.CrossRepo.WeakBase.Fsp.Tib (sy_hh)
open LogicUnity.CrossRepo.WeakBase.Uni (Fou NoK sig_noK)
open LogicUnity.CrossRepo.WeakBase.Kcn (GF sig_gf Tgf)
open LogicUnity.CrossRepo.WeakBase.FinSep (fouSent tru_fouSent)
open LogicUnity.CrossRepo.WeakBase.FinTap (smlSent)

set_option autoImplicit false
set_option linter.unusedVariables false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-- **Each sequence of n members of C, the member number i of size at most b(i), has a good pair**, with a bounded quantifier for the sequence. -/
def Goo (C : 𝔐.N → Prop) (z : 𝔐.N → 𝔐.N) (E : 𝔐.N → 𝔐.N → Prop) (b : 𝔐.N → 𝔐.N) (c n : 𝔐.N) : Prop :=
  ∀ L, L < Rp c n + 1 → (∀ i, i < n → C (nth L i) ∧ z (nth L i) ≤ b i) → ∃ i, i < n ∧ ∃ j, j < n ∧ (i < j ∧ E (nth L i) (nth L j))
theorem goo_iff {C : 𝔐.N → Prop} {z : 𝔐.N → 𝔐.N} {E : 𝔐.N → 𝔐.N → Prop} {b : 𝔐.N → 𝔐.N} {c n : 𝔐.N} (hc : ∀ i, i < n → ∀ U, C U → z U ≤ b i → U ≤ c) :
    (∀ s : 𝔐.N, (∀ i, i < n → C (ent s i) ∧ z (ent s i) ≤ b i) → ∃ i j, i < j ∧ j < n ∧ E (ent s i) (ent s j)) ↔ Goo C z E b c n := by
  constructor
  · intro H L _ h
    have sp := mkS_spec (𝔐 := 𝔐) (g := fun i => nth L i) (by rdd [fn_nth.app2]) n
    obtain ⟨i, j, l, l', e⟩ := H (mkS n fun i => nth L i) fun i hi => by rw [sp.2.2 i hi]; exact h i hi
    rw [sp.2.2 i (l.trans l'), sp.2.2 j l'] at e
    exact ⟨i, l.trans l', j, l', l, e⟩
  · intro H s h
    obtain ⟨L, l, e⟩ := list_of s c n fun i hi => hc i hi _ (h i hi).1 (h i hi).2
    obtain ⟨i, hi, j, hj, l', a⟩ := H L ((lt_succ_le _ _).mpr l) fun i hi => by rw [e i hi]; exact h i hi
    rw [e i hi, e j hj] at a
    exact ⟨i, j, l', hj, a⟩

/-! ### A bound for the terms -/

open Classical in
theorem tc_ex : ∃ F : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => F (v 0)) ∧ ∀ m, F m = if m = 0 then cc else node (1 + 1 + 1) (F (pd m)) (F (pd m)) (F (pd m)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun m s => if m = 0 then cc else node (1 + 1 + 1) (ent s (pd m)) (ent s (pd m)) (ent s (pd m))) (by unfold cc; tdd)
  refine ⟨F, hF, fun m => ?_⟩
  obtain ⟨s, h, val⟩ := e m
  rw [h]; split_ifs with h
  · rfl
  · rw [val _ (pd_lt h)]
/-- **The bound for the terms with at most m symbols.** -/
noncomputable def tc (m : 𝔐.N) : 𝔐.N := tc_ex.choose m
theorem fn_tc : Fn fun v : Fin 1 → 𝔐.N => tc (v 0) := tc_ex.choose_spec.1
theorem tc_def (m : 𝔐.N) : open Classical in tc m = if m = 0 then cc else node (1 + 1 + 1) (tc (pd m)) (tc (pd m)) (tc (pd m)) := tc_ex.choose_spec.2 m
theorem tc_succ (m : 𝔐.N) : tc (m + 1) = node (1 + 1 + 1) (tc m) (tc m) (tc m) := by rw [tc_def, if_neg (succ_ne_zero _), pd_succ]
theorem cc_tc (m : 𝔐.N) : cc ≤ tc m := by
  refine strong1 (R := fun m => cc ≤ tc m) (by unfold cc; rdd [fn_tc.app1]) (fun m ih => ?_) m
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · rw [tc_def, if_pos rfl]
  · rw [tc_succ]; exact (ih m (lt_succ_self m)).trans (lt_node _ _ _ _).1.le
theorem node_le {j j' x x' y y' z z' : 𝔐.N} (hj : j ≤ j') (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') : node j x y z ≤ node j' x' y' z' :=
  cons_mono (add_le_add_left hj 1) (cons_mono hx (cons_mono hy hz))
/-- **A term over c, g, h, f with at most m symbols has a code ≤ tc m.** -/
theorem le_tc {t m : 𝔐.N} (h : Fou t) (l : sy t ≤ m) : t ≤ tc m := by
  refine strong2 (R := fun t m => Fou t → sy t ≤ m → t ≤ tc m) (by rdd [sig_fou.ap1, fn_sy.app1, fn_tc.app1]) (fun t ih m h l => ?_) t m h l
  have two : (1 + 1 : 𝔐.N) ≤ 1 + 1 + 1 := le_self_add
  rcases Uni.fo_iff.mp h with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩ | ⟨x, y, z, rfl, hx, hy, hz⟩
  · exact cc_tc m
  all_goals
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · exfalso; first | rw [sy_gg] at l | rw [sy_hh, _root_.add_assoc, _root_.add_assoc] at l | rw [sy_ff, _root_.add_assoc, _root_.add_assoc] at l
      exact one_ne (le_antisymm (le_self_add.trans l) _root_.zero_le)
    rw [tc_succ]
  · rw [sy_gg] at l
    have a : sy x ≤ m := le_of_add_le_add_right ((le_of_eq (by ring)).trans l)
    exact node_le le_rfl (cc_tc m) (cc_tc m) (ih _ (lt_node _ _ _ _).2.2 m hx a)
  · rw [sy_hh] at l
    have a : sy x + sy y + 1 ≤ m := le_of_add_le_add_right ((le_of_eq (by ring)).trans l)
    exact node_le _root_.zero_le (ih _ (lt_node _ _ _ _).1 m hx ((le_self_add.trans le_self_add).trans a)) (ih _ (lt_node _ _ _ _).2.1 m hy ((le_add_self.trans le_self_add).trans a)) (cc_tc m)
  · rw [sy_ff] at l
    have a : sy x + sy y + sy z ≤ m := le_of_add_le_add_right ((le_of_eq (by ring)).trans l)
    exact node_le two (ih _ (lt_node _ _ _ _).1 m hx ((le_self_add.trans le_self_add).trans a)) (ih _ (lt_node _ _ _ _).2.1 m hy ((le_add_self.trans le_self_add).trans a)) (ih _ (lt_node _ _ _ _).2.2 m hz (le_add_self.trans a))

/-- The finite forms with bounded quantifiers behind ∀k ∃n. -/
theorem flc_goo : Flc 𝔐 ↔ ∀ k : 𝔐.N, ∃ n : 𝔐.N, Goo Cod leng Cov (fun i => k + i) (cap (k + n)) n :=
  forall_congr' fun k => exists_congr fun n => goo_iff fun i hi U h l => le_cap (ls_cod h) h.1 (l.trans (add_le_add_right hi.le k))
theorem fin_goo {C : 𝔐.N → Prop} (hC : ∀ t, C t → Fou t) : Fin3 C ↔ ∀ k : 𝔐.N, ∃ n : 𝔐.N, Goo C sy Emb (fun i => k + i) (tc (k + n)) n :=
  forall_congr' fun k => exists_congr fun n => goo_iff fun i hi U h l => le_tc (hC U h) (l.trans (add_le_add_right hi.le k))
end

/-! ### The formulas -/

noncomputable section
open Classical in
def pSy : PfF (n := 1) (k := 0) fun _ _ v _ => sy (v 0) :=
  .reco (fun _ _ G t => if t = node (lb t) (t1 t) (t2 t) (t3 t) then (if lb t = 1 + 1 + 1 then 1 + G (t3 t) else 1 + G (t1 t) + G (t2 t) + G (t3 t)) else 1) (by pfr) (fun _ _ => fn_sy) (fun _ _ t => sy_def t) fun 𝔐 _ G G' t h => by
    by_cases e : t = 0
    · subst e; simp [fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm]
    · simp only [h _ (t1_lt e), h _ (t2_lt e), h _ (t3_lt e)]
open Classical in
def pTc : PfF (n := 1) (k := 0) fun _ _ v _ => tc (v 0) :=
  .reco (fun _ _ G m => if m = 0 then cc else node (1 + 1 + 1) (G (pd m)) (G (pd m)) (G (pd m))) (by unfold cc; pfr) (fun _ _ => fn_tc) (fun _ _ m => tc_def m) fun 𝔐 _ G G' m h => by
    by_cases e : m = 0
    · simp [e]
    · simp only [h _ (pd_lt e)]
open Classical in
def pCx {A : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (hA : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => A 𝔐 (v 0))
    (a : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => A 𝔐 (v 0)) : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Cx (A 𝔐) Ktc.All (v 0) :=
  (Pf.eqF (PfF.reco (F := fun 𝔐 _ t => if Cx (A 𝔐) Ktc.All t then 1 else 0) (fun 𝔐 _ G t => if t = atom (1 + 1) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ A 𝔐 (lb t) ∧ ((lb t = 0 ∧ t3 t = atom (1 + 1)) ∨ (lb t = 1 ∧ t3 t = atom (1 + 1) ∧ (0 : 𝔐.N) = 0) ∨ lb t = 1 + 1 ∨ (lb t = 1 + 1 + 1 ∧ t1 t = atom (1 + 1) ∧ t2 t = atom (1 + 1))) ∧
      G (t1 t) = 1 ∧ G (t2 t) = 1 ∧ G (t3 t) = 1) then 1 else 0) (by pfr [a.ap1]) (fun 𝔐 _ => .ite (sig_cx (hA 𝔐) sig_all) (.const _) (.const _))
    (fun 𝔐 _ t => by
      have e (x : 𝔐.N) : ((if Cx (A 𝔐) Ktc.All x then (1 : 𝔐.N) else 0) = 1) = Cx (A 𝔐) Ktc.All x := by by_cases c : Cx (A 𝔐) Ktc.All x <;> simp [c, one_ne.symm]
      simp only [e]
      exact if_congr ((cx_iff (hA 𝔐) sig_all).trans (by simp only [Shp, Ktc.All, cc])) rfl rfl) fun 𝔐 _ G G' t h => by
        by_cases e : t = 0
        · subst e; simp [atom, fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm, (cons_ne _ _).symm]
        · simp only [h _ (t1_lt e), h _ (t2_lt e), h _ (t3_lt e)]) .one).cast fun 𝔐 _ v _ => by
    by_cases c : Cx (A 𝔐) Ktc.All (v 0 : 𝔐.N) <;> simp [c, one_ne.symm]
/-- "t is a term over c, g, h, f", "t is a term over c, g, f". -/
def pFou : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Fou (v 0 : 𝔐.N) := pCx (A := fun _ _ => NoK) (fun _ _ => sig_noK) (by unfold NoK; pfr)
def pTgf : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => Tgf (v 0 : 𝔐.N) := pCx (A := fun _ _ => GF) (fun _ _ => sig_gf) (by unfold GF; pfr)

/-- **"n is good for k"** and its negation are each ∃x θ with bounded θ, if the class, the size, the relation and the bound for the codes are of this kind. The variable number 0 is n, the variable number 1 is k. -/
def pGoo {C : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} {z c : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N} {E : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → Prop}
    (hC : Pf (n := 1) (k := 0) fun 𝔐 _ v _ => C 𝔐 (v 0)) (hz : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => z 𝔐 (v 0)) (hE : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => E 𝔐 (v 0) (v 1)) (hc : PfF (n := 1) (k := 0) fun 𝔐 _ v _ => c 𝔐 (v 0)) :
    Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Goo (C 𝔐) (z 𝔐) (E 𝔐) (fun i => v 1 + i) (c 𝔐 (v 1 + v 0)) (v 0) :=
  .ball (B := fun 𝔐 _ v _ => Rp (c 𝔐 (v 1 + v 0)) (v 0) + 1) (R := fun 𝔐 _ v L _ => (∀ i, i < v 0 → C 𝔐 (nth L i) ∧ z 𝔐 (nth L i) ≤ v 1 + i) → ∃ i, i < v 0 ∧ ∃ j, j < v 0 ∧ (i < j ∧ E 𝔐 (nth L i) (nth L j)))
    (.add (.app2 (F := fun _ _ c m => Rp c m) dRp (.app1 (F := fun 𝔐 _ N => c 𝔐 N) hc (.add (.var 1) (.var 0))) (.var 0)) .one)
    (.imp (.ball (B := fun 𝔐 _ w _ => w 1) (R := fun 𝔐 _ w i _ => C 𝔐 (nth (w 0) i) ∧ z 𝔐 (nth (w 0) i) ≤ w 2 + i) (.var 1)
        (.and (.ap1 (P := fun 𝔐 _ U => C 𝔐 U) hC (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.var 0)))
          (.leF (.app1 (F := fun 𝔐 _ U => z 𝔐 U) hz (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.var 0))) (.add (.var 3) (.var 0)))))
      (.bex (B := fun 𝔐 _ w _ => w 1) (R := fun 𝔐 _ w i _ => ∃ j, j < w 1 ∧ (i < j ∧ E 𝔐 (nth (w 0) i) (nth (w 0) j))) (.var 1)
        (.bex (B := fun 𝔐 _ w _ => w 2) (R := fun 𝔐 _ w j _ => w 0 < j ∧ E 𝔐 (nth (w 1) (w 0)) (nth (w 1) j)) (.var 2)
          (.and (.ltF (.var 1) (.var 0)) (.ap2 (P := fun 𝔐 _ U V => E 𝔐 U V) hE (.app2 (F := fun _ _ l i => nth l i) dnth (.var 2) (.var 1)) (.app2 (F := fun _ _ l i => nth l i) dnth (.var 2) (.var 0)))))))

def flcSg : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => ∃ n : 𝔐.N, Goo Cod leng Cov (fun i => v 0 + i) (cap (v 0 + n)) n :=
  .ex (R := fun 𝔐 _ v n _ => Goo Cod leng Cov (fun i => v 0 + i) (cap (v 0 + n)) n) (pGoo (C := fun _ _ => Cod) (z := fun _ _ => leng) (E := fun _ _ => Cov) (c := fun _ _ => cap) Feq.Dec.pCod dleng dCov dcap).pos
def fouSg : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => ∃ n : 𝔐.N, Goo Fou sy Emb (fun i => v 0 + i) (tc (v 0 + n)) n :=
  .ex (R := fun 𝔐 _ v n _ => Goo Fou sy Emb (fun i => v 0 + i) (tc (v 0 + n)) n) (pGoo (C := fun _ _ => Fou) (z := fun _ _ => sy) (E := fun _ _ => Emb) (c := fun _ _ => tc) pFou pSy dEmb pTc).pos
def ftmSg : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => ∃ n : 𝔐.N, Goo Tgf sy Emb (fun i => v 0 + i) (tc (v 0 + n)) n :=
  .ex (R := fun 𝔐 _ v n _ => Goo Tgf sy Emb (fun i => v 0 + i) (tc (v 0 + n)) n) (pGoo (C := fun _ _ => Tgf) (z := fun _ _ => sy) (E := fun _ _ => Emb) (c := fun _ _ => tc) pTgf pSy dEmb pTc).pos

/-- **The finite form of covering for canonical codes**, as a sentence ∀k ∃w θ. -/
def flcPi2 : Sentence := (flcSg.θ.ex).all
/-- **The finite form of Kruskal's theorem for the terms over c, g, h, f**, as a sentence ∀k ∃w θ. -/
def fouPi2 : Sentence := (fouSg.θ.ex).all
/-- **The finite form of Kruskal's theorem for the terms over c, g, f**, as a sentence ∀k ∃w θ. -/
def ftmPi2 : Sentence := (ftmSg.θ.ex).all
/-- **The shape**: ∀k ∃w θ with a bounded formula θ without set variables. -/
theorem pi2_shape : (∃ θ : Fml Tm 2 0, Bdd θ ∧ flcPi2 = θ.ex.all) ∧ (∃ θ : Fml Tm 2 0, Bdd θ ∧ fouPi2 = θ.ex.all) ∧ ∃ θ : Fml Tm 2 0, Bdd θ ∧ ftmPi2 = θ.ex.all :=
  ⟨⟨_, flcSg.b, rfl⟩, ⟨_, fouSg.b, rfl⟩, ⟨_, ftmSg.b, rfl⟩⟩
/-- **RCA₀ derives the equivalences.** -/
theorem flc_pi2_prv : Prv RCA (flcArSent ⟺ flcPi2) := prv_eqv fun 𝔐 _ => (tru_flcArSent 𝔐).trans (flc_goo.trans (tru_pi2 flcSg 𝔐).symm)
theorem fou_pi2_prv : Prv RCA (fouSent ⟺ fouPi2) := prv_eqv fun 𝔐 _ => (tru_fouSent 𝔐).trans ((fin_goo fun _ => id).trans (tru_pi2 fouSg 𝔐).symm)
theorem ftm_pi2_prv : Prv RCA (ftmSent ⟺ ftmPi2) := prv_eqv fun 𝔐 _ => (tru_ftmSent 𝔐).trans ((fin_goo fun _ => Uni.gf_fo).trans (tru_pi2 ftmSg 𝔐).symm)
/-- **RCA₀ derives: the finite form for descents in M_ℓ is equivalent to the sentence `flcPi2`.** -/
theorem sml_pi2_prv : Prv RCA (smlSent ⟺ flcPi2) := prv_iff.{0}.mpr fun 𝔐 M => sat_iff.mpr ((sat_iff.mp (flc_iff_sml.sound 𝔐 M)).symm.trans (sat_iff.mp (flc_pi2_prv.sound 𝔐 M)))
/-- None of the sentences has a set variable. -/
theorem ar_pi2 : Gtz.Ar flcPi2 = true ∧ Gtz.Ar fouPi2 = true ∧ Gtz.Ar ftmPi2 = true := ⟨(ar_bdd flcSg.b rfl :), (ar_bdd fouSg.b rfl :), (ar_bdd ftmSg.b rfl :)⟩
end
end LogicUnity.CrossRepo.WeakBase.FinCod
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.pi2_shape
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.flc_pi2_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.fou_pi2_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.ftm_pi2_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.sml_pi2_prv
#print axioms LogicUnity.CrossRepo.WeakBase.FinCod.ar_pi2
