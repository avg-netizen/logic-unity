import LogicUnity.CrossRepo.RoadWeakBaseKtcLow
import LogicUnity.CrossRepo.RoadWeakBaseSocTree

/-!
# WEAK BASE, the case of Kruskal's theorem, part 5: the sentences, and derivations in RCA₀

Terms over the symbols c (constant), g (one place), h and k (two places), f (three places). Each sentence says that each sequence of terms of a class has t_i embedded in t_j for some i < j.
* `fuSent`: all terms. **`ntSent`**: the terms in which the second place of k contains neither g nor f. `foSent`: the terms without k. `cfSent`: the terms over c and f only.
* **`cov_nt_prv`: RCA₀ derives `covSent ⟺ ntSent`**, where `covSent` (`RoadWeakBaseLinCod`) is the covering principle for recognized tapes.
* So RCA₀ derives ktSent ⟹ fuSent ⟹ covSent ⟹ foSent ⟹ cfSent (`kt_fu_prv`, `fu_cov_prv`, `cov_fo_prv`, `fo_cf_prv`), and `nt_cod_prv`: ntSent ⟹ the canonical codes are a well-order.
* **`nomap_prv`**: RCA₀ derives that, if the covering principle holds, no function maps all terms to terms of `ntSent` without false embeddings.
* `no_map_tr`: the same for all trees of Σ, as a theorem in every model.
* `cf_iff`, `fo_iff`, `nt_iff`, `lab_iff`, `fu_iff`: what the classes are, in each model. On ℕ: `KTm`, `KTm.Le` are the terms and their embedding as inductive types; `le_std`, `nt_std`: the sentence `ntSent` in ℕ speaks about them. `ntSent_nat`: it is true in ℕ.
Neighbour that RCA₀ refutes: `eqtSent_not`, the statement for `cfSent` with equality in place of the embedding.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### The classes -/


section
variable {𝔐 : Model.{0}} [RCA0 𝔐]
/-- Only the symbol f. -/
def IsF (j : 𝔐.N) : Prop := j = 1 + 1
theorem sig_isF : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => IsF (v 0) := by unfold IsF; rdd
/-- All symbols except k. -/
def NoK (j : 𝔐.N) : Prop := ¬ j = 1
theorem sig_noK : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => NoK (v 0) := by unfold NoK; rdd
/-- **The terms over one constant and one symbol with three places.** -/
def Cf (t : 𝔐.N) : Prop := Cx IsF All t
/-- **The terms over c, g, h, f.** -/
def Fou (t : 𝔐.N) : Prop := Cx NoK All t

variable {t : 𝔐.N}
theorem cf_iff : Cf t ↔ t = cc ∨ ∃ x y z, t = ff x y z ∧ Cf x ∧ Cf y ∧ Cf z := by
  obtain ⟨-, n2, -, n4, -, n6⟩ := lab_ne (𝔐 := 𝔐)
  constructor
  · intro h
    rcases cx_cases sig_isF sig_all h with h | ⟨x, y, rfl, -⟩ | ⟨x, y, rfl, -⟩ | h | ⟨x, rfl, -⟩
    · exact .inl h
    · exact absurd ((cx_hh sig_isF sig_all).mp h).1 n2
    · exact absurd ((cx_kk sig_isF sig_all).mp h).1 n4
    · exact .inr h
    · exact absurd ((cx_gg sig_isF sig_all).mp h).1.symm n6
  · rintro (rfl | ⟨x, y, z, rfl, h⟩)
    · exact cx_cc sig_isF sig_all
    · exact (cx_ff sig_isF sig_all).mpr ⟨rfl, h⟩
theorem fo_iff : Fou t ↔ t = cc ∨ (∃ x, t = gg x ∧ Fou x) ∨ (∃ x y, t = hh x y ∧ Fou x ∧ Fou y) ∨ ∃ x y z, t = ff x y z ∧ Fou x ∧ Fou y ∧ Fou z := by
  obtain ⟨n1, -, -, n4, n5, -⟩ := lab_ne (𝔐 := 𝔐)
  constructor
  · intro h
    rcases cx_cases sig_noK sig_all h with h | h | ⟨x, y, rfl, -⟩ | h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact absurd rfl ((cx_kk sig_noK sig_all).mp h).1
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
  · rintro (rfl | ⟨x, rfl, h⟩ | ⟨x, y, rfl, h⟩ | ⟨x, y, z, rfl, h⟩)
    · exact cx_cc sig_noK sig_all
    · exact (cx_gg sig_noK sig_all).mpr ⟨n5.symm, h⟩
    · exact (cx_hh sig_noK sig_all).mpr ⟨n1, h⟩
    · exact (cx_ff sig_noK sig_all).mpr ⟨n4.symm, h⟩
theorem lab_iff : Lab t ↔ t = cc ∨ (∃ x y, t = hh x y ∧ Lab x ∧ Lab y) ∨ ∃ x y, t = kk x y ∧ Lab x ∧ Lab y :=
  ⟨lab_cases, by rintro (rfl | ⟨x, y, rfl, h⟩ | ⟨x, y, rfl, h⟩); exacts [lab_cc, lab_hh.mpr h, lab_kk.mpr h]⟩
theorem nt_iff : Nt t ↔ t = cc ∨ (∃ x y, t = hh x y ∧ Nt x ∧ Nt y) ∨ (∃ x y, t = kk x y ∧ Nt x ∧ Lab y) ∨ (∃ x y z, t = ff x y z ∧ Nt x ∧ Nt y ∧ Nt z) ∨ ∃ x, t = gg x ∧ Nt x :=
  ⟨nt_cases, by rintro (rfl | ⟨x, y, rfl, h⟩ | ⟨x, y, rfl, h⟩ | ⟨x, y, z, rfl, h⟩ | ⟨x, rfl, h⟩); exacts [nt_cc, nt_hh.mpr h, nt_kk.mpr h, nt_ff.mpr h, nt_gg.mpr h]⟩
theorem fu_iff : Fu t ↔ t = cc ∨ (∃ x y, t = hh x y ∧ Fu x ∧ Fu y) ∨ (∃ x y, t = kk x y ∧ Fu x ∧ Fu y) ∨ (∃ x y z, t = ff x y z ∧ Fu x ∧ Fu y ∧ Fu z) ∨ ∃ x, t = gg x ∧ Fu x := by
  constructor
  · intro h
    rcases cx_cases sig_all sig_all h with h | h | ⟨x, y, e, -, h⟩ | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl ⟨x, y, e, h⟩)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr h)))]
  · rintro (rfl | ⟨x, y, rfl, h⟩ | ⟨x, y, rfl, h⟩ | ⟨x, y, z, rfl, h⟩ | ⟨x, rfl, h⟩)
    exacts [cx_cc sig_all sig_all, (cx_hh sig_all sig_all).mpr ⟨trivial, h⟩, (cx_kk sig_all sig_all).mpr ⟨trivial, trivial, h⟩, (cx_ff sig_all sig_all).mpr ⟨trivial, h⟩, (cx_gg sig_all sig_all).mpr ⟨trivial, h⟩]
theorem cf_fo (h : Cf t) : Fou t := cx_mono sig_isF sig_all sig_noK sig_all (fun j (h : j = 1 + 1) => show ¬ j = 1 by rw [h]; exact two_ne.2) (fun _ h => h) h
theorem fo_nt (h : Fou t) : Nt t := by
  refine strong1 (R := fun t => Fou t → Nt t) (by rdd [(sig_cx sig_noK sig_all).ap1, sig_nt.ap1]) (fun t ih h => ?_) t h
  rcases fo_iff.mp h with rfl | ⟨x, rfl, a⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, c⟩
  · exact nt_cc
  · exact nt_gg.mpr (ih _ (lt_node _ _ _ _).2.2 a)
  · exact nt_hh.mpr ⟨ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b⟩
  · exact nt_ff.mpr ⟨ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b, ih _ (lt_node _ _ _ _).2.2 c⟩
/-- All terms are trees of Σ. -/
theorem fu_tr (h : Fu t) : Tr sig4 sig4 t := by
  have p (x : 𝔐.N) : x < x + 1 := lt_succ_self x
  have l2 : (1 + 1 : 𝔐.N) < sig4 := (p _).trans (p _)
  have l1 : (1 : 𝔐.N) < sig4 := (p _).trans l2
  have l0 : (0 : 𝔐.N) < sig4 := zero_lt_one'.trans l1
  have c : Tr sig4 sig4 (cc : 𝔐.N) := tr_atom.mpr l2
  refine strong1 (R := fun t => Fu t → Tr sig4 sig4 t) (by rdd [sig_fu.ap1, sig_tr.ap1]) (fun t ih h => ?_) t h
  rcases fu_iff.mp h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, d⟩ | ⟨x, rfl, a⟩
  · exact c
  · exact tr_node.mpr ⟨l0, ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b, c⟩
  · exact tr_node.mpr ⟨l1, ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b, c⟩
  · exact tr_node.mpr ⟨l2, ih _ (lt_node _ _ _ _).1 a, ih _ (lt_node _ _ _ _).2.1 b, ih _ (lt_node _ _ _ _).2.2 d⟩
  · exact tr_node.mpr ⟨p _, c, c, ih _ (lt_node _ _ _ _).2.2 a⟩
omit [RCA0 𝔐] in
/-- A smaller class. -/
theorem good_sub {S T : 𝔐.N → Prop} {E : 𝔐.N → 𝔐.N → Prop} (w : GoodPairs {x | T x} E) (h : ∀ x, S x → T x) : GoodPairs {x | S x} E := fun F f dom => w F f fun n => h _ (dom n)
/-- **If the covering principle holds, no function of the model maps all trees of Σ to `Nt` without false embeddings.** So KT(Σ) is not obtained from the principle by a map of trees that reflects the embedding. -/
theorem no_map_tr (w : GoodPairs {U : 𝔐.N | Rcg U} Cov) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ x, Tr sig4 sig4 x → Nt (f.val x)) ∧ ∀ x x', Tr sig4 sig4 x → Tr sig4 sig4 x' → Emb (f.val x) (f.val x') → Emb x x' :=
  no_map sig_tr sig_emb (cov_iff_nt.mp w) (fun _ h => fu_tr (nt_fu h)) (fu_tr kg_fu) fun _ => kg_far
end

/-! ### Their formulas -/

/-- The clauses for a class of terms, from formulas for the symbols and for the condition on the second place of k. -/
def dCx {A P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (hA : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => A 𝔐 (v 0)) (hP : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P 𝔐 (v 0))
    (a : Df (n := 1) (k := 0) fun 𝔐 _ v _ => A 𝔐 (v 0)) (p : Df (n := 1) (k := 0) fun 𝔐 _ v _ => P 𝔐 (v 0)) : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Cx (A 𝔐) (P 𝔐) (v 0) :=
  .rec1 (fun 𝔐 _ R t => t = atom (1 + 1) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ A 𝔐 (lb t) ∧ ((lb t = 0 ∧ t3 t = atom (1 + 1)) ∨ (lb t = 1 ∧ t3 t = atom (1 + 1) ∧ P 𝔐 (t2 t)) ∨ lb t = 1 + 1 ∨ (lb t = 1 + 1 + 1 ∧ t1 t = atom (1 + 1) ∧ t2 t = atom (1 + 1))) ∧
      R (t1 t) ∧ R (t2 t) ∧ R (t3 t))) (by dff [a.ap1, p.ap1])
    (fun _ _ t => t) (fun _ _ => .var 0) (fun 𝔐 _ => sig_cx (hA 𝔐) (hP 𝔐)) (fun 𝔐 _ _ => cx_iff (hA 𝔐) (hP 𝔐)) fun 𝔐 _ R R' t h => by
      by_cases e : t = 0
      · subst e; simp [atom, fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm, (cons_ne _ _).symm]
      · rw [h _ (t1_lt e), h _ (t2_lt e), h _ (t3_lt e)]
def dAny : Df (n := 1) (k := 0) fun 𝔐 _ v _ => All (v 0 : 𝔐.N) := Df.tru
def dLow : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Low (v 0 : 𝔐.N) := by unfold Low; dff
def dIsF : Df (n := 1) (k := 0) fun 𝔐 _ v _ => IsF (v 0 : 𝔐.N) := by unfold IsF; dff
def dNoK : Df (n := 1) (k := 0) fun 𝔐 _ v _ => NoK (v 0 : 𝔐.N) := by unfold NoK; dff
def dLab : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Lab (v 0 : 𝔐.N) := dCx (fun _ _ => sig_low) (fun _ _ => sig_all) dLow dAny
def dNt : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Nt (v 0 : 𝔐.N) := dCx (fun _ _ => sig_all) (fun _ _ => sig_lab) dAny dLab
def dFu : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Fu (v 0 : 𝔐.N) := dCx (fun _ _ => sig_all) (fun _ _ => sig_all) dAny dAny
def dCf : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Cf (v 0 : 𝔐.N) := dCx (fun _ _ => sig_isF) (fun _ _ => sig_all) dIsF dAny
def dFou : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Fou (v 0 : 𝔐.N) := dCx (fun _ _ => sig_noK) (fun _ _ => sig_all) dNoK dAny

/-! ### The sentences -/

def dGnt : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Nt t} Emb := .good (P := fun _ _ t => Nt t) dNt dEmb
def dGfu : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Fu t} Emb := .good (P := fun _ _ t => Fu t) dFu dEmb
def dGfo : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Fou t} Emb := .good (P := fun _ _ t => Fou t) dFou dEmb
def dGcf : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Cf t} Emb := .good (P := fun _ _ t => Cf t) dCf dEmb
/-- **Kruskal's theorem for the terms over c, g, h, k, f in which the second place of k contains neither g nor f.** -/
def ntSent : Sentence := dGnt.φ
/-- Kruskal's theorem for all terms over c, g, h, k, f. -/
def fuSent : Sentence := dGfu.φ
/-- Kruskal's theorem for the terms over c, g, h, f. -/
def foSent : Sentence := dGfo.φ
/-- Kruskal's theorem for the terms over one constant and one symbol with three places. -/
def cfSent : Sentence := dGcf.φ
/-- **What `ntSent` says in a model of RCA₀.** -/
theorem tru_ntSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ntSent ↔ GoodPairs {t : 𝔐.N | Nt t} Emb := dGnt.tru_iff 𝔐
theorem tru_fuSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 fuSent ↔ GoodPairs {t : 𝔐.N | Fu t} Emb := dGfu.tru_iff 𝔐
theorem tru_foSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 foSent ↔ GoodPairs {t : 𝔐.N | Fou t} Emb := dGfo.tru_iff 𝔐
/-- What `cfSent` says in a model of RCA₀. -/
theorem tru_cfSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 cfSent ↔ GoodPairs {t : 𝔐.N | Cf t} Emb := dGcf.tru_iff 𝔐

/-- **RCA₀ derives: the covering principle for recognized tapes holds iff Kruskal's theorem holds for the terms over c, g, h, k, f in which the second place of k contains neither g nor f.** -/
theorem cov_nt_prv : Prv RCA (covSent ⟺ ntSent) := (dCovGood.iff dGnt).prv fun _ _ => cov_iff_nt
/-- RCA₀ derives: KT(Σ) implies Kruskal's theorem for all terms over c, g, h, k, f. -/
theorem kt_fu_prv : Prv RCA (ktSent ⟹ fuSent) := prv_imp dKt dGfu fun _ _ w => good_sub w fun _ => fu_tr
/-- **RCA₀ derives: Kruskal's theorem for the terms over one constant and symbols with 1, 2, 2 and 3 places implies the covering principle.** -/
theorem fu_cov_prv : Prv RCA (fuSent ⟹ covSent) := prv_imp dGfu dCovGood fun _ _ w => good_cov (good_sub w fun _ => nt_fu)
/-- **RCA₀ derives: the covering principle implies Kruskal's theorem for the terms over one constant and symbols with 1, 2 and 3 places.** -/
theorem cov_fo_prv : Prv RCA (covSent ⟹ foSent) := prv_imp dCovGood dGfo fun _ _ w => good_sub (cov_iff_nt.mp w) fun _ => fo_nt
theorem fo_cf_prv : Prv RCA (foSent ⟹ cfSent) := prv_imp dGfo dGcf fun _ _ w => good_sub w fun _ => cf_fo
/-- **RCA₀ derives: the covering principle implies Kruskal's theorem for the terms over one constant and one symbol with three places.** -/
theorem cov_cf_prv : Prv RCA (covSent ⟹ cfSent) := prv_imp dCovGood dGcf fun _ _ w => good_sub (cov_iff_nt.mp w) fun _ h => fo_nt (cf_fo h)
/-- RCA₀ derives: `ntSent` implies that no sequence of canonical codes descends. -/
theorem nt_nd_prv : Prv RCA (ntSent ⟹ ndSent) := prv_imp dGnt dNd fun 𝔐 _ w => by
  have := no_descent_of_good (good_sub (S := fun U : 𝔐.N => Cod U) (good_cov w) fun _ h => rcg_of_cod h)
  unfold NoDescent at this
  simpa only [less_cod, Set.mem_setOf_eq] using this
/-- **RCA₀ derives: `ntSent` implies that the canonical codes are a well-order.** -/
theorem nt_cod_prv : Prv RCA (ntSent ⟹ codSent) := prv_imp dGnt dWO fun 𝔐 _ w =>
  { cod_lin with nd := no_descent_of_good (good_sub (S := fun U : 𝔐.N => Cod U) (good_cov w) fun _ h => rcg_of_cod h) }

/-! ### No coding of all terms -/

/-- There is a function that maps all terms into `Nt` without false embeddings. -/
def dMap : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ x, Fu x → Nt (f.val x)) ∧ ∀ x x', Fu x → Fu x' → Emb (f.val x) (f.val x') → Emb x x' :=
  (Df.exS (n := 0) (k := 0) (R := fun 𝔐 _ _ G _ => IsFun G.1 ∧ (∀ x, Fu x → Nt (Uni.vl G.1 x)) ∧ ∀ x x', Fu x → Fu x' → Emb (Uni.vl G.1 x) (Uni.vl G.1 x') → Emb x x')
    (.and (.isFun 0) (.and (.all (R := fun 𝔐 _ _ x V => Fu x → Nt (Uni.vl (V 0).1 x)) (.imp (.ap1 dFu (.var 0)) (.ap1 (P := fun _ _ t => Nt t) dNt (.vl (.var 0) 0))))
      (.all (R := fun 𝔐 _ _ x V => ∀ x', Fu x → Fu x' → Emb (Uni.vl (V 0).1 x) (Uni.vl (V 0).1 x') → Emb x x')
        (.all (R := fun 𝔐 _ v x' V => Fu (v 0) → Fu x' → Emb (Uni.vl (V 0).1 (v 0)) (Uni.vl (V 0).1 x') → Emb (v 0) x')
          (.imp (.ap1 dFu (.var 1)) (.imp (.ap1 dFu (.var 0)) (.imp (.ap2 dEmb (.vl (.var 1) 0) (.vl (.var 0) 0)) (.ap2 dEmb (.var 1) (.var 0)))))))))).cast fun 𝔐 _ _ _ =>
    ⟨fun ⟨G, g, h⟩ => ⟨G.1, g, by simpa only [vl_val g] using h⟩, fun ⟨G, g, h⟩ => ⟨⟨G, g.mem⟩, g, by simpa only [vl_val g] using h⟩⟩
def mapSent : Sentence := dMap.φ
/-- What `mapSent` says in a model of RCA₀. -/
theorem tru_mapSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 mapSent ↔ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ x, Fu x → Nt (f.val x)) ∧ ∀ x x', Fu x → Fu x' → Emb (f.val x) (f.val x') → Emb x x' := dMap.tru_iff 𝔐
/-- **RCA₀ derives: if the covering principle holds, then no function maps all terms over c, g, h, k, f to terms of `ntSent` without false embeddings.** -/
theorem nomap_prv : Prv RCA (covSent ⟹ ∼mapSent) := prv_imp dCovGood dMap.not fun _ _ => no_map_fu

/-! ### A neighbour that is refuted -/

def dEqt : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => GoodPairs {t : 𝔐.N | Cf t} fun s t => s = t := .good (P := fun _ _ t => Cf t) (E := fun _ _ s t => s = t) dCf (.eqF (.var 0) (.var 1))
def eqtSent : Sentence := dEqt.φ
/-- **With equality in place of the embedding the statement for one constant and one symbol is refuted in RCA₀.** -/
theorem eqtSent_not : Prv RCA (∼eqtSent) := dEqt.not.prv fun 𝔐 _ w => by
  obtain ⟨F, f, f0, fs⟩ := rec_ex (𝔐 := 𝔐) (R := fun _ x x' => x' = ff x x x) (by unfold ff; tdd) (P := Cf) (sig_cx sig_isF sig_all) (a := cc) (cf_iff.mpr (.inl rfl)) fun _ x h => ⟨_, cf_iff.mpr (.inr ⟨x, x, x, rfl, h, h, h⟩), rfl⟩
  have hf : Fn fun v : Fin 1 → 𝔐.N => f.val (v 0) := ⟨(IsFun.graph f (.var 1) (.var 0)).of_iff fun _ => eq_comm⟩
  have up : ∀ j i, i < j → f.val i < f.val j := by
    refine strong2 (by rdd [hf.app1]) fun j ih i l => ?_
    obtain ⟨m, rfl⟩ := (RCA0.zero_or_succ j).resolve_left fun h => RCA0.not_lt_zero i (h ▸ l)
    have s : f.val m < f.val (m + 1) := by rw [(fs m).2]; exact (lt_node _ _ _ _).1
    rcases ((RCA0.lt_succ_le _ _).mp l).lt_or_eq with l | rfl
    · exact (ih m (lt_succ_self m) i l).trans s
    · exact s
  obtain ⟨i, j, l, e⟩ := w F f fun n => (fs n).1
  exact (up _ _ l).ne e

/-! ### On ℕ -/

/-- The terms over c, g, h, k, f. -/
inductive KTm
  | c
  | g (x : KTm)
  | h (x y : KTm)
  | k (x y : KTm)
  | f (x y z : KTm)
namespace KTm
/-- **The embedding of terms**: s goes into a branch of t, or s and t have the same symbol and the branches are embedded place by place. -/
inductive Le : KTm → KTm → Prop
  | c : Le c c
  | g {x x'} : Le x x' → Le (g x) (g x')
  | h {x y x' y'} : Le x x' → Le y y' → Le (h x y) (h x' y')
  | k {x y x' y'} : Le x x' → Le y y' → Le (k x y) (k x' y')
  | f {x y z x' y' z'} : Le x x' → Le y y' → Le z z' → Le (f x y z) (f x' y' z')
  | g1 {s x} : Le s x → Le s (g x)
  | h1 {s x y} : Le s x → Le s (h x y)
  | h2 {s x y} : Le s y → Le s (h x y)
  | k1 {s x y} : Le s x → Le s (k x y)
  | k2 {s x y} : Le s y → Le s (k x y)
  | f1 {s x y z} : Le s x → Le s (f x y z)
  | f2 {s x y z} : Le s y → Le s (f x y z)
  | f3 {s x y z} : Le s z → Le s (f x y z)
/-- Neither g nor f occurs. -/
def Pure : KTm → Prop
  | c => True
  | g _ => False
  | h x y => Pure x ∧ Pure y
  | k x y => Pure x ∧ Pure y
  | f _ _ _ => False
/-- **The second place of each k contains neither g nor f.** -/
def Ok : KTm → Prop
  | c => True
  | g x => Ok x
  | h x y => Ok x ∧ Ok y
  | k x y => Ok x ∧ Pure y
  | f x y z => Ok x ∧ Ok y ∧ Ok z
theorem c_le (t : KTm) : Le c t := by induction t with
  | c => exact .c
  | g _ a => exact .g1 a
  | h _ _ a _ => exact .h1 a
  | k _ _ a _ => exact .k1 a
  | f _ _ _ a _ _ => exact .f1 a
/-- The code of a term. -/
def cod : KTm → standard.N
  | c => cc
  | g x => gg (cod x)
  | h x y => hh (cod x) (cod y)
  | k x y => kk (cod x) (cod y)
  | f x y z => ff (cod x) (cod y) (cod z)
theorem cod_c {t : KTm} (h : cod t = cc) : t = c := by
  cases t with
  | c => rfl
  | _ => exact absurd h (node_ne_atom _ _ _ _ _)
end KTm
open KTm
/-- **On ℕ the embedding of codes is the embedding of terms.** -/
theorem le_std {s t : KTm} : Emb (cod s) (cod t) ↔ Le s t := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := lab_ne (𝔐 := standard)
  have z {s : KTm} : Emb (cod s) (cc : standard.N) ↔ s = c := ⟨fun h => cod_c (emb_atom.mp h), fun h => by rw [h]; exact emb_atom.mpr rfl⟩
  have cc' : Emb (cc : standard.N) cc := emb_atom.mpr rfl
  constructor
  · intro H
    induction t generalizing s with
    | c => rw [z.mp H]; exact .c
    | g x a =>
      cases s with
      | c => exact c_le _
      | g x' => rcases emb_nn.mp H with (h | h | h) | ⟨-, -, -, h⟩; exacts [absurd h not_atom, absurd h not_atom, .g1 (a h), .g (a h)]
      | h x' y' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [absurd h not_atom, absurd h not_atom, .g1 (a (s := .h x' y') h), absurd e n3]
      | k x' y' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [absurd h not_atom, absurd h not_atom, .g1 (a (s := .k x' y') h), absurd e n5]
      | f x' y' z' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [absurd h not_atom, absurd h not_atom, .g1 (a (s := .f x' y' z') h), absurd e n6]
    | h x y a b =>
      cases s with
      | c => exact c_le _
      | g x' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.h1 (a (s := .g x') h), .h2 (b (s := .g x') h), absurd h not_atom, absurd e.symm n3]
      | h x' y' => rcases emb_nn.mp H with (h | h | h) | ⟨-, h, h', -⟩; exacts [.h1 (a (s := .h x' y') h), .h2 (b (s := .h x' y') h), absurd h not_atom, .h (a h) (b h')]
      | k x' y' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.h1 (a (s := .k x' y') h), .h2 (b (s := .k x' y') h), absurd h not_atom, absurd e.symm n1]
      | f x' y' z' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.h1 (a (s := .f x' y' z') h), .h2 (b (s := .f x' y' z') h), absurd h not_atom, absurd e.symm n2]
    | k x y a b =>
      cases s with
      | c => exact c_le _
      | g x' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.k1 (a (s := .g x') h), .k2 (b (s := .g x') h), absurd h not_atom, absurd e.symm n5]
      | h x' y' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.k1 (a (s := .h x' y') h), .k2 (b (s := .h x' y') h), absurd h not_atom, absurd e n1]
      | k x' y' => rcases emb_nn.mp H with (h | h | h) | ⟨-, h, h', -⟩; exacts [.k1 (a (s := .k x' y') h), .k2 (b (s := .k x' y') h), absurd h not_atom, .k (a h) (b h')]
      | f x' y' z' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.k1 (a (s := .f x' y' z') h), .k2 (b (s := .f x' y' z') h), absurd h not_atom, absurd e.symm n4]
    | f x y z a b d =>
      cases s with
      | c => exact c_le _
      | g x' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.f1 (a (s := .g x') h), .f2 (b (s := .g x') h), .f3 (d (s := .g x') h), absurd e.symm n6]
      | h x' y' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.f1 (a (s := .h x' y') h), .f2 (b (s := .h x' y') h), .f3 (d (s := .h x' y') h), absurd e n2]
      | k x' y' => rcases emb_nn.mp H with (h | h | h) | ⟨e, -⟩; exacts [.f1 (a (s := .k x' y') h), .f2 (b (s := .k x' y') h), .f3 (d (s := .k x' y') h), absurd e n4]
      | f x' y' z' => rcases emb_nn.mp H with (h | h | h) | ⟨-, h, h', h''⟩; exacts [.f1 (a (s := .f x' y' z') h), .f2 (b (s := .f x' y' z') h), .f3 (d (s := .f x' y' z') h), .f (a h) (b h') (d h'')]
  · intro H
    induction H with
    | c => exact cc'
    | g _ a => exact emb_nn.mpr (.inr ⟨rfl, cc', cc', a⟩)
    | h _ _ a b => exact emb_nn.mpr (.inr ⟨rfl, a, b, cc'⟩)
    | k _ _ a b => exact emb_nn.mpr (.inr ⟨rfl, a, b, cc'⟩)
    | f _ _ _ a b d => exact emb_nn.mpr (.inr ⟨rfl, a, b, d⟩)
    | g1 _ a => exact emb_in (.inr (.inr a))
    | h1 _ a => exact emb_in (.inl a)
    | h2 _ a => exact emb_in (.inr (.inl a))
    | k1 _ a => exact emb_in (.inl a)
    | k2 _ a => exact emb_in (.inr (.inl a))
    | f1 _ a => exact emb_in (.inl a)
    | f2 _ a => exact emb_in (.inr (.inl a))
    | f3 _ a => exact emb_in (.inr (.inr a))
theorem lab_std (t : standard.N) : Lab t ↔ ∃ s : KTm, Pure s ∧ cod s = t := by
  constructor
  · intro h
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases lab_iff.mp h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩
      · exact ⟨.c, trivial, rfl⟩
      · obtain ⟨s, p, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, q, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; exact ⟨.h s r, ⟨p, q⟩, rfl⟩
      · obtain ⟨s, p, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, q, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; exact ⟨.k s r, ⟨p, q⟩, rfl⟩
  · rintro ⟨s, p, rfl⟩
    induction s with
    | c => exact lab_cc
    | g _ _ => exact p.elim
    | h _ _ a b => exact lab_hh.mpr ⟨a p.1, b p.2⟩
    | k _ _ a b => exact lab_kk.mpr ⟨a p.1, b p.2⟩
    | f _ _ _ _ _ _ => exact p.elim
theorem nt_cod_std (t : standard.N) : Nt t ↔ ∃ s : KTm, Ok s ∧ cod s = t := by
  constructor
  · intro h
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases nt_iff.mp h with rfl | ⟨x, y, rfl, a, b⟩ | ⟨x, y, rfl, a, b⟩ | ⟨x, y, z, rfl, a, b, d⟩ | ⟨x, rfl, a⟩
      · exact ⟨.c, trivial, rfl⟩
      · obtain ⟨s, p, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, q, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; exact ⟨.h s r, ⟨p, q⟩, rfl⟩
      · obtain ⟨s, p, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, q, rfl⟩ := (lab_std y).mp b; exact ⟨.k s r, ⟨p, q⟩, rfl⟩
      · obtain ⟨s, p, rfl⟩ := ih x (lt_node _ _ _ _).1 a; obtain ⟨r, q, rfl⟩ := ih y (lt_node _ _ _ _).2.1 b; obtain ⟨w, o, rfl⟩ := ih z (lt_node _ _ _ _).2.2 d; exact ⟨.f s r w, ⟨p, q, o⟩, rfl⟩
      · obtain ⟨s, p, rfl⟩ := ih x (lt_node _ _ _ _).2.2 a; exact ⟨.g s, p, rfl⟩
  · rintro ⟨s, p, rfl⟩
    induction s with
    | c => exact nt_cc
    | g _ a => exact nt_gg.mpr (a p)
    | h _ _ a b => exact nt_hh.mpr ⟨a p.1, b p.2⟩
    | k x y a _ => exact nt_kk.mpr ⟨a p.1, (lab_std _).mpr ⟨y, p.2, rfl⟩⟩
    | f _ _ _ a b d => exact nt_ff.mpr ⟨a p.1, b p.2.1, d p.2.2⟩
/-- **What `ntSent` says in ℕ**: each sequence of terms in which the second place of k contains neither g nor f has a good pair. -/
theorem nt_std : Tru standard ntSent ↔ ∀ s : ℕ → KTm, (∀ n, Ok (s n)) → ∃ i j, i < j ∧ Le (s i) (s j) := by
  rw [tru_ntSent]
  constructor
  · intro w s o
    have g : IsFun (𝔐 := standard) (relSet fun (n : ℕ) y => y = cod (s n)) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have v (n : ℕ) : g.val n = cod (s n) := g.val_eq.mpr (mem_relSet.mpr rfl)
    obtain ⟨i, j, l, e⟩ := w _ g fun n => by rw [v]; exact (nt_cod_std _).mpr ⟨_, o n, rfl⟩
    rw [v, v] at e
    exact ⟨i, j, l, le_std.mp e⟩
  · intro w G g d
    choose s o e using fun n => (nt_cod_std _).mp (d n)
    obtain ⟨i, j, l, k⟩ := w s o
    exact ⟨i, j, l, by rw [← e i, ← e j]; exact le_std.mpr k⟩
/-- `fuSent`, `ntSent`, `foSent`, `cfSent` are true in ℕ. -/
theorem ntSent_nat : Tru standard fuSent ∧ Tru standard ntSent ∧ Tru standard foSent ∧ Tru standard cfSent := by
  have w : GoodPairs {t : standard.N | Fu t} Emb := good_sub kt_nat fun _ => fu_tr
  exact ⟨(tru_fuSent _).mpr w, (tru_ntSent _).mpr (good_sub w fun _ => nt_fu), (tru_foSent _).mpr (good_sub w fun _ h => nt_fu (fo_nt h)), (tru_cfSent _).mpr (good_sub w fun _ h => nt_fu (fo_nt (cf_fo h)))⟩

end
end LogicUnity.CrossRepo.WeakBase.Uni
