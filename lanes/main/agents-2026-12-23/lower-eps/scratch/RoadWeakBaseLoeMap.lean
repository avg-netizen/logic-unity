import LogicUnity.CrossRepo.RoadWeakBaseUrdCode
import LogicUnity.CrossRepo.RoadWeakBaseSocSrc

/-!
# WEAK BASE: the notations below ε₀ go into the canonical codes, in every model of RCA₀

`NF x`: x is a Cantor normal form, `om e n r` = ω^e·(n+1) + r with normal exponents, nested to any depth of the model; `nLt a b` is their order. Nonstandard notations are included.
* `eps_lin`: the notations with their order are a linear order of the model, and both are sets of the model.
* The map: `epsE a` = ⟨0; seed, seed; C·ω^a⟩, a sum with one term. `cE_eps`: the comparator on these expressions is the comparison of the notations. `epsS a` is the source, `epsT a` its tape.
* `leg_eps`, `sLt_eps`: a legal source for each notation, with the order kept in both directions. `cod_eps`, `cLt_eps`: the same for canonical codes. `fn_epsS`, `fn_epsT`: both are functions of the model.
* **`eps_nd_src`**, **`eps_nd_cod`**: if no sequence of legal sources (of canonical codes) descends, then no sequence of notations below ε₀ descends.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐] {a b : 𝔐.N}
open RCA0

set_option autoImplicit false

/-- The order of the notations below ε₀. -/
def nLt (a b : 𝔐.N) : Prop := cN a b = .lt
theorem sig_nLt : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => nLt (v 0) (v 1) := ofn_cN.sig .lt
/-- The notations are a set of the model. -/
theorem nf_mem : {x : 𝔐.N | NF x} ∈ 𝔐.sets := set0 sig_nf
theorem less_nLt : Less (relSet fun a b : 𝔐.N => nLt a b) a b ↔ nLt a b := mem_relSet
/-- **The notations below ε₀ with their order are a linear order of the model.** -/
theorem eps_lin : Lin {x : 𝔐.N | NF x} (relSet fun a b : 𝔐.N => nLt a b) where
  dom := nf_mem
  graph := relSet_mem sig_nLt
  irr x h k := @lt_irrefl (NT 𝔐) _ ⟨x, h⟩ (less_nLt.mp k)
  tr x y z h k l p q := less_nLt.mpr (@lt_trans (NT 𝔐) _ ⟨x, h⟩ ⟨y, k⟩ ⟨z, l⟩ (less_nLt.mp p) (less_nLt.mp q))
  tot x y h k := (@lt_trichotomy (NT 𝔐) _ ⟨x, h⟩ ⟨y, k⟩).imp (fun p => less_nLt.mpr p) (Or.imp (fun p => congrArg Subtype.val p) fun p => less_nLt.mpr p)

/-! ### The map -/

/-- The expression ⟨0; seed, seed; C·ω^a⟩. -/
def epsE (a : 𝔐.N) : 𝔐.N := mv 0 0 0 (tm (0 + 1) a 0)
/-- **The comparator on these expressions is the comparison of the notations**, for all numbers a and b. -/
theorem cE_eps (a b : 𝔐.N) : cE (epsE a) (epsE b) = cN a b := by
  have s : cE (0 : 𝔐.N) 0 = .eq := by rw [cE_def]; simp [SE]
  have c : cC (0 : 𝔐.N) 0 = .eq := by rw [cC_def]; simp [SC]
  have t : cC (tm (0 + 1) a 0) (tm (0 + 1) b 0) = cN a b := by
    rw [cC_def]; simp only [SC, ST, tm_ne, if_false, op_tm, succ_ne_zero, ato_tm, pd_succ, s, sel_eq, xp_tm, tl_tm, c]
    cases cN a b <;> rfl
  rw [cE_def]; simp only [epsE, SE, mv_ne, if_false, hd_mv, lt_irrefl, t1_mv, t2_mv, t3_mv, s, sel_eq, t]
theorem hp_eps (h : NF a) : HP 0 (epsE a) := hp_mv.mpr ⟨le_rfl, hp_seed _, hp_seed _, hs_tm.mpr ⟨succ_ne_zero _, by rw [pd_succ]; exact hp_seed _, hs_nil _⟩, go_one h⟩

/-- **The source of a notation.** -/
noncomputable def epsS (a : 𝔐.N) : 𝔐.N := rea 0 (epsE a)
theorem fn_epsS : Fn fun v : Fin 1 → 𝔐.N => epsS (v 0) := by unfold epsS epsE; simp only [tm]; rdd [fn_rea.app2]
/-- It is legal. -/
theorem leg_eps (h : NF a) : Leg (epsS a) := (Urd.leg_rea_real _ _).1 (hp_eps h)
/-- Its value is ⟨0; seed, seed; C·ω^a⟩. -/
theorem cp_eps (h : NF a) : cp 0 (epsS a) = epsE a := rea_eq (hp_eps h)
/-- **The map keeps the order, in both directions.** -/
theorem sLt_eps (h : NF a) (k : NF b) : sLt (epsS a) (epsS b) ↔ nLt a b := by rw [sLt, cp_eps h, cp_eps k, cE_eps, nLt]

/-- **The canonical code of a notation.** -/
noncomputable def epsT (a : 𝔐.N) : 𝔐.N := prt (epsS a)
theorem fn_epsT : Fn fun v : Fin 1 → 𝔐.N => epsT (v 0) := by unfold epsT; rdd [fn_prt.app1, fn_epsS.app1]
theorem cod_eps (h : NF a) : Cod (epsT a) := Urd.cod_print (leg_eps h)
theorem cLt_eps (h : NF a) (k : NF b) : cLt (epsT a) (epsT b) ↔ nLt a b := (Urd.cLt_print (leg_eps h) (leg_eps k)).trans (sLt_eps h k)

end LogicUnity.CrossRepo.WeakBase

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{0}} [RCA0 𝔐]

/-! ### Descending sequences -/

/-- **If no sequence of legal sources descends, then no sequence of notations below ε₀ descends**, in every model of RCA₀. -/
theorem eps_nd_src (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Leg (f.val n)) ∧ ∀ n, sLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n) := fun ⟨_, f, l, d⟩ => by
  obtain ⟨G, g, e⟩ := Uni.comp_fun f fn_epsS
  exact w ⟨G, g, fun n => by rw [e]; exact leg_eps (l n), fun n => by rw [e, e]; exact (sLt_eps (l _) (l _)).mpr (d n)⟩
/-- **If no sequence of canonical codes descends, then no sequence of notations below ε₀ descends**, in every model of RCA₀. -/
theorem eps_nd_cod (w : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Cod (f.val n)) ∧ ∀ n, cLt (f.val (n + 1)) (f.val n)) :
    ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, NF (f.val n)) ∧ ∀ n, nLt (f.val (n + 1)) (f.val n) := fun ⟨_, f, l, d⟩ => by
  obtain ⟨G, g, e⟩ := Uni.comp_fun f fn_epsT
  exact w ⟨G, g, fun n => by rw [e]; exact cod_eps (l n), fun n => by rw [e, e]; exact (cLt_eps (l _) (l _)).mpr (d n)⟩

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.eps_nd_cod
