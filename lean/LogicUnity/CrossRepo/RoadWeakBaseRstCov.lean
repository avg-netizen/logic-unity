import LogicUnity.CrossRepo.RoadWeakBaseFinLin

/-!
# WEAK BASE: covering of tapes and the finite form of the chain, in every model of RCA₀ (section 10 of the paper proof)

`Cov U V` (`RoadWeakBaseTapLegal`): the parser is defined at U and at V, and the tree of src U embeds into the tree of src V. `cLt`: the order of the codes on a tape.

* **`cov_good`**: KT(Σ) ⇒ in each sequence of the model with values in the recognized tapes some earlier tape is covered by a later one. Nothing about the order is used, and no L2.
* The finite form: for ONE sequence of the model and ONE pair i < j; if a tree of U_i embeds into the tree of U_j, then U_{n+1} ≺ U_n fails for some n with i ≤ n < j. No KT(Σ), and nothing is assumed about the numbers U_n.
  **`break_src`**: the trees of the sources src U, as in the paper proof; `break_cov`: the same for covering; both use (8), through `cLt_iff`. `break_can`: the trees of can(src U); without (8).
* `no_descent_of_cov`: the chain as the paper proof writes it, over covering and L2. The statement is that of `no_descent_codes`, whose proof is shorter.
* `cod_prt`: print(p) is a canonical code IF the parser is defined at it and returns a source with the value of p. That print(p) is a canonical code for every legal p of every model is proved later: `cod_print` in `RoadWeakBaseUrdCode`.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false

/-! ### Covering -/

/-- The recognized tapes: the parser is defined. -/
def Rcg (U : 𝔐.N) : Prop := prs U ≠ 0
theorem sig_rcg : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Rcg (v 0) := by unfold Rcg; simp only [ne_eq]; rdd [fn_prs.app1]
theorem rcg_mem : {U : 𝔐.N | Rcg U} ∈ 𝔐.sets := set0 sig_rcg
theorem rcg_of_cod {U : 𝔐.N} (h : Cod U) : Rcg U := h.1

/-- A function of the model as a set of the model. -/
theorem fn_set {g : 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 1 → 𝔐.N => g (v 0)) : ∃ H : Set 𝔐.N, ∃ h : IsFun H, ∀ x, h.val x = g x := by
  have h : IsFun (relSet fun x y : 𝔐.N => y = g x) := ⟨relSet_mem (by rdd [hg.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  exact ⟨_, h, fun x => mem_relSet (R := fun x y => y = g x).mp (h.pair_val x)⟩

/-- **KT(Σ) ⇒ each sequence of recognized tapes has i < j such that the tape i is covered by the tape j**, in every model of RCA₀. -/
theorem cov_good (w : KT 𝔐 sig4 sig4) : GoodPairs {U : 𝔐.N | Rcg U} Cov := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun U => sh (srcT U)) (by rdd [fn_sh.app1, fn_srcT.app1])
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {U : 𝔐.N | Rcg U}) (fun U _ => by rw [v]; exact sh_tr _) F f dom
  exact ⟨i, j, l, dom i, dom j, by rwa [v, v] at e⟩

/-! ### The finite form -/

/-- One sequence, one pair: a relation that excludes V ≺ U for the pair U, V stops the descent between its places. -/
theorem break_of {cov : 𝔐.N → 𝔐.N → Prop} (clash : ∀ U V, cov U V → ¬ cLt V U) {F : Set 𝔐.N} (f : IsFun F) {i j : 𝔐.N} (l : i < j) (g : cov (f.val i) (f.val j)) :
    ∃ n, i ≤ n ∧ n < j ∧ ¬ cLt (f.val (n + 1)) (f.val n) := by
  obtain ⟨n, a, b, c⟩ := break_of_good (D := Set.univ) (relSet_mem sig_clt) (fun _ _ _ _ _ _ h k => less_cod.mpr (cLt_trans (less_cod.mp h) (less_cod.mp k)))
    (cov := cov) (fun U V _ _ h k => clash U V h (less_cod.mp k)) f (fun _ => Set.mem_univ _) l g
  exact ⟨n, a, b, fun h => c (less_cod.mpr h)⟩

/-- **The finite form, with the trees of the sources** (`break_of_tree_pair` on ℕ). -/
theorem break_src {F : Set 𝔐.N} (f : IsFun F) {i j : 𝔐.N} (l : i < j) (g : Emb (sh (srcT (f.val i))) (sh (srcT (f.val j)))) :
    ∃ n, i ≤ n ∧ n < j ∧ ¬ cLt (f.val (n + 1)) (f.val n) :=
  break_of (cov := fun U V => Emb (sh (srcT U)) (sh (srcT V))) (fun _ _ h k => cover_clash h (cLt_iff.mp k)) f l g
/-- The finite form for covering. -/
theorem break_cov {F : Set 𝔐.N} (f : IsFun F) {i j : 𝔐.N} (l : i < j) (g : Cov (f.val i) (f.val j)) :
    ∃ n, i ≤ n ∧ n < j ∧ ¬ cLt (f.val (n + 1)) (f.val n) := break_of (fun _ _ => cov_clash) f l g
/-- The finite form with the trees of the canonical sources. The proof does not use (8). -/
theorem break_can {F : Set 𝔐.N} (f : IsFun F) {i j : 𝔐.N} (l : i < j) (g : Emb (sh (can (srcT (f.val i)))) (sh (can (srcT (f.val j))))) :
    ∃ n, i ≤ n ∧ n < j ∧ ¬ cLt (f.val (n + 1)) (f.val n) :=
  break_of (cov := fun U V => Emb (sh (can (srcT U))) (sh (can (srcT V)))) (fun _ _ h => cover_clash h) f l g

/-- The chain over covering, as in section 10 of the paper proof. -/
theorem no_descent_of_cov (w : KT 𝔐 sig4 sig4) : NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := by
  rintro ⟨F, f, dom, d⟩
  obtain ⟨i, j, l, g⟩ := cov_good w F f fun n => rcg_of_cod (dom n)
  obtain ⟨n, -, -, c⟩ := break_cov f l g
  exact c (less_cod.mp (d n))

/-! ### Printed tapes: a reduction only -/

/-- **print(p) is a canonical code if the parser reads it as a source ≡ p.** The two hypotheses: print(p) is recognized, and tapes with the same rows have sources with the same value. Without them: `cod_print` in `RoadWeakBaseUrdCode`. -/
theorem cod_prt {p : 𝔐.N} (h : Leg p) (a : Rcg (prt p)) (e : cE (cp 0 (srcT (prt p))) (cp 0 p) = .eq) : Cod (prt p) :=
  ⟨a, prt_congr (can_unique (srcT_leg _) h e)⟩

end LogicUnity.CrossRepo.WeakBase
