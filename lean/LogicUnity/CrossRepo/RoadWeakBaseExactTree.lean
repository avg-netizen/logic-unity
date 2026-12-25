import LogicUnity.CrossRepo.RoadWeakBaseExactDec

/-!
# WEAK BASE, the exact strength, part 2: the tree of the finite descents

* `Nd c`: no sequence of canonical codes below c descends. `Ub k c`: c is a canonical code, and no canonical code with at most k rows is above it. `Dk k n`: no n canonical codes, the number i with at most k + i rows, descend; with a bounded quantifier for the sequence.
* `dk_iff`: `Dk` says what `fndSent` says for k and n. **`ub_ex`**: RCA₀ gives such a c for each k.
* **`tree`**: with arithmetical comprehension, `Ub k c` and `Nd c` give an n with `Dk k n`: the tree of the finite descents is finitely branching, since the codes with at most N rows are bounded.
* `dNdc`, `dkSg`, `ubSg`: the formulas. `Ub k c` and ∃n `Dk k n` are ∃x θ with θ bounded.
-/

namespace LogicUnity.CrossRepo.WeakBase.Exact
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit RCA0
open LogicUnity.CrossRepo.WeakBase.Feq (Fnd)

set_option autoImplicit false
set_option linter.unusedVariables false

universe u
section
variable {𝔐 : Model.{u}} [RCA0 𝔐] {k n c U V : 𝔐.N}

/-- **No sequence of canonical codes below c descends.** -/
def Nd (c : 𝔐.N) : Prop := ∀ F : Set 𝔐.N, ∀ f : IsFun F, (∀ i, Cod (f.val i) ∧ cLt (f.val i) c) → ∃ i, ¬ cLt (f.val (i + 1)) (f.val i)
/-- c is a canonical code, and no canonical code with at most k rows is above c. -/
def Ub (k c : 𝔐.N) : Prop := Cod c ∧ ∀ U, U < cap k + 1 → (Cod U ∧ leng U ≤ k) → ¬ cLt c U
/-- No n canonical codes, the number i with at most k + i rows, descend. -/
def Dk (k n : 𝔐.N) : Prop := ∀ L, L < Rp (cap (k + n)) n + 1 → (∀ i, i < n → Cod (nth L i) ∧ leng (nth L i) ≤ k + i) → ∃ i, i < n ∧ (i + 1 < n ∧ ¬ cLt (nth L (i + 1)) (nth L i))

theorem cod_cap {N : 𝔐.N} (h : Cod U) (l : leng U ≤ N) : U ≤ cap N := le_cap (by rw [← h.2]; unfold prt; exact Urd.ls_app Urd.ls_stm.1 (Urd.fr_RR _ (Urd.leg_can (srcT_leg U)) 0).1.1) h.1 l
theorem Ub.le (h : Ub k c) (a : Cod U) (l : leng U ≤ k) : cLt U c ∨ U = c :=
  (cod_total a h.1).elim .inl fun e => .inr (e.resolve_right (h.2 U ((lt_succ_le _ _).mpr (cod_cap a l)) ⟨a, l⟩))

/-- **For each k there is a code such that no code with at most k rows is above it.** -/
theorem ub_ex (k : 𝔐.N) : ∃ c, Ub k c := by
  have s0 : Cod (prt (0 : 𝔐.N)) := cod_seed
  have key : ∀ m : 𝔐.N, ∃ c, c < cap k + prt 0 + 1 ∧ (Cod c ∧ ∀ U, U < m → (Cod U ∧ leng U ≤ k) → ¬ cLt c U) := by
    refine strong1 (R := fun m => ∃ c, c < cap k + prt 0 + 1 ∧ (Cod c ∧ ∀ U, U < m → (Cod U ∧ leng U ≤ k) → ¬ cLt c U)) (by rdd [sig_cod.ap1, sig_clt.ap2, fn_leng.app1]) fun m ih => ?_
    rcases zero_or_succ m with rfl | ⟨m, rfl⟩
    · exact ⟨prt 0, (lt_succ_le _ _).mpr le_add_self, s0, fun U h => absurd h (not_lt_zero _)⟩
    obtain ⟨c, l, hc, h⟩ := ih m (lt_succ_self m)
    by_cases q : (Cod m ∧ leng m ≤ k) ∧ cLt c m
    · refine ⟨m, (lt_succ_le _ _).mpr ((cod_cap q.1.1 q.1.2).trans le_self_add), q.1.1, fun U hU a b => ?_⟩
      rcases ((lt_succ_le _ _).mp hU).lt_or_eq with x | rfl
      · exact h U x a (cLt_trans q.2 b)
      · exact cLt_irrefl _ b
    · refine ⟨c, l, hc, fun U hU a b => ?_⟩
      rcases ((lt_succ_le _ _).mp hU).lt_or_eq with x | rfl
      · exact h U x a b
      · exact q ⟨a, b⟩
  obtain ⟨c, -, hc, h⟩ := key (cap k + 1)
  exact ⟨c, hc, h⟩

/-- **The bounded form.** -/
theorem dk_iff : (∀ s : 𝔐.N, (∀ i, i < n → Cod (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i, i + 1 < n ∧ ¬ cLt (ent s (i + 1)) (ent s i)) ↔ Dk k n := by
  constructor
  · intro H L _ h
    have sp := mkS_spec (𝔐 := 𝔐) (g := fun i => nth L i) (by rdd [fn_nth.app2]) n
    obtain ⟨i, l, c⟩ := H (mkS n fun i => nth L i) fun i hi => by rw [sp.2.2 i hi]; exact h i hi
    have l' := (lt_succ_self i).trans l
    rw [sp.2.2 i l', sp.2.2 _ l] at c
    exact ⟨i, l', l, c⟩
  · intro H s h
    obtain ⟨L, l, e⟩ := list_of s (cap (k + n)) n fun i hi => cod_cap (h i hi).1 ((h i hi).2.trans (lin_top k n i hi))
    obtain ⟨i, hi, l', c⟩ := H L ((lt_succ_le _ _).mpr l) fun i hi => by rw [e i hi]; exact h i hi
    rw [e i hi, e _ l'] at c
    exact ⟨i, l', c⟩
theorem fnd_iff : Fnd 𝔐 ↔ ∀ k : 𝔐.N, ∃ n, Dk k n := forall_congr' fun k => exists_congr fun n => dk_iff

/-- **The finite descents from below c are bounded in length**, with arithmetical comprehension. -/
theorem tree (A : SigmaCA 𝔐) (h : Ub k c) (w : Nd c) : ∃ n, Dk k n := by
  by_contra bad
  obtain ⟨F, f, h1, h2⟩ := Kpi.konig A (P := fun i U => Cod U ∧ leng U ≤ k + i) (C := fun U V => ¬ cLt V U) (by rdd [sig_cod.ap1, fn_leng.app1]) (by rdd [sig_clt.ap2])
    (fun i => ⟨cap (k + i), fun U a => cod_cap a.1 a.2⟩) fun n => by
      have := mt dk_iff.mp fun q => bad ⟨n, q⟩
      push Not at this
      obtain ⟨s, hs, d⟩ := this
      refine ⟨s, hs, fun i j l l' => not_not.mpr ?_⟩
      revert l l'
      refine strong1 (R := fun j => i < j → j < n → cLt (ent s j) (ent s i)) (by rdd [sig_clt.ap2]) (fun j ih l l' => ?_) j
      obtain ⟨r, rfl⟩ := (zero_or_succ j).resolve_left (_root_.zero_le.trans_lt l).ne'
      rcases ((lt_succ_le _ _).mp l).lt_or_eq with q | rfl
      · exact cLt_trans (d r l') (ih r (lt_succ_self r) q ((lt_succ_self r).trans l'))
      · exact d _ l'
  have h2 := fun i j l => not_not.mp (h2 i j l)
  obtain ⟨G, g, e⟩ := Kpi.fn_fun (g := fun i => f.val (i + 1)) (by rdd [(Kpi.fun_fn f).app1])
  obtain ⟨i, a⟩ := w G g fun i => by
    rw [e]
    have l := h2 0 (i + 1) (_root_.zero_le.trans_lt (lt_succ_self i))
    refine ⟨(h1 _).1, ?_⟩
    rcases h.le (h1 0).1 (by simpa using (h1 0).2) with q | q
    · exact cLt_trans l q
    · rwa [q] at l
  rw [e, e] at a
  exact a (h2 _ _ (lt_succ_self _))
end

noncomputable section
def dNdc : Uni.Df (n := 1) (k := 0) fun 𝔐 _ v _ => Nd (v 0) :=
  (Uni.Df.allS (n := 1) (k := 0) (R := fun 𝔐 _ v G _ => IsFun G.1 → (∀ i, Cod (Uni.vl G.1 i) ∧ cLt (Uni.vl G.1 i) (v 0)) → ∃ i, ¬ cLt (Uni.vl G.1 (i + 1)) (Uni.vl G.1 i))
    (.imp (.isFun 0) (.imp (.all (R := fun 𝔐 _ v i V => Cod (Uni.vl (V 0).1 i) ∧ cLt (Uni.vl (V 0).1 i) (v 0)) (.and (.ap1 (P := fun _ _ U => Cod U) Uni.dCod (.vl (.var 0) 0)) (.ap2 (P := fun _ _ U V => cLt U V) Uni.dcLt (.vl (.var 0) 0) (.var 1))))
      (.ex (R := fun 𝔐 _ v i V => ¬ cLt (Uni.vl (V 0).1 (i + 1)) (Uni.vl (V 0).1 i)) (.not (.ap2 (P := fun _ _ U V => cLt U V) Uni.dcLt (.vl (.add (.var 0) .one) 0) (.vl (.var 0) 0))))))).cast fun 𝔐 _ v _ =>
    ⟨fun h G g k => by have := h ⟨G, g.mem⟩ g; simp only [Uni.vl_val g] at this; exact this k, fun h G g k => by simp only [Uni.vl_val g] at k ⊢; exact h G.1 g k⟩
/-- The variable number 0 is n, number 1 is k. -/
def pDk : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Dk (v 1) (v 0) :=
  .ball (B := fun 𝔐 _ v _ => Rp (cap (v 1 + v 0)) (v 0) + 1) (R := fun 𝔐 _ v L _ => (∀ i, i < v 0 → Cod (nth L i) ∧ leng (nth L i) ≤ v 1 + i) → ∃ i, i < v 0 ∧ (i + 1 < v 0 ∧ ¬ cLt (nth L (i + 1)) (nth L i)))
    (.add (.app2 (F := fun _ _ c m => Rp c m) dRp (.app1 (F := fun _ _ N => cap N) dcap (.add (.var 1) (.var 0))) (.var 0)) .one)
    (.imp (.ball (B := fun 𝔐 _ w _ => w 1) (R := fun 𝔐 _ w i _ => Cod (nth (w 0) i) ∧ leng (nth (w 0) i) ≤ w 2 + i) (.var 1)
        (.and (.ap1 (P := fun _ _ U => Cod U) Feq.Dec.pCod (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.var 0)))
          (.leF (.app1 (F := fun _ _ U => leng U) dleng (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.var 0))) (.add (.var 3) (.var 0)))))
      (.bex (B := fun 𝔐 _ w _ => w 1) (R := fun 𝔐 _ w i _ => i + 1 < w 1 ∧ ¬ cLt (nth (w 0) (i + 1)) (nth (w 0) i)) (.var 1)
        (.and (.ltF (.add (.var 0) .one) (.var 2)) (.not (.ap2 (P := fun _ _ U V => cLt U V) Feq.Dec.pcLt (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.add (.var 0) .one)) (.app2 (F := fun _ _ l i => nth l i) dnth (.var 1) (.var 0)))))))
/-- **∃n `Dk k n`**, k the variable number 0. -/
def dkSg : Sg (n := 1) (k := 0) fun 𝔐 _ v _ => ∃ n : 𝔐.N, Dk (v 0) n := .ex (R := fun 𝔐 _ v n _ => Dk (v 0) n) pDk.pos
/-- `Ub k c`: c is the variable number 0, k number 1. -/
def pUb : Pf (n := 2) (k := 0) fun 𝔐 _ v _ => Ub (v 1) (v 0) :=
  .and (.ap1 (P := fun _ _ U => Cod U) Feq.Dec.pCod (.var 0)) (.ball (B := fun 𝔐 _ v _ => cap (v 1) + 1) (R := fun 𝔐 _ v U _ => (Cod U ∧ leng U ≤ v 1) → ¬ cLt (v 0) U)
    (.add (.app1 (F := fun _ _ N => cap N) dcap (.var 1)) .one)
    (.imp (.and (.ap1 (P := fun _ _ U => Cod U) Feq.Dec.pCod (.var 0)) (.leF (.app1 (F := fun _ _ U => leng U) dleng (.var 0)) (.var 2))) (.not (.ap2 (P := fun _ _ U V => cLt U V) Feq.Dec.pcLt (.var 1) (.var 0)))))
end
end LogicUnity.CrossRepo.WeakBase.Exact
