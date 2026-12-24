import RoadWeakBaseBatBnd
import LogicUnity.CrossRepo.RoadWeakBaseSocSrc
import LogicUnity.CrossRepo.RoadWeakBaseLinCod

/-!
# WEAK BASE, tapes over any base step, part 5: one sentence for every base step

A base step is a set X of the model: a function j ↦ X(j) with the conditions `IsStp`. `st X` is the step of `RoadWeakBaseBasRow` with these rows (the step ε if X is no step); each step of the model is one of them (`st_onto`).

* `dPrtX`, `dTpX`, `dtLtX`: one formula each, with X as a free set variable, for "the tape of p over X", "U is a canonical tape over X", "U is before V".
* **`stpLinSent`**: for every step X the canonical tapes over X are a linear order. **`stpWOSent`**: for every step X they are a well-order. **`stpUniSent`**: for every step X two legal sources have the same tape over X iff their values are equivalent. **`stpChgSent`**: for all steps X, Y the tapes of p, q are equal, or in order, over X iff they are over Y. For each a theorem `tru_…`: what the sentence says in a model of RCA₀.
* **`stpLin_prv`, `stpUni_prv`, `stpChg_prv`**: derivable in RCA₀. **`kt_stpWO_prv : Prv RCA (ktSent ⟹ stpWOSent)`**.
* `stpWOSent_nat`: `stpWOSent` is true in ℕ. `isStp_eps`: ε is a step, so the sentences are not empty.

The derivations exist by the completeness theorem; they are not written down.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Bas LogicUnity.CrossRepo.WeakBase.Urd

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### Formulas with a set parameter -/

section
variable {n k : ℕ} {a b : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def Df.apS1 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → Prop} (h : Df (n := 1) (k := 1) fun 𝔐 _ v V => P 𝔐 (V 0) (v 0)) (i : Fin k) (ha : DfF a) : Df fun 𝔐 _ v V => P 𝔐 (V i) (a 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ _ x V => P 𝔐 (V i) x) (h.ren (m := n+1) (l := k) (fun _ => 0) fun _ => i)
def Df.apS2 {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → 𝔐.N → Prop} (h : Df (n := 2) (k := 1) fun 𝔐 _ v V => P 𝔐 (V 0) (v 0) (v 1)) (i : Fin k) (ha : DfF a) (hb : DfF b) :
    Df fun 𝔐 _ v V => P 𝔐 (V i) (a 𝔐 v V) (b 𝔐 v V) :=
  ha.elim (R := fun 𝔐 _ v x V => P 𝔐 (V i) x (b 𝔐 v V)) (hb.up.elim (R := fun 𝔐 _ w y V => P 𝔐 (V i) (w 0) y) (h.ren (m := n+2) (l := k) ![1, 0] fun _ => i))
def DfF.appS1 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → 𝔐.N} (h : DfF (n := 1) (k := 1) fun 𝔐 _ v V => F 𝔐 (V 0) (v 0)) (i : Fin k) (ha : DfF a) : DfF fun 𝔐 _ v V => F 𝔐 (V i) (a 𝔐 v V) :=
  ⟨Df.apS2 (P := fun 𝔐 _ X y x => y = F 𝔐 X x) h.d i (.var 0) ha.up⟩
def DfF.appS2 {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → 𝔐.N → 𝔐.N} (h : DfF (n := 2) (k := 1) fun 𝔐 _ v V => F 𝔐 (V 0) (v 0) (v 1)) (i : Fin k) (ha : DfF a) (hb : DfF b) :
    DfF fun 𝔐 _ v V => F 𝔐 (V i) (a 𝔐 v V) (b 𝔐 v V) :=
  ⟨ha.up.elim (R := fun 𝔐 _ w x V => w 0 = F 𝔐 (V i) x (b 𝔐 (fun j => w j.succ) V)) (hb.up.up.elim (R := fun 𝔐 _ w y V => w 1 = F 𝔐 (V i) (w 0) y) (h.d.ren (m := n+3) (l := k) ![2, 1, 0] fun _ => i))⟩
end

/-- X as a function is a function of the model. -/
theorem fn_vl {𝔐 : Model.{0}} [RCA0 𝔐] {X : Set 𝔐.N} (f : IsFun X) : Fn fun v : Fin 1 → 𝔐.N => vl X (v 0) := ⟨(IsFun.graph f (.var 1) (.var 0)).of_iff fun _ => by rw [vl_val f]; exact eq_comm⟩
/-- **A function of two numbers and a set, given by its clauses.** T uses the function only at arguments of smaller size μ, and the same set. -/
def DfF.recX {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → 𝔐.N → 𝔐.N} (T : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → (𝔐.N → 𝔐.N → 𝔐.N) → 𝔐.N → 𝔐.N → 𝔐.N)
    (h : DfF (n := 2) (k := 2) fun 𝔐 _ v V => T 𝔐 (V 1) (Uni.vl2 (V 0).1) (v 0) (v 1))
    (μ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → 𝔐.N → 𝔐.N) (hμ : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Fn fun v : Fin 2 → 𝔐.N => μ 𝔐 (v 0) (v 1))
    (fn : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] X, Fn fun v : Fin 2 → 𝔐.N => F 𝔐 X (v 0) (v 1)) (cl : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] X p x, F 𝔐 X p x = T 𝔐 X (F 𝔐 X) p x)
    (loc : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] X G G' p x, (∀ q y, μ 𝔐 q y < μ 𝔐 p x → G q y = G' q y) → T 𝔐 X G p x = T 𝔐 X G' p x) :
    DfF (n := 2) (k := 1) fun 𝔐 _ v V => F 𝔐 (V 0) (v 0) (v 1) :=
  ⟨(Df.exS (n := 3) (k := 1) (R := fun 𝔐 _ v G V => IsFun G.1 ∧ (∀ p x, Uni.vl2 G.1 p x = T 𝔐 (V 0) (Uni.vl2 G.1) p x) ∧ v 0 = Uni.vl2 G.1 (v 1) (v 2))
    (.and (.isFun 0) (.and (.all (R := fun 𝔐 _ _ p V => ∀ x, Uni.vl2 (V 0).1 p x = T 𝔐 (V 1) (Uni.vl2 (V 0).1) p x)
      (.all (R := fun 𝔐 _ w x V => Uni.vl2 (V 0).1 (w 0) x = T 𝔐 (V 1) (Uni.vl2 (V 0).1) (w 0) x) (.eqF (.vl2 (.var 1) (.var 0) 0) ⟨h.d.ren (m := 6) (l := 2) ![0, 2, 1] id⟩)))
      (.eqF (.var 0) (.vl2 (.var 1) (.var 2) 0))))).cast fun 𝔐 _ v V => by
    have s := fn 𝔐 (V 0)
    have m := hμ 𝔐
    constructor
    · rintro ⟨G, f, hX, hv⟩
      have s' : Fn fun v : Fin 2 → 𝔐.N => Uni.vl2 G.1 (v 0) (v 1) := by
        have g := fn_vl f
        simp only [Uni.vl2]; rdd [g.app1]
      have key : ∀ k p x, μ 𝔐 p x = k → Uni.vl2 G.1 p x = F 𝔐 (V 0) p x := by
        refine strong3 (R := fun k p x => μ 𝔐 p x = k → Uni.vl2 G.1 p x = F 𝔐 (V 0) p x) (by rdd [m.app2, s.app2, s'.app2]) ?_
        rintro k ih p x rfl
        rw [hX, cl]; exact loc 𝔐 _ _ _ p x fun q y hy => ih _ hy q y rfl
      exact hv.trans (key _ _ _ rfl)
    · intro h
      have f : IsFun (relSet fun c y : 𝔐.N => y = F 𝔐 (V 0) (WeakBase.fst c) (WeakBase.snd c)) := ⟨relSet_mem (by rdd [s.app2]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
      have g : Uni.vl2 (relSet fun c y : 𝔐.N => y = F 𝔐 (V 0) (WeakBase.fst c) (WeakBase.snd c)) = F 𝔐 (V 0) := funext fun p => funext fun x => by
        rw [Uni.vl2, vl_val f, mem_relSet (R := fun c y => y = F 𝔐 (V 0) (WeakBase.fst c) (WeakBase.snd c)).mp (f.pair_val _), fst_pair, snd_pair]
      exact ⟨⟨_, f.mem⟩, f, fun p x => by rw [g]; exact cl 𝔐 _ p x, by rw [g]; exact h⟩⟩

/-! ### A set as a base step -/

/-- **X is a base step**: a function j ↦ X(j); the number of rows is the same for all j and not 0; the first row begins with 3; for j ≥ 4 all rows are rows, and none has the form (0,·,·,3,…). -/
def IsStp {𝔐 : Model.{0}} [RCA0 𝔐] (X : Set 𝔐.N) : Prop :=
  IsFun X ∧ (∀ j, leng (vl X j) = leng (vl X 0)) ∧ leng (vl X 0) ≠ 0 ∧ (∀ j, fe (nth (vl X j) 0) = thr) ∧ ∀ j, nu 4 ≤ j → Gd (vl X j)
open Classical in
/-- The step with the rows X(j); the step ε if X is no step. -/
def st {𝔐 : Model.{0}} [RCA0 𝔐] (X : 𝔐.sets) : Stp 𝔐 :=
  if h : IsStp X.1 then ⟨vl X.1, fn_vl h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ else eps 𝔐
theorem st_T {𝔐 : Model.{0}} [RCA0 𝔐] {X : 𝔐.sets} (h : IsStp X.1) (j : 𝔐.N) : (st X).T j = vl X.1 j := by rw [st, dif_pos h]
/-- **Each base step of the model is given by a set.** -/
theorem st_onto {𝔐 : Model.{0}} [RCA0 𝔐] (S : Stp 𝔐) : ∃ X : 𝔐.sets, IsStp X.1 ∧ st X = S := by
  have s := S.fn
  have f : IsFun (relSet fun x y : 𝔐.N => y = S.T x) := ⟨relSet_mem (by rdd [s.app1]), fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
  have g : vl (relSet fun x y : 𝔐.N => y = S.T x) = S.T := funext fun x => (vl_val f x).trans (mem_relSet (R := fun x y => y = S.T x).mp (f.pair_val x))
  have h : IsStp (relSet fun x y : 𝔐.N => y = S.T x) := by rw [IsStp, g]; exact ⟨f, S.len, S.ne, S.fst, S.gd⟩
  refine ⟨⟨_, f.mem⟩, h, ?_⟩
  rw [st, dif_pos h]; obtain ⟨T, _, _, _, _, _⟩ := S; congr
theorem isStp_eps (𝔐 : Model.{0}) [RCA0 𝔐] : ∃ X : 𝔐.sets, IsStp X.1 := (st_onto (eps 𝔐)).imp fun _ h => h.1

/-! ### The formulas for the tapes over X -/

attribute [local irreducible] T0 Tn trel tunr tup tdn nod slo Bl dbl snc dat pce wr stm fac app nth leng can mp1 mp2 mpk mpw nu

def dGd : Df (n := 1) (k := 0) fun 𝔐 _ v _ => Gd (v 0 : 𝔐.N) := by
  refine (Df.and (.ap1 dLs (.var 0)) (.all (R := fun 𝔐 _ v i _ => i < leng (v 0) → Gr (nth (v 0) i)) (.imp (.ltF (.var 0) (dleng.app1 (.var 1))) (.ap1 (P := fun 𝔐 _ r => Gr r) ?_ (dnth.app2 (.var 1) (.var 0)))))).cast fun _ _ _ _ => Iff.rfl
  unfold Gr Wr fe ff thr
  exact .and (.and (by dff) (.ap1 dLs (by dff))) (by dff)
/-- **"X is a base step."** -/
def dIsStp : Df (n := 0) (k := 1) fun 𝔐 _ _ V => IsStp (V 0).1 := by
  unfold IsStp fe thr
  exact .and (.isFun 0) (.and (.all (R := fun 𝔐 _ _ j V => leng (vl (V 0).1 j) = leng (vl (V 0).1 0)) (by dff [dleng.app1])) (.and (by dff [dleng.app1])
    (.and (.all (R := fun 𝔐 _ _ j V => hd (hd (nth (vl (V 0).1 j) 0)) = 1 + 1 + 1) (by dff [dnth.app2]))
      (.all (R := fun 𝔐 _ _ j V => nu 4 ≤ j → Gd (vl (V 0).1 j)) (.imp (.leF (dfNu 4) (.var 0)) (.ap1 dGd (.vl (.var 0) 0)))))))
/-- The rows X(j). -/
def dTX : DfF (n := 1) (k := 1) fun 𝔐 _ v V => (st (V 0)).T (v 0) := by
  classical
  exact (DfF.ite (P := fun 𝔐 _ _ V => IsStp (V 0).1) (i := fun _ _ _ _ => inferInstance) (dIsStp.ren (m := 1) (l := 1) Fin.elim0 id) (.vl (.var 0) 0) (dfT0.app1 (.var 0))).cast fun 𝔐 _ v V => by
    by_cases h : IsStp (V 0).1
    · rw [if_pos h, st_T h]
    · rw [if_neg h, st, dif_neg h, T0]; rfl
/-- The bases T_k(j) over X. -/
def dTbX : DfF (n := 2) (k := 1) fun 𝔐 _ v V => Bas.Tb (st (V 0)) (v 0) (v 1) := by
  classical
  refine .recX (F := fun 𝔐 _ X k j => Bas.Tb (st X) k j) (fun 𝔐 _ X G k j => if k = 0 then (st X).T j else Tn j (G (pd k) j))
    (.ite (by dff) (dTX.appS1 (F := fun 𝔐 _ X j => (st X).T j) 1 (.var 1)) (by dff [dfTn.app2])) (fun _ _ k _ => k) (fun _ _ => .var 0) (fun _ _ X => Bas.fn_Tb _) (fun _ _ X k j => ?_) fun _ _ X G G' k j e => ?_
  · by_cases h : k = 0
    · rw [if_pos h, h, Bas.Tb_zero]
    · rw [if_neg h, ← Bas.Tb_succ, pd_add h]
  · split_ifs with h
    · rfl
    · rw [e _ _ (pd_lt h)]

section
variable {n k : ℕ} {F G H K L M : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def dLbX (i : Fin k) (h1 : DfF F) (h2 : DfF G) (h3 : DfF H) (h4 : DfF K) : DfF fun 𝔐 _ v V => Bas.Lb (st (V i)) (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) := by
  have t := dTbX.appS2 (F := fun 𝔐 _ X k j => Bas.Tb (st X) k j) i h1 h4
  exact (dapp.app2 t (dfDbl.app3 h3 (dfBl.app3 h2 h4 (h4.add (dleng.app1 t))) (h4.add (dleng.app1 t)))).cast fun 𝔐 _ v V => by rw [Bas.Lb]
def dfrsX (i : Fin k) (h1 : DfF F) (h2 : DfF G) (h3 : DfF H) : DfF fun 𝔐 _ v V => Bas.frs (st (V i)) (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) :=
  (dapp.app2 h2 (dLbX i h1 h2 h3 (dfSlo.app1 h2))).cast fun 𝔐 _ v V => by rw [Bas.frs]
def dmvRX (i : Fin k) (h1 : DfF F) (h2 : DfF G) (h3 : DfF H) (h4 : DfF K) (h5 : DfF L) (h6 : DfF M) : DfF fun 𝔐 _ v V => Bas.mvR (st (V i)) (F 𝔐 v V) (G 𝔐 v V) (H 𝔐 v V) (K 𝔐 v V) (L 𝔐 v V) (M 𝔐 v V) :=
  (dapp.app2 (dfrsX i h1 h2 h3) (dfWr.app3 (dfDat.app4 (dLbX i h1 h2 h3 (dfSlo.app1 (dfrsX i h1 h2 h3))) (dfSlo.app1 (dfrsX i h1 h2 h3)) h4 h5) .zero h6)).cast fun 𝔐 _ v V => by rw [Bas.mvR]
end

/-- The rows of a source over X and the list of the rows of a list, in one function. -/
def dRPX : DfF (n := 2) (k := 1) fun 𝔐 _ v V => RCA0.pair (Bas.RR (st (V 0)) (v 0) (v 1)) (Bas.Rl (st (V 0)) (v 0) (v 1)) := by
  classical
  refine .recX (F := fun 𝔐 _ X k x => RCA0.pair (Bas.RR (st X) k x) (Bas.Rl (st X) k x)) (fun 𝔐 _ X G k x => RCA0.pair
      (src x fac (fst (G (k + 1) (tl x))) (Bas.mvR (st X) k (fst (G k (mp1 x))) (fst (G k (mp2 x))) (leng (mpk x)) (snd (G k (mpk x))) (mpw x)))
      (if x = 0 then 0 else cons (fst (G k (hd x))) (snd (G k (tl x)))))
    (.pair (dsrc.app4 (.var 1) dfFac (.fst (.vl2 (.add (.var 0) .one) (.tl (.var 1)) 0))
        (dmvRX 1 (.var 0) (.fst (.vl2 (.var 0) (dmp1.app1 (.var 1)) 0)) (.fst (.vl2 (.var 0) (dmp2.app1 (.var 1)) 0)) (dleng.app1 (dmpk.app1 (.var 1))) (.snd (.vl2 (.var 0) (dmpk.app1 (.var 1)) 0)) (dmpw.app1 (.var 1))))
      (.ite (.eqF (.var 1) .zero) .zero (.cons (.fst (.vl2 (.var 0) (.hd (.var 1)) 0)) (.snd (.vl2 (.var 0) (.tl (.var 1)) 0)))))
    (fun _ _ _ x => x) (fun _ _ => .var 1) (fun _ _ X => .pair (Bas.fn_RR _) (Bas.fn_Rl _)) (fun _ _ X k x => ?_) fun _ _ X G G' k x e => ?_
  · simp only [fst_pair, snd_pair]
    exact congrArg₂ _ ((Bas.RR_ex (st X)).choose_spec.choose_spec.2.2.1 k x) ((Bas.RR_ex (st X)).choose_spec.choose_spec.2.2.2 k x)
  · refine congrArg₂ _ (src_congr (fun h => by rw [e _ _ (tl_lt h)]) fun h => ?_) ?_
    · obtain ⟨a, b, c, -⟩ := mp_lt h
      rw [e _ _ a, e _ _ b, e _ _ c]
    · split_ifs with h
      · rfl
      · rw [e _ _ (hd_lt h), e _ _ (tl_lt h)]
def dRRX : DfF (n := 2) (k := 1) fun 𝔐 _ v V => Bas.RR (st (V 0)) (v 0) (v 1) := (DfF.fst dRPX).cast fun _ _ _ _ => fst_pair _ _
/-- **"y is the tape of p over X."** -/
def dPrtX : DfF (n := 1) (k := 1) fun 𝔐 _ v V => Bas.prt (st (V 0)) (v 0) :=
  (dapp.app2 dfStm (dRRX.appS2 (F := fun 𝔐 _ X k p => Bas.RR (st X) k p) 0 .zero (dcan.app1 (.var 0)))).cast fun 𝔐 _ v V => by rw [Bas.prt]
section
variable {n k : ℕ} {F : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], (Fin n → 𝔐.N) → (Fin k → 𝔐.sets) → 𝔐.N}
def DfF.prtX (h : DfF F) (i : Fin k) : DfF fun 𝔐 _ v V => Bas.prt (st (V i)) (F 𝔐 v V) := dPrtX.appS1 (F := fun 𝔐 _ X p => Bas.prt (st X) p) i h
end
/-- **"U is a canonical tape over X."** -/
def dTpX : Df (n := 1) (k := 1) fun 𝔐 _ v V => Tp (st (V 0)) (v 0) :=
  .ex (R := fun 𝔐 _ v p V => Leg p ∧ Bas.prt (st (V 0)) p = v 0) (.and (.ap1 dLeg (.var 0)) (.eqF (.prtX (.var 0) 0) (.var 1)))
/-- **"U is before V over X."** -/
def dtLtX : Df (n := 2) (k := 1) fun 𝔐 _ v V => tLt (st (V 0)) (v 0) (v 1) :=
  .ex (R := fun 𝔐 _ v p V => ∃ q, Leg p ∧ Leg q ∧ Bas.prt (st (V 0)) p = v 0 ∧ Bas.prt (st (V 0)) q = v 1 ∧ sLt p q)
    (.ex (R := fun 𝔐 _ v q V => Leg (v 0) ∧ Leg q ∧ Bas.prt (st (V 0)) (v 0) = v 1 ∧ Bas.prt (st (V 0)) q = v 2 ∧ sLt (v 0) q)
      (.and (.ap1 dLeg (.var 1)) (.and (.ap1 dLeg (.var 0)) (.and (.eqF (.prtX (.var 1) 0) (.var 2)) (.and (.eqF (.prtX (.var 0) 0) (.var 3)) (dsLt.ap2 (.var 1) (.var 0)))))))

/-! ### Orders with a set parameter -/

section
variable {P : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → Prop} {E : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.sets → 𝔐.N → 𝔐.N → Prop}
  (p : Df (n := 1) (k := 1) fun 𝔐 _ v V => P 𝔐 (V 0) (v 0)) (e : Df (n := 2) (k := 1) fun 𝔐 _ v V => E 𝔐 (V 0) (v 0) (v 1))
  (hp : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] X, {x : 𝔐.N | P 𝔐 X x} ∈ 𝔐.sets) (he : ∀ (𝔐 : Model.{0}) [RCA0 𝔐] X, relSet (E 𝔐 X) ∈ 𝔐.sets)
include p e hp he
/-- {x | P X x} with the order E X is a linear order. -/
def Df.linX : Df (n := 0) (k := 1) fun 𝔐 _ _ V => Lin {x : 𝔐.N | P 𝔐 (V 0) x} (relSet (E 𝔐 (V 0))) :=
  (Df.and (.all (R := fun 𝔐 _ _ x V => P 𝔐 (V 0) x → ¬ E 𝔐 (V 0) x x) (.imp (.apS1 p 0 (.var 0)) (.not (.apS2 e 0 (.var 0) (.var 0)))))
    (.and (.all (R := fun 𝔐 _ _ x V => ∀ y z, P 𝔐 (V 0) x → P 𝔐 (V 0) y → P 𝔐 (V 0) z → E 𝔐 (V 0) x y → E 𝔐 (V 0) y z → E 𝔐 (V 0) x z)
        (.all (R := fun 𝔐 _ v y V => ∀ z, P 𝔐 (V 0) (v 0) → P 𝔐 (V 0) y → P 𝔐 (V 0) z → E 𝔐 (V 0) (v 0) y → E 𝔐 (V 0) y z → E 𝔐 (V 0) (v 0) z)
        (.all (R := fun 𝔐 _ v z V => P 𝔐 (V 0) (v 1) → P 𝔐 (V 0) (v 0) → P 𝔐 (V 0) z → E 𝔐 (V 0) (v 1) (v 0) → E 𝔐 (V 0) (v 0) z → E 𝔐 (V 0) (v 1) z)
          (.imp (.apS1 p 0 (.var 2)) (.imp (.apS1 p 0 (.var 1)) (.imp (.apS1 p 0 (.var 0)) (.imp (.apS2 e 0 (.var 2) (.var 1)) (.imp (.apS2 e 0 (.var 1) (.var 0)) (.apS2 e 0 (.var 2) (.var 0))))))))))
      (.all (R := fun 𝔐 _ _ x V => ∀ y, P 𝔐 (V 0) x → P 𝔐 (V 0) y → E 𝔐 (V 0) x y ∨ x = y ∨ E 𝔐 (V 0) y x) (.all (R := fun 𝔐 _ v y V => P 𝔐 (V 0) (v 0) → P 𝔐 (V 0) y → E 𝔐 (V 0) (v 0) y ∨ v 0 = y ∨ E 𝔐 (V 0) y (v 0))
        (.imp (.apS1 p 0 (.var 1)) (.imp (.apS1 p 0 (.var 0)) (.or (.apS2 e 0 (.var 1) (.var 0)) (.or (.eqF (.var 1) (.var 0)) (.apS2 e 0 (.var 0) (.var 1)))))))))).cast fun 𝔐 _ _ V => by
    have l (x y : 𝔐.N) : Less (relSet (E 𝔐 (V 0))) x y ↔ E 𝔐 (V 0) x y := mem_relSet
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨hp 𝔐 _, he 𝔐 _, by simpa only [l, Set.mem_setOf_eq] using a, by simpa only [l, Set.mem_setOf_eq] using b, by simpa only [l, Set.mem_setOf_eq] using c⟩
    · intro h
      exact ⟨by simpa only [l, Set.mem_setOf_eq] using h.irr, by simpa only [l, Set.mem_setOf_eq] using h.tr, by simpa only [l, Set.mem_setOf_eq] using h.tot⟩
/-- {x | P X x} with the order E X is a well-order. -/
def Df.woX : Df (n := 0) (k := 1) fun 𝔐 _ _ V => WO {x : 𝔐.N | P 𝔐 (V 0) x} (relSet (E 𝔐 (V 0))) :=
  ((Df.linX p e hp he).and (Df.not (.exS (R := fun 𝔐 _ _ G V => IsFun G.1 ∧ (∀ n, P 𝔐 (V 0) (Uni.vl G.1 n)) ∧ ∀ n, E 𝔐 (V 0) (Uni.vl G.1 (n + 1)) (Uni.vl G.1 n))
    (.and (.isFun 0) (.and (.all (R := fun 𝔐 _ _ n V => P 𝔐 (V 1) (Uni.vl (V 0).1 n)) (.apS1 p 1 (.vl (.var 0) 0)))
      (.all (R := fun 𝔐 _ _ n V => E 𝔐 (V 1) (Uni.vl (V 0).1 (n + 1)) (Uni.vl (V 0).1 n)) (.apS2 e 1 (.vl (.add (.var 0) .one) 0) (.vl (.var 0) 0)))))))).cast fun 𝔐 _ _ V => by
    have l (x y : 𝔐.N) : Less (relSet (E 𝔐 (V 0))) x y ↔ E 𝔐 (V 0) x y := mem_relSet
    constructor
    · rintro ⟨a, b⟩
      exact { a with nd := fun ⟨F, f, d, k⟩ => b ⟨⟨F, f.mem⟩, f, by simpa only [vl_val f, Set.mem_setOf_eq] using d, by simpa only [vl_val f, l] using k⟩ }
    · exact fun h => ⟨h.toLin, fun ⟨G, g, d, k⟩ => h.nd ⟨G.1, g, by simpa only [vl_val g, Set.mem_setOf_eq] using d, by simpa only [vl_val g, l] using k⟩⟩
end

/-! ### The sentences -/

def dStpLin : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X : 𝔐.sets, IsStp X.1 → Lin {U : 𝔐.N | Tp (st X) U} (relSet (tLt (st X))) :=
  .allS (R := fun 𝔐 _ _ X _ => IsStp X.1 → Lin {U : 𝔐.N | Tp (st X) U} (relSet (tLt (st X))))
    (.imp dIsStp (.linX (P := fun _ _ X U => Tp (st X) U) (E := fun _ _ X U V => tLt (st X) U V) dTpX dtLtX (fun _ _ X => (tp_set _).1) fun _ _ X => (tp_set _).2))
def dStpWO : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X : 𝔐.sets, IsStp X.1 → WO {U : 𝔐.N | Tp (st X) U} (relSet (tLt (st X))) :=
  .allS (R := fun 𝔐 _ _ X _ => IsStp X.1 → WO {U : 𝔐.N | Tp (st X) U} (relSet (tLt (st X))))
    (.imp dIsStp (.woX (P := fun _ _ X U => Tp (st X) U) (E := fun _ _ X U V => tLt (st X) U V) dTpX dtLtX (fun _ _ X => (tp_set _).1) fun _ _ X => (tp_set _).2))
def dStpUni : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X : 𝔐.sets, IsStp X.1 → ∀ p q : 𝔐.N, Leg p → Leg q → (Bas.prt (st X) p = Bas.prt (st X) q ↔ cE (cp 0 p) (cp 0 q) = .eq) :=
  .allS (R := fun 𝔐 _ _ X _ => IsStp X.1 → ∀ p q : 𝔐.N, Leg p → Leg q → (Bas.prt (st X) p = Bas.prt (st X) q ↔ cE (cp 0 p) (cp 0 q) = .eq))
    (.imp dIsStp (.all (R := fun 𝔐 _ _ p V => ∀ q : 𝔐.N, Leg p → Leg q → (Bas.prt (st (V 0)) p = Bas.prt (st (V 0)) q ↔ cE (cp 0 p) (cp 0 q) = .eq))
      (.all (R := fun 𝔐 _ v q V => Leg (v 0) → Leg q → (Bas.prt (st (V 0)) (v 0) = Bas.prt (st (V 0)) q ↔ cE (cp 0 (v 0)) (cp 0 q) = .eq))
        (.imp (.ap1 dLeg (.var 1)) (.imp (.ap1 dLeg (.var 0)) (.iff (.eqF (.prtX (.var 1) 0) (.prtX (.var 0) 0)) ((dcE.app2 (dcp.app2 .zero (.var 1)) (dcp.app2 .zero (.var 0))).d .eq)))))))
def dStpChg : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => ∀ X Y : 𝔐.sets, IsStp X.1 → IsStp Y.1 → ∀ p q : 𝔐.N, Leg p → Leg q →
    (Bas.prt (st X) p = Bas.prt (st X) q ↔ Bas.prt (st Y) p = Bas.prt (st Y) q) ∧ (tLt (st X) (Bas.prt (st X) p) (Bas.prt (st X) q) ↔ tLt (st Y) (Bas.prt (st Y) p) (Bas.prt (st Y) q)) :=
  .allS (R := fun 𝔐 _ _ X _ => ∀ Y : 𝔐.sets, IsStp X.1 → IsStp Y.1 → ∀ p q : 𝔐.N, Leg p → Leg q →
      (Bas.prt (st X) p = Bas.prt (st X) q ↔ Bas.prt (st Y) p = Bas.prt (st Y) q) ∧ (tLt (st X) (Bas.prt (st X) p) (Bas.prt (st X) q) ↔ tLt (st Y) (Bas.prt (st Y) p) (Bas.prt (st Y) q)))
    (.allS (R := fun 𝔐 _ _ Y V => IsStp (V 0).1 → IsStp Y.1 → ∀ p q : 𝔐.N, Leg p → Leg q →
        (Bas.prt (st (V 0)) p = Bas.prt (st (V 0)) q ↔ Bas.prt (st Y) p = Bas.prt (st Y) q) ∧ (tLt (st (V 0)) (Bas.prt (st (V 0)) p) (Bas.prt (st (V 0)) q) ↔ tLt (st Y) (Bas.prt (st Y) p) (Bas.prt (st Y) q)))
      (.imp (dIsStp.ren (m := 0) (l := 2) id fun _ => 1) (.imp (dIsStp.ren (m := 0) (l := 2) id fun _ => 0)
        (.all (R := fun 𝔐 _ _ p V => ∀ q : 𝔐.N, Leg p → Leg q → (Bas.prt (st (V 1)) p = Bas.prt (st (V 1)) q ↔ Bas.prt (st (V 0)) p = Bas.prt (st (V 0)) q) ∧
            (tLt (st (V 1)) (Bas.prt (st (V 1)) p) (Bas.prt (st (V 1)) q) ↔ tLt (st (V 0)) (Bas.prt (st (V 0)) p) (Bas.prt (st (V 0)) q)))
          (.all (R := fun 𝔐 _ v q V => Leg (v 0) → Leg q → (Bas.prt (st (V 1)) (v 0) = Bas.prt (st (V 1)) q ↔ Bas.prt (st (V 0)) (v 0) = Bas.prt (st (V 0)) q) ∧
              (tLt (st (V 1)) (Bas.prt (st (V 1)) (v 0)) (Bas.prt (st (V 1)) q) ↔ tLt (st (V 0)) (Bas.prt (st (V 0)) (v 0)) (Bas.prt (st (V 0)) q)))
            (.imp (.ap1 dLeg (.var 1)) (.imp (.ap1 dLeg (.var 0)) (.and (.iff (.eqF (.prtX (.var 1) 1) (.prtX (.var 0) 1)) (.eqF (.prtX (.var 1) 0) (.prtX (.var 0) 0)))
              (.iff (.apS2 (P := fun _ _ X U V => tLt (st X) U V) dtLtX 1 (.prtX (.var 1) 1) (.prtX (.var 0) 1)) (.apS2 (P := fun _ _ X U V => tLt (st X) U V) dtLtX 0 (.prtX (.var 1) 0) (.prtX (.var 0) 0)))))))))))

/-- **For every base step the canonical tapes over it are a linear order**, as a sentence. -/
def stpLinSent : Sentence := dStpLin.φ
/-- **For every base step the canonical tapes over it are a well-order**, as a sentence. -/
def stpWOSent : Sentence := dStpWO.φ
/-- **For every base step two legal sources have the same tape iff their values are equivalent**, as a sentence. -/
def stpUniSent : Sentence := dStpUni.φ
/-- **The order of the tapes is the same over any two base steps**, as a sentence. -/
def stpChgSent : Sentence := dStpChg.φ

section
variable (𝔐 : Model.{0}) [RCA0 𝔐]
/-- **What `stpLinSent` says in a model of RCA₀**: with S for every base step of the model. -/
theorem tru_stpLin : Tru 𝔐 stpLinSent ↔ ∀ S : Stp 𝔐, Lin {U : 𝔐.N | Tp S U} (relSet (tLt S)) :=
  (dStpLin.tru_iff 𝔐).trans ⟨fun h S => by obtain ⟨X, k, rfl⟩ := st_onto S; exact h X k, fun h X _ => h _⟩
/-- **What `stpWOSent` says in a model of RCA₀.** -/
theorem tru_stpWO : Tru 𝔐 stpWOSent ↔ ∀ S : Stp 𝔐, WO {U : 𝔐.N | Tp S U} (relSet (tLt S)) :=
  (dStpWO.tru_iff 𝔐).trans ⟨fun h S => by obtain ⟨X, k, rfl⟩ := st_onto S; exact h X k, fun h X _ => h _⟩
/-- What `stpUniSent` says in a model of RCA₀. -/
theorem tru_stpUni : Tru 𝔐 stpUniSent ↔ ∀ S : Stp 𝔐, ∀ p q : 𝔐.N, Leg p → Leg q → (Bas.prt S p = Bas.prt S q ↔ cE (cp 0 p) (cp 0 q) = .eq) :=
  (dStpUni.tru_iff 𝔐).trans ⟨fun h S => by obtain ⟨X, k, rfl⟩ := st_onto S; exact h X k, fun h X _ => h _⟩
/-- What `stpChgSent` says in a model of RCA₀. -/
theorem tru_stpChg : Tru 𝔐 stpChgSent ↔ ∀ S S' : Stp 𝔐, ∀ p q : 𝔐.N, Leg p → Leg q →
    (Bas.prt S p = Bas.prt S q ↔ Bas.prt S' p = Bas.prt S' q) ∧ (tLt S (Bas.prt S p) (Bas.prt S q) ↔ tLt S' (Bas.prt S' p) (Bas.prt S' q)) :=
  (dStpChg.tru_iff 𝔐).trans ⟨fun h S S' => by obtain ⟨X, k, rfl⟩ := st_onto S; obtain ⟨Y, l, rfl⟩ := st_onto S'; exact h X Y k l, fun h X Y _ _ => h _ _⟩
end

/-- **RCA₀ derives: for every base step the canonical tapes over it are a linear order.** -/
theorem stpLin_prv : Prv RCA stpLinSent := dStpLin.prv fun _ _ _ _ => tp_Lin _
/-- **RCA₀ derives: KT(Σ) implies that for every base step the canonical tapes over it are a well-order.** -/
theorem kt_stpWO_prv : Prv RCA (ktSent ⟹ stpWOSent) := prv_imp dKt dStpWO fun _ _ w _ _ => tp_WO w _
/-- RCA₀ derives unique reading for every base step. -/
theorem stpUni_prv : Prv RCA stpUniSent := dStpUni.prv fun _ _ _ _ _ _ h k => prt_iff h k
/-- RCA₀ derives that the order of the tapes does not depend on the step. -/
theorem stpChg_prv : Prv RCA stpChgSent := dStpChg.prv fun _ _ _ _ _ _ _ _ h k => change _ _ h k
/-- `stpWOSent` is true in ℕ. -/
theorem stpWOSent_nat : Tru standard stpWOSent := (tru_stpWO standard).mpr fun S => tp_WO kt_nat S
end
end LogicUnity.CrossRepo.WeakBase.Uni

section
open LogicUnity.CrossRepo.WeakBase.Uni
#print axioms st_onto
#print axioms tru_stpLin
#print axioms tru_stpWO
#print axioms tru_stpUni
#print axioms tru_stpChg
#print axioms stpLin_prv
#print axioms kt_stpWO_prv
#print axioms stpUni_prv
#print axioms stpChg_prv
#print axioms stpWOSent_nat
end
