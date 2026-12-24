import LogicUnity.CrossRepo.RoadWeakBaseBatRead
import LogicUnity.CrossRepo.RoadWeakBaseBasOrd

/-!
# WEAK BASE, tapes over any base step without a condition on the rows, part 3: the order of the canonical tapes, in every model of RCA₀

`RoadWeakBaseBasOrd` for the steps `Base` of `RoadWeakBaseBatRow`, with the same names and proofs.

* `prt_iff`: two legal sources have the same tape over S iff they have ≡ values. `Tp S U`: U is the tape of a legal source. `tLt S`: the order of the tapes by the values of their sources (`tLt_prt`).
* **`tp_lin`**: it is a linear order. **`tp_wo`**: with KT(Σ) no sequence of tapes of the model descends. **`change`**, `carry`: two steps give the same order. `tp_eps`: over ε these are the canonical codes of the parser.
* `ofStp`, `prt_ofStp`: the steps of `RoadWeakBaseBasRow` are steps here, with the same print.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Bat
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false

section
variable {p q r U V W : 𝔐.N} {S S' : Base 𝔐}

/-! ### Printed tapes and values -/

/-- **Two legal sources have the same tape over S iff their values are equivalent.** -/
theorem prt_iff (h : Leg p) (k : Leg q) : prt S p = prt S q ↔ cE (cp 0 p) (cp 0 q) = .eq := by
  refine ⟨fun e => ?_, fun e => prt_congr (can_unique h k e)⟩
  rw [prt, prt] at e
  have v := unique_reading (leg_can h) (leg_can k) (app_cl e)
  rcases sLt_total p q with a | a | a
  · have := (sLt_can h k).mpr a; unfold sLt at this; rw [v] at this; exact absurd this (cE_irrefl _)
  · have := (sLt_can k h).mpr a; unfold sLt at this; rw [v] at this; exact absurd this (cE_irrefl _)
  · exact a
theorem prt_can (h : Leg p) (k : Leg q) : prt S p = prt S q ↔ can p = can q :=
  ⟨fun e => can_unique h k ((prt_iff h k).mp e), prt_congr⟩

/-- U is a canonical tape over the step S. -/
def Tp (S : Base 𝔐) (U : 𝔐.N) : Prop := ∃ p, Leg p ∧ prt S p = U
/-- The order of the canonical tapes: by the values of the sources. -/
def tLt (S : Base 𝔐) (U V : 𝔐.N) : Prop := ∃ p q, Leg p ∧ Leg q ∧ prt S p = U ∧ prt S q = V ∧ sLt p q

/-- **The order does not depend on the sources that are chosen.** -/
theorem tLt_prt (h : Leg p) (k : Leg q) : tLt S (prt S p) (prt S q) ↔ sLt p q := by
  refine ⟨fun ⟨p', q', h', k', e, f, l⟩ => ?_, fun l => ⟨p, q, h, k, rfl, rfl, l⟩⟩
  have a := (prt_can h' h).mp e; have b := (prt_can k' k).mp f
  rw [← sLt_can h k, ← a, ← b]; exact (sLt_can h' k').mpr l

/-- **The canonical tapes over S are linearly ordered**, in every model of RCA₀, for every base step S. -/
theorem tp_lin (S : Base 𝔐) : (∀ U, ¬ tLt S U U) ∧ (∀ U V W, tLt S U V → tLt S V W → tLt S U W) ∧ ∀ U V, Tp S U → Tp S V → tLt S U V ∨ U = V ∨ tLt S V U := by
  refine ⟨?_, ?_, ?_⟩
  · rintro U ⟨p, q, h, k, e, f, l⟩
    rw [← tLt_prt (S := S) h k, e, ← f, tLt_prt k k] at l
    exact sLt_irrefl _ l
  · rintro U V W ⟨p, q, h, k, rfl, rfl, l⟩ ⟨q', r, k', m, e, rfl, l'⟩
    rw [← tLt_prt (S := S) k' m, e, tLt_prt k m] at l'
    exact (tLt_prt h m).mpr (sLt_trans l l')
  · rintro U V ⟨p, h, rfl⟩ ⟨q, k, rfl⟩
    rcases sLt_total p q with a | a | a
    · exact .inl ((tLt_prt h k).mpr a)
    · exact .inr (.inr ((tLt_prt k h).mpr a))
    · exact .inr (.inl ((prt_iff h k).mpr a))

/-- A sequence of canonical tapes over S has a sequence of sources in the model: the least ones. -/
theorem sources {F : Set 𝔐.N} (f : IsFun F) (t : ∀ n, Tp S (f.val n)) : ∃ G : Set 𝔐.N, ∃ g : IsFun G, ∀ n, Leg (g.val n) ∧ prt S (g.val n) = f.val n := by
  let R (n p : 𝔐.N) : Prop := Leg p ∧ f.val n = prt S p
  have sR : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1) := by
    have m := f.mem
    exact Sig0.of_iff (P := fun v : Fin 2 → 𝔐.N => Leg (v 1) ∧ pair (v 0) (prt S (v 1)) ∈ F) (by rdd [sig_leg.ap1, (fn_prt S).app1, m]) fun v => and_congr_right fun _ => f.val_eq
  let Q (n p : 𝔐.N) : Prop := R n p ∧ ∀ q, q < p → ¬ R n q
  have sQ : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Q (v 0) (v 1) := by unfold Q; rdd [sR.ap2]
  have g : IsFun (relSet Q) := by
    refine ⟨relSet_mem sQ, fun n => ?_, fun n x y a b => ?_⟩
    · obtain ⟨p, h, e⟩ := t n
      obtain ⟨x, hx, m⟩ := sig_least (P := fun p => R n p) (Sig0.sig1 (by rdd [sR.ap2])) (a := p) ⟨h, e.symm⟩
      exact ⟨x, mem_relSet.mpr ⟨hx, m⟩⟩
    · have a := mem_relSet.mp a; have b := mem_relSet.mp b
      rcases lt_trichotomy x y with l | l | l
      · exact absurd a.1 (b.2 _ l)
      · exact l
      · exact absurd b.1 (a.2 _ l)
  exact ⟨_, g, fun n => by have := (mem_relSet (R := Q).mp (g.pair_val n)).1; exact ⟨this.1, this.2.symm⟩⟩

/-- **KT(Σ) ⇒ no sequence of canonical tapes over S descends**, in every model of RCA₀, for every base step S. -/
theorem tp_wo (w : KT 𝔐 sig4 sig4) (S : Base 𝔐) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, tLt S (f.val (n + 1)) (f.val n) := by
  rintro ⟨F, f, d⟩
  obtain ⟨G, g, h⟩ := sources (S := S) f fun n => by obtain ⟨-, q, -, k, -, e, -⟩ := d n; exact ⟨q, k, e⟩
  refine no_descent_src w ⟨G, g, fun n => ?_⟩
  have := d n
  rw [← (h n).2, ← (h (n + 1)).2] at this
  exact (tLt_prt (h _).1 (h _).1).mp this

/-! ### Two steps -/

/-- **The step does not matter**: the tapes of p and q over S are equal, or in order, iff those over S′ are. -/
theorem change (S S' : Base 𝔐) (h : Leg p) (k : Leg q) : (prt S p = prt S q ↔ prt S' p = prt S' q) ∧ (tLt S (prt S p) (prt S q) ↔ tLt S' (prt S' p) (prt S' q)) :=
  ⟨(prt_iff h k).trans (prt_iff h k).symm, (tLt_prt h k).trans (tLt_prt h k).symm⟩
/-- Over the step ε the canonical tapes are the canonical codes of `RoadWeakBaseTapLegal`, with their order. -/
theorem tp_eps : (Tp (eps 𝔐) U ↔ Cod U) ∧ (Cod U → Cod V → (tLt (eps 𝔐) U V ↔ cLt U V)) := by
  have e : ∀ {U : 𝔐.N}, Tp (eps 𝔐) U ↔ Cod U := by intro U; rw [cod_iff]; unfold Tp; simp only [prt_eps]
  refine ⟨e, fun h k => ?_⟩
  obtain ⟨p, hp, rfl⟩ := cod_iff.mp h
  obtain ⟨q, hq, rfl⟩ := cod_iff.mp k
  rw [cLt_print hp hq, ← tLt_prt (S := eps 𝔐) hp hq, prt_eps, prt_eps]
/-- **From the canonical codes over ε to the canonical tapes over S**: read, and print over S. It is a function of the model, keeps the order in both directions, and each canonical tape over S is a value. -/
theorem carry (S : Base 𝔐) : (Fn fun v : Fin 1 → 𝔐.N => prt S (srcT (v 0))) ∧ (∀ U, Cod U → Tp S (prt S (srcT U))) ∧
    (∀ U V, Cod U → Cod V → (cLt U V ↔ tLt S (prt S (srcT U)) (prt S (srcT V))) ∧ (prt S (srcT U) = prt S (srcT V) → U = V)) ∧ ∀ W, Tp S W → ∃ U, Cod U ∧ prt S (srcT U) = W := by
  refine ⟨by rdd [(fn_prt S).app1, fn_srcT.app1], fun U _ => ⟨_, srcT_leg U, rfl⟩, fun U V h k => ⟨?_, fun e => ?_⟩, ?_⟩
  · rw [tLt_prt (srcT_leg U) (srcT_leg V)]; exact cLt_iff
  · exact cod_eq h k ((prt_can (srcT_leg U) (srcT_leg V)).mp e)
  · rintro W ⟨p, h, rfl⟩
    exact ⟨_, cod_print h, prt_congr (can_print h)⟩
end

/-! ### The steps with the condition (S3) -/

/-- A step of `RoadWeakBaseBasRow` (with the condition: no row (0,·,·,3,…)) is a step here. -/
def ofStp (S : Bas.Stp 𝔐) : Base 𝔐 := ⟨S.T, S.fn, S.len, S.ne, S.fst, fun j h => (S.gd j h).wt⟩
section
variable (S : Bas.Stp 𝔐)
theorem Tb_ofStp (k j : 𝔐.N) : Tb (ofStp S) k j = Bas.Tb S k j := by
  refine strong1 (R := fun k => Tb (ofStp S) k j = Bas.Tb S k j) (by rdd [(fn_Tb (ofStp S)).app2, (Bas.fn_Tb S).app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · rw [Tb_zero, Bas.Tb_zero]; rfl
  · rw [Tb_succ, Bas.Tb_succ, ih _ (lt_succ_self _)]
theorem mvR_ofStp (k P Q d K w : 𝔐.N) : mvR (ofStp S) k P Q d K w = Bas.mvR S k P Q d K w := by
  have l (k P Q j : 𝔐.N) : Lb (ofStp S) k P Q j = Bas.Lb S k P Q j := by rw [Lb, Bas.Lb, Tb_ofStp]
  rw [mvR, Bas.mvR, frs, Bas.frs, l, l]
theorem RR_ofStp (p k : 𝔐.N) : RR (ofStp S) k p = Bas.RR S k p ∧ Rl (ofStp S) k p = Bas.Rl S k p := by
  refine strong2 (R := fun p k => RR (ofStp S) k p = Bas.RR S k p ∧ Rl (ofStp S) k p = Bas.Rl S k p) (by rdd [(fn_RR (ofStp S)).app2, (fn_Rl (ofStp S)).app2, (Bas.fn_RR S).app2, (Bas.fn_Rl S).app2]) (fun p ih k => ⟨?_, ?_⟩) p k
  · rw [RR, (RR_ex _).choose_spec.choose_spec.2.2.1, Bas.RR, (Bas.RR_ex S).choose_spec.choose_spec.2.2.1]
    refine src_congr (fun h => (ih _ (tl_lt h) _).1) fun h => ?_
    obtain ⟨a, b, c, -⟩ := mp_lt h
    rw [mvR_ofStp]
    exact congr (congr (congrArg₂ (fun x y => Bas.mvR S k x y (leng (mpk p))) (ih _ a k).1 (ih _ b k).1) (ih _ c k).2) rfl
  · by_cases h : p = 0
    · rw [h, Rl_nil, Bas.Rl_nil]
    · rw [Rl, (RR_ex _).choose_spec.choose_spec.2.2.2, Bas.Rl, (Bas.RR_ex S).choose_spec.choose_spec.2.2.2, if_neg h, if_neg h]
      exact congrArg₂ cons (ih _ (hd_lt h) k).1 (ih _ (tl_lt h) k).2
/-- **Over such a step the print is that of `RoadWeakBaseBasRow`.** -/
theorem prt_ofStp (p : 𝔐.N) : prt (ofStp S) p = Bas.prt S p := by rw [prt, Bas.prt, (RR_ofStp S _ _).1]
end

end LogicUnity.CrossRepo.WeakBase.Bat

section
open LogicUnity.CrossRepo.WeakBase.Bat
#print axioms unique_reading
#print axioms prt_eps
#print axioms tp_lin
#print axioms tp_wo
#print axioms change
#print axioms tp_eps
#print axioms carry
#print axioms prt_ofStp
end
