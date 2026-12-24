import LogicUnity.CrossRepo.RoadWeakBaseBasRead

/-!
# WEAK BASE, tapes over any base step, part 3: the order of the canonical tapes, in every model of RCA₀

S is any base step of the model (`Stp`), and `Tp S U` says: U is printed over S from some legal source. These are the canonical tapes over S; over the step ε they are the canonical codes of the parser (`tp_eps`).

* `prt_iff`: two legal sources have the same tape over S iff they have ≡ values. So the order `tLt S` of the tapes, by the values of their sources, does not depend on the choice of the sources (`tLt_prt`).
* **`tp_lin`**: it is a linear order of the canonical tapes. **`tp_wo`**: with KT(Σ) no sequence of tapes of the model descends.
* **`change`**: for two steps S, S′ the tapes of p and q over S are in the same order as those over S′. `carry`: from the canonical codes over ε to the tapes over S there is one function of the model that keeps the order, and each tape over S is a value.
* `order_any`: the part that needs nothing of the step: for every function `pr` of canonical sources, and every reader `rd` with legal values, the codes U with pr(rd U) = U are linearly ordered, and well-ordered if KT(Σ) holds.

Not here: a parser over S. `Tp S` is given by ∃p; that it is a set of the model is proved on paper only (by the parser).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Bas
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false

section
variable {p q r U V W : 𝔐.N} {S S' : Stp 𝔐}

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
def Tp (S : Stp 𝔐) (U : 𝔐.N) : Prop := ∃ p, Leg p ∧ prt S p = U
/-- The order of the canonical tapes: by the values of the sources. -/
def tLt (S : Stp 𝔐) (U V : 𝔐.N) : Prop := ∃ p q, Leg p ∧ Leg q ∧ prt S p = U ∧ prt S q = V ∧ sLt p q

/-- **The order does not depend on the sources that are chosen.** -/
theorem tLt_prt (h : Leg p) (k : Leg q) : tLt S (prt S p) (prt S q) ↔ sLt p q := by
  refine ⟨fun ⟨p', q', h', k', e, f, l⟩ => ?_, fun l => ⟨p, q, h, k, rfl, rfl, l⟩⟩
  have a := (prt_can h' h).mp e; have b := (prt_can k' k).mp f
  rw [← sLt_can h k, ← a, ← b]; exact (sLt_can h' k').mpr l

/-- **The canonical tapes over S are linearly ordered**, in every model of RCA₀, for every base step S. -/
theorem tp_lin (S : Stp 𝔐) : (∀ U, ¬ tLt S U U) ∧ (∀ U V W, tLt S U V → tLt S V W → tLt S U W) ∧ ∀ U V, Tp S U → Tp S V → tLt S U V ∨ U = V ∨ tLt S V U := by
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
theorem tp_wo (w : KT 𝔐 sig4 sig4) (S : Stp 𝔐) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, ∀ n, tLt S (f.val (n + 1)) (f.val n) := by
  rintro ⟨F, f, d⟩
  obtain ⟨G, g, h⟩ := sources (S := S) f fun n => by obtain ⟨-, q, -, k, -, e, -⟩ := d n; exact ⟨q, k, e⟩
  refine no_descent_src w ⟨G, g, fun n => ?_⟩
  have := d n
  rw [← (h n).2, ← (h (n + 1)).2] at this
  exact (tLt_prt (h _).1 (h _).1).mp this

/-! ### Two steps -/

/-- **The step does not matter**: the tapes of p and q over S are equal, or in order, iff those over S′ are. -/
theorem change (S S' : Stp 𝔐) (h : Leg p) (k : Leg q) : (prt S p = prt S q ↔ prt S' p = prt S' q) ∧ (tLt S (prt S p) (prt S q) ↔ tLt S' (prt S' p) (prt S' q)) :=
  ⟨(prt_iff h k).trans (prt_iff h k).symm, (tLt_prt h k).trans (tLt_prt h k).symm⟩
/-- Over the step ε the canonical tapes are the canonical codes of `RoadWeakBaseTapLegal`, with their order. -/
theorem tp_eps : (Tp (eps 𝔐) U ↔ Cod U) ∧ (Cod U → Cod V → (tLt (eps 𝔐) U V ↔ cLt U V)) := by
  have e : ∀ {U : 𝔐.N}, Tp (eps 𝔐) U ↔ Cod U := by intro U; rw [cod_iff]; unfold Tp; simp only [prt_eps]
  refine ⟨e, fun h k => ?_⟩
  obtain ⟨p, hp, rfl⟩ := cod_iff.mp h
  obtain ⟨q, hq, rfl⟩ := cod_iff.mp k
  rw [cLt_print hp hq, ← tLt_prt (S := eps 𝔐) hp hq, prt_eps, prt_eps]
/-- **From the canonical codes over ε to the canonical tapes over S**: read, and print over S. It is a function of the model, keeps the order in both directions, and each canonical tape over S is a value. -/
theorem carry (S : Stp 𝔐) : (Fn fun v : Fin 1 → 𝔐.N => prt S (srcT (v 0))) ∧ (∀ U, Cod U → Tp S (prt S (srcT U))) ∧
    (∀ U V, Cod U → Cod V → (cLt U V ↔ tLt S (prt S (srcT U)) (prt S (srcT V))) ∧ (prt S (srcT U) = prt S (srcT V) → U = V)) ∧ ∀ W, Tp S W → ∃ U, Cod U ∧ prt S (srcT U) = W := by
  refine ⟨by rdd [(fn_prt S).app1, fn_srcT.app1], fun U _ => ⟨_, srcT_leg U, rfl⟩, fun U V h k => ⟨?_, fun e => ?_⟩, ?_⟩
  · rw [tLt_prt (srcT_leg U) (srcT_leg V)]; exact cLt_iff
  · exact cod_eq h k ((prt_can (srcT_leg U) (srcT_leg V)).mp e)
  · rintro W ⟨p, h, rfl⟩
    exact ⟨_, cod_print h, prt_congr (can_print h)⟩
end

/-! ### What holds without any condition on the step -/

/-- **The order needs only two things**: the printed code depends only on the canonical source, and the reader returns legal sources. -/
theorem order_any {pr rd : 𝔐.N → 𝔐.N} (hp : Fn fun v : Fin 1 → 𝔐.N => pr (v 0)) (hr : Fn fun v : Fin 1 → 𝔐.N => rd (v 0)) (leg : ∀ U, Leg (rd U)) (dep : ∀ p q, can p = can q → pr p = pr q) :
    Lin {U : 𝔐.N | pr (rd U) = U} (relSet fun U V : 𝔐.N => sLt (rd U) (rd V)) ∧ (KT 𝔐 sig4 sig4 → WO {U : 𝔐.N | pr (rd U) = U} (relSet fun U V : 𝔐.N => sLt (rd U) (rd V))) := by
  have L {U V : 𝔐.N} : Less (relSet fun U V : 𝔐.N => sLt (rd U) (rd V)) U V ↔ sLt (rd U) (rd V) := mem_relSet
  have l : Lin {U : 𝔐.N | pr (rd U) = U} (relSet fun U V : 𝔐.N => sLt (rd U) (rd V)) := by
    refine ⟨set0 (by rdd [hp.app1, hr.app1]), relSet_mem (by rdd [sig_sLt.ap2, hr.app1]), fun U _ h => sLt_irrefl _ (L.mp h), fun U V W _ _ _ h k => L.mpr (sLt_trans (L.mp h) (L.mp k)), fun U V h k => ?_⟩
    rcases sLt_total (rd U) (rd V) with a | a | a
    · exact .inl (L.mpr a)
    · exact .inr (.inr (L.mpr a))
    · refine .inr (.inl ?_)
      have h : pr (rd U) = U := h; have k : pr (rd V) = V := k
      rw [← h, ← k]; exact dep _ _ (can_unique (leg U) (leg V) a)
  exact ⟨l, fun w => { l with nd := fun ⟨F, f, _, d⟩ => no_descent_along hr w ⟨F, f, fun n => L.mp (d n)⟩ }⟩

end LogicUnity.CrossRepo.WeakBase.Bas

section
open LogicUnity.CrossRepo.WeakBase.Bas
#print axioms unique_reading
#print axioms prt_eps
#print axioms tp_lin
#print axioms tp_wo
#print axioms change
#print axioms tp_eps
#print axioms carry
#print axioms order_any
end
