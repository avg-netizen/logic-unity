import ChainM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The chain is a chain in the sense of U**: A ⊂ A' ⊂ U, A codes the state, A and U agree on Σ¹₂ formulas. The sequence of `Cod.seq`, a set of A', satisfies `ChM` over U; its limit with the new top
is coded in A' again. So a finite chain of coded models gives `Steps` over the last one. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds.RealSubmodel (Family model)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section up
variable {M : Str} {A U : Family M} (sub : ∀ X, A.belongs X → U.belongs X)
include sub
/-- A set of the smaller model is one of the larger model. -/
theorem Dn₁.up {R : Num M → Prop} (h : Dn₁ (M := model A) R) : Dn₁ (M := model U) R := by
  obtain ⟨X, p, hp⟩ := h
  refine ⟨⟨X.1, sub _ X.2⟩, p, fun d => ((holds_sub U (fun x => member (M := M) x X.1) p _).trans ?_).trans (hp ((), d.2))⟩
  exact (Iff.of_eq (by congr 1)).trans (holds_sub A (fun x => member (M := M) x X.1) p _).symm
theorem Dn₂.up {R : Num M → Num M → Prop} (h : Dn₂ (M := model A) R) : Dn₂ (M := model U) R := by
  obtain ⟨X, p, hp⟩ := h
  refine ⟨⟨X.1, sub _ X.2⟩, p, fun d => ((holds_sub U (fun x => member (M := M) x X.1) p _).trans ?_).trans (hp (((), d.1.2), d.2))⟩
  exact (Iff.of_eq (by congr 1)).trans (holds_sub A (fun x => member (M := M) x X.1) p _).symm
theorem Dn₃.up {R : Num M → Num M → Num M → Prop} (h : Dn₃ (M := model A) R) : Dn₃ (M := model U) R := by
  obtain ⟨X, p, hp⟩ := h
  refine ⟨⟨X.1, sub _ X.2⟩, p, fun d => ((holds_sub U (fun x => member (M := M) x X.1) p _).trans ?_).trans (hp ((((), d.1.1.2), d.1.2), d.2))⟩
  exact (Iff.of_eq (by congr 1)).trans (holds_sub A (fun x => member (M := M) x X.1) p _).symm
end up

/-! ### The parts of the coded sets, as sets of A' -/
namespace Cod
variable {M : Str} {A A' : Family M} [TA : Tru (model A)] [HA : Th0 (model A)] [TA' : Tru (model A')] [HA' : Th0 (model A')] (K : Cod A A')
include K

theorem dn_St : DnF (M := model A') fun j => K.St j := by
  have s := u3_dS un_Z
  have z : ∀ {C : Ux}, Ut C fun d => zero (C.π d).M := fun {C} => Ut.zero C
  exact ⟨K.sat (R := fun P x => (dS (member · P.Z)).E x) (.rel₂ s.E z (Ut.last _)), K.sat₂ (R := fun P x y => (dS (member · P.Z)).lt x y) (.rel₃ s.lt z (Ut.last _).wk (Ut.last _)),
    K.sat₂ (R := fun P x y => (dS (member · P.Z)).R1 x y) (.rel₃ s.R1 z (Ut.last _).wk (Ut.last _)), K.sat₂ (R := fun P x y => (dS (member · P.Z)).R2 x y) (.rel₃ s.R2 z (Ut.last _).wk (Ut.last _)),
    K.sat (R := fun P x => (dS (member · P.Z)).G x) (.rel₂ s.G z (Ut.last _))⟩
theorem dt_dF (k : ℕ) : Dt₂ (M := model A') fun j x => dF (M := model A) k (member · (K.C j)) x := by
  have s := u3_dF un_Z k
  have z : ∀ {C : Ux}, Ut C fun d => zero (C.π d).M := fun {C} => Ut.zero C
  exact K.sat₂ (R := fun P x y => y = dF k (member · P.Z) x) (.rel₃ s z (Ut.last _).wk (Ut.last _))
theorem dn_dP (k : ℕ) : Dn₂ (M := model A') fun j x => dP (M := model A) k (member · (K.C j)) x := by
  have s := u3_dP un_Z k
  exact K.sat (R := fun P x => dP k (member · P.Z) x) (.rel₂ s (Ut.zero _) (Ut.last _))
end Cod

theorem DnF.co {M : Str} [Tru M] [Th0 M] {c : Num M → Sr (Num M)} (h : DnF c) {f : Num M → Num M} (hf : Dt₁ f) : DnF fun n => c (f n) := by
  have k1 : ∀ {E : Num M → Num M → Prop}, Dn₂ E → Dn₂ fun n x => E (f n) x := by intro E h; dn
  have k2 : ∀ {E : Num M → Num M → Num M → Prop}, Dn₃ E → Dn₃ fun n x y => E (f n) x y := by intro E h; dn
  exact ⟨k1 h.E, k2 h.lt, k2 h.R1, k2 h.R2, k1 h.G⟩
theorem DnF.up {M : Str} {A U : Family M} (sub : ∀ X, A.belongs X → U.belongs X) {c : Num M → Sr (Num M)} (h : DnF (M := model A) c) : DnF (M := model U) c :=
  ⟨Dn₂.up sub h.E, Dn₃.up sub h.lt, Dn₃.up sub h.R1, Dn₃.up sub h.R2, Dn₂.up sub h.G⟩

/-! ### The chain over U -/
section chain
variable {M : Str} {A A' U : Family M} [TA : Tru (model A)] [HA : Th0 (model A)] [TA' : Tru (model A')] [HA' : Th0 (model A')] [TU : Tru (model U)] [HU : Th0 (model U)] (K : Cod A A')
  (s1 : ∀ X, A.belongs X → A'.belongs X) (s2 : ∀ X, A'.belongs X → U.belongs X) (sm : Chains.Same 2 A U)
include s1 s2 sm

/-- The set with the number j, in U. -/
def toU (j : Num M) : Real (model U) := ⟨(K.C j).1, s2 _ (s1 _ (K.C j).2)⟩

omit sm in
theorem St_U (j : Num M) : dS (M := model U) (member · (toU K s1 s2 j)) = K.St j := (dS_ab U _).trans (dS_ab A _).symm

theorem an_U {G : Qs} (h : G.Ok) (i j q : Num M) : K.An G i j q ↔ Ask (model U) G (K.St j) (K.St i) q := by
  have k := ask_same (fun X hX => s2 X (s1 X hX)) sm h (K.C i) (K.C j) (toU K s1 s2 i) (toU K s1 s2 j) rfl rfl q
  rw [St_U, St_U] at k; exact k
omit sm in
theorem at_U {G : Qs} (h : G.Ok) (i j q : Num M) : K.At G i j q ↔
    G ⟨model U, TU, HU, toU K s1 s2 j⟩ (K.St i) (K.St j) (dF (M := model A) 7 (member · (K.C j))) (dF (M := model A) 8 (member · (K.C j))) (dP (M := model A) 10 (member · (K.C j))) q := by
  have k := qs_abs (fun X hX => s2 X (s1 X hX)) h (K.C i) (K.C j) (toU K s1 s2 i) (toU K s1 s2 j) rfl rfl q
  rw [St_U, St_U] at k
  have e7 : dF (M := model U) 7 (member · (toU K s1 s2 j)) = dF (M := model A) 7 (member · (K.C j)) := (dF_ab U 7 _).trans (dF_ab A 7 _).symm
  have e8 : dF (M := model U) 8 (member · (toU K s1 s2 j)) = dF (M := model A) 8 (member · (K.C j)) := (dF_ab U 8 _).trans (dF_ab A 8 _).symm
  have e10 : dP (M := model U) 10 (member · (toU K s1 s2 j)) = dP (M := model A) 10 (member · (K.C j)) := (dP_ab U 10 _).trans (dP_ab A 10 _).symm
  rw [e7, e8, e10] at k; exact k

omit sm s1 s2 TU HU TA' HA' in
/-- A model of the class over A, outside R, has a number, with certificates. -/
theorem in_ex [Tru (model A')] [Th0 (model A')] {b X R : Num M} {N : Sr (Num M)} (h : KlM (M := model A) (K.St b) X N) (hR : ∀ x, Ops.mem (α := Num (model A)) x R → ¬ N.E x) : ∃ j, K.In b X j R ∧ K.St j = N := by
  obtain ⟨a, c, e, md⟩ := h.mod.mda
  have C := md.c.2
  obtain ⟨Y, y1, y2, y3⟩ := code_ex h.mod.dN (f := fun i => if i = 2 then a else c) (p := fun _ => e) (fun i => by split_ifs <;> [exact C.da; exact C.db]) fun _ => C.de
  obtain ⟨j', hj⟩ := K.sur Y
  obtain rfl : K.C j' = Y := Th0.ext _ _ hj
  have f7 := y2 2 (by decide); have f8 := y2 3 (by decide); have p10 := y3 1 (by decide)
  simp only [Nat.reduceAdd, if_true, Nat.reduceEqDiff, if_false] at f7 f8 p10
  have y1 : K.St j' = N := y1
  subst y1
  exact ⟨j', K.in_iff.2 ⟨h, by rw [f7, f8, p10]; exact md, hR⟩, rfl⟩

omit s1 s2 sm TA HA TA' HA' TU HU K in
theorem pr_eq (A U : Family M) (x y : Num M) : Ops.pr (α := Num (model A)) x y = Ops.pr (α := Num (model U)) x y := (pr_ab A x y).trans (pr_ab U x y).symm
omit s1 s2 sm TA HA TA' HA' TU HU K in
theorem mem_eq (A U : Family M) (x y : Num M) : Ops.mem (α := Num (model A)) x y ↔ Ops.mem (α := Num (model U)) x y := (mem_ab A x y).trans (mem_ab U x y).symm
omit s1 s2 sm TA HA TA' HA' TU HU K in
theorem en_eq (A U : Family M) (x : Num M) : en (M := model A) x = en (M := model U) x := (en_ab A x).trans (en_ab U x).symm

/-- **One step**: over a coded state there is a chain in the sense of U; it is a set of A'. -/
theorem chm_ex {b X : Num M} (st : StM (M := model U) (K.St b) X) : ∃ c : Num M → Sr (Num M), ChM (M := model U) (K.St b) X c ∧ DnF (M := model A') c := by
  have k0 : KlM (M := model U) (K.St b) X (K.St b) := ⟨st.mod, SubM.self st.mod.gd.laws, fun h hh g hg l => st.rel h hh g hg l⟩
  -- questions over A and over U
  have kU : ∀ j, KlM (M := model A) (K.St b) X (K.St j) ↔ KlM (M := model U) (K.St b) X (K.St j) := fun j => by
    have k := an_U K s1 s2 sm q0 j b (Ops.pr (α := Num (model U)) X X)
    rw [ask0] at k
    refine Iff.trans ?_ k
    unfold Cod.An; rw [← pr_eq A U]; exact ask0.symm
  obtain ⟨o, ho⟩ := (mem_ex (M := model A)).1
  obtain ⟨j₀, hj, -⟩ := in_ex K (R := o) ((kU b).2 k0) fun x hx => absurd hx (ho x)
  obtain ⟨s, ds, inn, sp⟩ := K.seq (b := b) (X := X) (j₀ := j₀) st.mod.gd.lin (fun x hx => st.mod.gd.gE _ (st.good x ((mem_eq A U _ _).1 hx))) ⟨o, hj⟩
  have dpa := K.dt_pa; have dpb := K.dt_pb
  have dj : Dt₁ (M := model A') fun m => pa (s m) := by dn
  have kl : ∀ m : Num M, KlM (M := model U) (K.St b) X (K.St (pa (M := model A') (s m))) := fun m => (kU _).1 (K.in_iff.1 (inn m)).1
  have dc' : DnF (M := model A') fun m => K.St (pa (M := model A') (s m)) := K.dn_St.co dj
  have dc := DnF.up s2 dc'
  have hs : ∀ m : Num M, SubM (M := model U) (K.St (pa (M := model A') (s m))) (K.St (pa (M := model A') (s (succ (M := model A') m)))) := fun m => (at_U K s1 s2 qS _ _ _).1 (sp m).2.1
  refine ⟨fun m => K.St (pa (M := model A') (s m)), ⟨dc, ?_, kl, hs, ?_, ?_, ?_, ?_⟩, dc'⟩
  · -- the certificates
    have F7 := K.dt_dF 7; have F8 := K.dt_dF 8; have P10 := K.dn_dP 10
    have co : ∀ {F : Num (model A') → Num (model A') → Num (model A')}, Dt₂ (M := model A') F → Dt₂ (M := model A') fun m x => F (pa (s m)) x := by intro F h; dn
    have co' : ∀ {F : Num (model A') → Num (model A') → Prop}, Dn₂ (M := model A') F → Dn₂ (M := model A') fun m x => F (pa (s m)) x := by intro F h; dn
    exact ⟨_, _, _, Dn₃.up s2 (co F7), Dn₃.up s2 (co F8), Dn₂.up s2 (co' P10), fun m => ((at_U K s1 s2 qM _ _ _).1 (inn m).2.1).c.2⟩
  · -- the reserve is never used
    intro m₀
    obtain ⟨-, -, ⟨r, r1, r2⟩, -, -⟩ := sp m₀
    refine ⟨r, r1, ?_⟩
    have me := dn_mem (M := model A'); have lt' : Dn₂ (M := model A') Ops.lt := dn_below; have sc := dt_succ (M := model A')
    have mono : ∀ n : Num (model A'), Le (M := model A') (succ m₀) n → Ops.mem (α := Num (model A')) r (pb (s n)) := by
      have d : Dn₁ (M := model A') fun n => Le (M := model A') (succ m₀) n → Ops.mem r (pb (s n)) := by unfold Le; dn
      refine Dn₁.ind d ?_ fun n ih h => ?_
      · rintro (e | e)
        · rw [← e]; exact r2
        · exact absurd e (not_below_zero _)
      · rcases h with e | e
        · rw [← e]; exact r2
        · exact (sp n).2.2.2.1 r (ih ((below_succ.1 e).elim .inr .inl))
    rintro ⟨n, hn⟩
    obtain ⟨k, k1, k2⟩ := join (M := model U) n (succ (M := model U) m₀)
    have q := (chain_sub dc (fun m => (kl m).mod.gd) hs k1).sub _ hn
    exact (K.in_iff.1 (inn k)).2.2 r ((mem_eq A' A _ _).1 (mono k k2)) q
  · -- tasks to be realized
    intro m W D e tw pm N' k sb f
    have e' : en (M := model A') m = Ops.pr (α := Num (model A')) (Ops.pr (α := Num (model A')) W D) (zero (model A')) := by rw [en_eq A' U, pr_eq A' U W D, pr_eq A' U]; exact e
    have a := (sp m).2.2.2.2.1 W D e' (by rw [pr_eq A' U W D, pr_eq A' U]; exact (an_U K s1 s2 sm qR _ _ _).2 (ask1.2 ⟨N', k, sb, ⟨tw, pm⟩, f⟩))
    rw [pr_eq A' U W D, pr_eq A' U] at a
    exact (qR_iff.1 ((at_U K s1 s2 qR _ _ _).1 a)).2
  · -- illegal tasks
    intro m V₀ D e pm N' k sb e1 e2 e3
    have e' : en (M := model A') m = Ops.pr (α := Num (model A')) (Ops.pr (α := Num (model A')) V₀ D) (succ (zero (model A'))) := by rw [en_eq A' U, pr_eq A' U V₀ D, pr_eq A' U]; exact e
    have a := (sp m).2.2.2.2.2 V₀ D e' (by rw [pr_eq A' U]; exact (an_U K s1 s2 sm q2 _ _ _).2 (ask2.2 ⟨N', k, sb, pm, e1, e2, e3⟩))
    rw [pr_eq A' U] at a
    exact (ask3 (kl _)).1 ((an_U K s1 s2 sm q3 _ _ _).1 a)
  · -- the witnesses
    have I := K.qs qI.u qI.c; have p := dt_pr (M := model A'); have de := dt_en (M := model A')
    obtain ⟨f, df, hf⟩ := skol (M := model A') (R := fun m _ w => K.At QI (pa (s m)) w (Ops.pr X (pa (pa (en m))))) (by dn)
    have F7 := K.dt_dF 7; have F8 := K.dt_dF 8; have P10 := K.dn_dP 10
    let w : Num (model A') → Num (model A') := fun m => f m (zero (model A'))
    have dw : Dt₁ (M := model A') w := by
      have c : Dt (Cx.nil (model A')).more fun _ => zero (model A') := .const _ _
      exact Dt.fn₂ (C := (Cx.nil (model A')).more) df (.last _) c
    have co : ∀ {F : Num (model A') → Num (model A') → Num (model A')}, Dt₂ (M := model A') F → Dt₂ (M := model A') fun m x => F (w m) x := by intro F h; dn
    have co' : ∀ {F : Num (model A') → Num (model A') → Prop}, Dn₂ (M := model A') F → Dn₂ (M := model A') fun m x => F (w m) x := by intro F h; dn
    have G7 : Dt₂ (M := model U) _ := Dn₃.up s2 (co F7)
    have G8 : Dt₂ (M := model U) _ := Dn₃.up s2 (co F8)
    have two : ∀ {F G : Num (model U) → Num (model U) → Num (model U)}, Dt₂ (M := model U) F → Dt₂ (M := model U) G → ∃ B : Num (model U) → Num (model U) → Num (model U), Dt₂ (M := model U) B ∧
        (∀ m i, B m (Ops.pr (zero (model U)) i) = F m i) ∧ ∀ m i, B m (Ops.pr (succ (zero (model U))) i) = G m i := by
      intro F G hF hG
      classical
      have pa' : Dt₁ (M := model U) pa := dt_sf₁ _
      have pb' : Dt₁ (M := model U) pb := dt_sf₁ _
      refine ⟨fun m x => if pa x = zero (model U) then F m (pb x) else G m (pb x), ?_, fun m i => by simp only [pa_pr, pb_pr, if_true], fun m i => ?_⟩
      · refine Dn.congr (show Dn₃ (M := model U) fun m x y => (pa x = zero (model U) ∧ y = F m (pb x)) ∨ (¬ pa x = zero (model U) ∧ y = G m (pb x)) by dn) fun u => ?_
        show _ ↔ u.2 = if pa u.1.2 = zero (model U) then F u.1.1.2 (pb u.1.2) else G u.1.1.2 (pb u.1.2)
        split_ifs with q
        · exact ⟨fun h => h.elim And.right fun h => absurd q h.1, fun h => .inl ⟨q, h⟩⟩
        · exact ⟨fun h => h.elim (fun h => absurd h.1 q) And.right, fun h => .inr ⟨q, h⟩⟩
      · have z : ¬ succ (zero (model U)) = zero (model U) := fun e => by
          have k : below (zero (model U)) (succ (zero (model U))) := below_succ.2 (.inr rfl)
          rw [e] at k; exact not_below_zero _ k
        simp only [pa_pr, pb_pr, if_neg z]
    obtain ⟨B, dB, b1, b2⟩ := two G7 G8
    refine ⟨B, _, dB, Dn₂.up s2 (co' P10), fun m V₀ D e h => ?_⟩
    have e' : en (M := model A') m = Ops.pr (α := Num (model A')) (Ops.pr (α := Num (model A')) V₀ D) (zero (model A')) := by rw [en_eq A' U, pr_eq A' U V₀ D, pr_eq A' U]; exact e
    have ev : pa (pa (en (M := model A') m)) = V₀ := by rw [e', pa_pr, pa_pr]
    have a : K.An Q3 (pa (s m)) b (Ops.pr (α := Num (model A)) X V₀) := (an_U K s1 s2 sm q3 _ _ _).2 (by rw [pr_eq A U]; exact (ask3 (kl m)).2 h)
    obtain ⟨N', -, -, V, E, p, dV, dE, dp, g⟩ := a
    obtain ⟨Z⟩ := pt_ex' (model A)
    have g := (g Z).2
    have dN : DnS (M := model A) (K.St b) := (kU b).2 k0 |>.mod.dN
    obtain ⟨Y, y1, y2, y3⟩ := code_ex dN (f := fun i => if i = 2 then V else E) (p := fun _ => p) (fun i => by split_ifs <;> [exact dV; exact dE]) fun _ => dp
    obtain ⟨j', hj⟩ := K.sur Y
    obtain rfl : K.C j' = Y := Th0.ext _ _ hj
    have f7 := y2 2 (by decide); have f8 := y2 3 (by decide); have p10 := y3 1 (by decide)
    simp only [Nat.reduceAdd, if_true, Nat.reduceEqDiff, if_false] at f7 f8 p10
    have wt := hf m (zero (model A')) ⟨j', by
      rw [ev, pr_eq A' A]; unfold Cod.At; rw [f7, f8, p10]; exact g⟩
    rw [ev, pr_eq A' U] at wt
    have wt := (at_U K s1 s2 qI _ _ _).1 wt
    unfold QI at wt; rw [pb_pr] at wt
    simp only [b1, b2]
    exact wt
end chain
#print axioms an_U
#print axioms at_U
#print axioms Cod.dn_St
#print axioms Cod.dt_dF
#print axioms chm_ex
end QiOutside
