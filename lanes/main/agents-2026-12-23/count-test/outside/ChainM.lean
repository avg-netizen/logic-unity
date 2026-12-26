import AskM
import CountM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The chain of one step, as a set.** A ⊂ A' are coded models, NA codes A in A'. B, a set of A, codes the state. A state of the recursion is j = the number of a set of A that codes a model of the
class with its certificates, and a list R of numbers outside this model (the reserve). `stp_ex`: each state has a next one, by `KlM.next` in A; `Cod.seq`: the sequence is a set of A'. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds.RealSubmodel (Family model)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Cod
variable {M : Str} {A A' : Family M} [TA : Tru (model A)] [HA : Th0 (model A)] [TA' : Tru (model A')] [HA' : Th0 (model A')] (K : Cod A A')
include K

/-- The structure with the number j. -/
noncomputable def St (j : Num M) : Sr (Num (model A)) := dS (member · (K.C j))

/-- j is the number of a model of the class, with certificates, outside R. -/
def In (b X j R : Num (model A')) : Prop := K.An Q0 j b (Ops.pr X X) ∧ K.At QM j j (Ops.pr X X) ∧ ∀ x, Ops.mem x R → ¬ member (pair j (key 0 x)) K.NA

/-- The task t is treated in the step from j to j'. -/
def Tr (b X t j j' : Num (model A')) : Prop :=
  (∀ W D, t = Ops.pr (Ops.pr W D) (zero (model A')) → K.An QR j b (Ops.pr X (Ops.pr W D)) → K.At QR j j' (Ops.pr X (Ops.pr W D))) ∧
    ∀ V₀ D, t = Ops.pr (Ops.pr V₀ D) (succ (zero (model A'))) → K.An QL j b (Ops.pr X V₀) → K.An Q3 j' b (Ops.pr X V₀)

theorem prs (x y : Num M) : Ops.pr (α := Num (model A')) x y = Ops.pr (α := Num (model A)) x y := (pr_ab A' x y).trans (pr_ab A x y).symm
theorem mems (x y : Num M) : Ops.mem (α := Num (model A')) x y ↔ Ops.mem (α := Num (model A)) x y := (mem_ab A' x y).trans (mem_ab A x y).symm

theorem in_iff {b X j R : Num M} : K.In b X j R ↔ KlM (M := model A) (K.St b) X (K.St j) ∧ MdA (M := model A) (K.St j) (dF 7 (member · (K.C j))) (dF 8 (member · (K.C j))) (dP 10 (member · (K.C j))) ∧
    ∀ x, Ops.mem (α := Num (model A)) x R → ¬ (K.St j).E x := by
  refine and_congr ?_ (and_congr Iff.rfl (forall_congr' fun x => imp_congr (K.mems x R) (not_congr ?_)))
  · unfold An; rw [K.prs]; exact ask0
  · show member (pair (M := M) j (key (M := model A') 0 x)) K.NA.1 ↔ member (M := M) (key (M := model A) 0 x) (K.C j).1
    rw [K.hC, key_ab A', key_ab A]

/-- **Each state has a next one.** -/
theorem stp_ex {b X j R : Num M} (hB : LinS (α := Num (model A)) (K.St b)) (hX : ∀ x, Ops.mem (α := Num (model A)) x X → (K.St b).E x) (h : K.In b X j R) (t m : Num M) :
    ∃ j' R' : Num M, K.In b X j' R' ∧ K.At QB j j' (Ops.pr (α := Num (model A')) X X) ∧ (∃ r, below (M := model A') m r ∧ Ops.mem (α := Num (model A')) r R') ∧
      (∀ x, Ops.mem (α := Num (model A')) x R → Ops.mem (α := Num (model A')) x R') ∧ K.Tr b X t j j' := by
  obtain ⟨h1, h2, h3⟩ := K.in_iff.1 h
  obtain ⟨r, r1, r2⟩ := h1.mod.fre m
  let R' : Num (model A) := Sn R r
  have mR : ∀ x, Ops.mem (α := Num (model A)) x R' ↔ Ops.mem (α := Num (model A)) x R ∨ x = r := fun x => mem_Sn
  obtain ⟨N'', k1, k2, k3, k4, k5⟩ := h1.next hB hX R' (fun x hx => ((mR x).1 hx).elim (h3 x) fun e => e ▸ r2) t
  obtain ⟨a, c, e, md⟩ := k1.mod.mda
  have C := md.c.2
  obtain ⟨Y, y1, y2, y3⟩ := code_ex k1.mod.dN (f := fun i => if i = 2 then a else c) (p := fun _ => e) (fun i => by split_ifs <;> [exact C.da; exact C.db]) fun _ => C.de
  obtain ⟨j', hj⟩ := K.sur Y
  obtain rfl : K.C j' = Y := Th0.ext _ _ hj
  have f7 := y2 2 (by decide); have f8 := y2 3 (by decide); have p10 := y3 1 (by decide)
  simp only [Nat.reduceAdd, if_true, Nat.reduceEqDiff, if_false] at f7 f8 p10
  have y1 : K.St j' = N'' := y1
  subst y1
  refine ⟨j', R', K.in_iff.2 ⟨k1, by rw [f7, f8, p10]; exact md, k3⟩, k2, ⟨r, r1, (K.mems _ _).2 ((mR r).2 (.inr rfl))⟩, fun x hx => (K.mems _ _).2 ((mR x).2 (.inl ((K.mems _ _).1 hx))), ?_, ?_⟩
  · intro W D ht q
    unfold An at q; rw [K.prs, K.prs] at q
    obtain ⟨N', n1, n2, n3, n4⟩ := ask1.1 q
    unfold At; rw [K.prs, K.prs]
    exact qR_iff.2 ⟨n3, k4 W D (by rw [ht, K.prs, K.prs]; rfl) n3.1 n3.2 N' n1 n2 n4⟩
  · intro V₀ D ht q
    unfold An at q ⊢; rw [K.prs] at q ⊢
    obtain ⟨N', n1, n2, n3, n4, n5, n6⟩ := ask2.1 q
    exact (ask3 k1).2 (k5 V₀ D (by rw [ht, K.prs, K.prs]; rfl) n3 N' n1 n2 n4 n5 n6)

/-- The step as one relation of states. -/
def Sp (b X m σ σ' : Num (model A')) : Prop :=
  K.In b X (pa σ') (pb σ') ∧ K.At QB (pa σ) (pa σ') (Ops.pr X X) ∧ (∃ r, below m r ∧ Ops.mem r (pb σ')) ∧ (∀ x, Ops.mem x (pb σ) → Ops.mem x (pb σ')) ∧ K.Tr b X (en m) (pa σ) (pa σ')

theorem dn_in (b X : Num (model A')) : Dn₂ (M := model A') (K.In b X) := by
  have a1 := K.ask q0.u q0.c; have a2 := K.qs qM.u qM.c; have p := dt_pr (M := model A'); have q := K.dt_pair; have k := dt_key (M := model A') 0; have me := dn_mem (M := model A')
  show Dn₂ (M := model A') fun j R => K.In b X j R
  unfold In; dn
theorem dt_pa : Dt₁ (M := model A') pa := dt_sf₁ _
theorem dt_pb : Dt₁ (M := model A') pb := dt_sf₁ _
theorem dn_sp (b X : Num (model A')) : Dn₃ (M := model A') (K.Sp b X) := by
  have a0 := K.dn_in b X
  have a1 := K.ask qR.u qR.c; have a2 := K.qs qR.u qR.c; have a3 := K.ask q2.u q2.c; have a4 := K.ask q3.u q3.c; have a5 := K.qs qS.u qS.c
  have p := dt_pr (M := model A'); have me := dn_mem (M := model A'); have pa' := K.dt_pa; have pb' := K.dt_pb; have e := dt_en (M := model A')
  show Dn₃ (M := model A') fun m σ σ' => K.Sp b X m σ σ'
  unfold Sp Tr
  generalize K.In b X = I at a0 ⊢
  refine .and ?_ (.and ?_ (.and ?_ (.and ?_ ?_))) <;> dn

/-- **The sequence of states is a set of A'.** -/
theorem seq {b X j₀ : Num M} (hB : LinS (α := Num (model A)) (K.St b)) (hX : ∀ x, Ops.mem (α := Num (model A)) x X → (K.St b).E x)
    (h0 : ∃ R, K.In b X j₀ R) : ∃ s : Num (model A') → Num (model A'), Dt₁ (M := model A') s ∧ (∀ m, K.In b X (pa (s m)) (pb (s m))) ∧ ∀ m, K.Sp b X m (s m) (s (succ m)) := by
  obtain ⟨R₀, h0⟩ := h0
  obtain ⟨f, df, hf⟩ := skol (K.dn_sp b X)
  obtain ⟨s, ds, s0, s1⟩ := rec_ex df (Ops.pr (α := Num (model A')) j₀ R₀)
  have step : ∀ m : Num (model A'), K.In b X (pa (s m)) (pb (s m)) → K.Sp b X m (s m) (s (succ m)) := fun m hm => by
    rw [s1]
    refine hf m (s m) ?_
    obtain ⟨j', R', k1, k2, k3, k4, k5⟩ := K.stp_ex hB hX hm (en (M := model A') m) m
    refine ⟨Ops.pr (α := Num (model A')) j' R', ?_⟩
    unfold Sp; rw [pa_pr, pb_pr]; exact ⟨k1, k2, k3, k4, k5⟩
  have inv : ∀ m : Num (model A'), K.In b X (pa (s m)) (pb (s m)) := by
    have a0 := K.dn_in b X; have pa' := K.dt_pa; have pb' := K.dt_pb
    have d : Dn₁ (M := model A') fun m => K.In b X (pa (s m)) (pb (s m)) := by
      generalize K.In b X = I at a0 ⊢; dn
    refine Dn₁.ind (M := model A') d ?_ fun m hm => (step m hm).1
    rw [s0, pa_pr, pb_pr]; exact h0
  exact ⟨s, ds, inv, fun m => step m (inv m)⟩

#print axioms stp_ex
#print axioms seq
end Cod
end QiOutside
