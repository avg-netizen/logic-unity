import WitnessBound

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The bound for a witness, with a side condition.** C e and S e are two computable families of relations. If `theory n` (with true arithmetic) proves "for some e, C e and S e are
well-founded", then this holds for a true e, with ranks below an ordinal smaller than `pto n`. Each Π¹₁ condition on e has the form "C e is well-founded" (Kleene's normal form,
not used here), so the bound holds for each Π¹₁ set of well-founded relations. -/
namespace QiOutside.Witness

open QiOutside Ordinal
open LogicUnity.OrderThree (Ord)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open LaverZ2.Search (add mul)
open BMSBounds (theory pto)

set_option linter.unusedSectionVars false

/-- C on the even numbers, S on the odd ones. -/
def Sum (C S : ℕ → ℕ → ℕ → Prop) (e x y : ℕ) : Prop := (x % 2 = 0 ∧ y % 2 = 0 ∧ C e (x / 2) (y / 2)) ∨ (x % 2 = 1 ∧ y % 2 = 1 ∧ S e (x / 2) (y / 2))

theorem sum_ex (C S : ℕ → ℕ → ℕ → Prop) (e x y : ℕ) : Sum C S e x y ↔ ∃ u v, (x = u + u ∧ y = v + v ∧ C e u v) ∨ (x = u + u + 1 ∧ y = v + v + 1 ∧ S e u v) := by
  constructor
  · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · exact ⟨_, _, .inl ⟨by omega, by omega, c⟩⟩
    · exact ⟨_, _, .inr ⟨by omega, by omega, c⟩⟩
  · rintro ⟨u, v, ⟨rfl, rfl, c⟩ | ⟨rfl, rfl, c⟩⟩
    · refine .inl ⟨by omega, by omega, ?_⟩
      rwa [show (u + u) / 2 = u by omega, show (v + v) / 2 = v by omega]
    · refine .inr ⟨by omega, by omega, ?_⟩
      rwa [show (u + u + 1) / 2 = u by omega, show (v + v + 1) / 2 = v by omega]

theorem sum_comp {C S : ℕ → ℕ → ℕ → Prop} (hC : ComputablePred fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hS : ComputablePred fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2) :
    ComputablePred fun p : ℕ × ℕ × ℕ => Sum C S p.1 p.2.1 p.2.2 := by
  have x : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have y : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have md : ∀ {f : ℕ × ℕ × ℕ → ℕ}, Primrec f → Computable fun p => f p % 2 := fun h => (Primrec.nat_mod.comp h (Primrec.const 2)).to_comp
  have half : Computable fun p : ℕ × ℕ × ℕ => (p.1, p.2.1 / 2, p.2.2 / 2) :=
    (Primrec.fst.pair ((Primrec.nat_div.comp x (Primrec.const 2)).pair (Primrec.nat_div.comp y (Primrec.const 2)))).to_comp
  exact comp_or (comp_and (eq_comp (md x) (Computable.const 0)) (comp_and (eq_comp (md y) (Computable.const 0)) (comp_comp hC half)))
    (comp_and (eq_comp (md x) (Computable.const 1)) (comp_and (eq_comp (md y) (Computable.const 1)) (comp_comp hS half)))

/-- Each non-empty set of M has a minimal element. -/
def MinsR (M : Str) (r : Num M → Num M → Prop) : Prop := ∀ Q : Real M, (∃ x, member x Q) → ∃ x, member x Q ∧ ∀ y, r y x → ¬ member y Q

section model
variable {M : Str} [T : Tru M] [Th0 M] {C S : ℕ → ℕ → ℕ → Prop}
theorem sum_read [Ari₃ C] [Ari₃ S] [Ari₃ (Sum C S)] : ∀ e x y : Num M, sr₃ M (Sum C S) e x y ↔
    ∃ u v, (x = add u u ∧ y = add v v ∧ sr₃ M C e u v) ∨ (x = succ (add u u) ∧ y = succ (add v v) ∧ sr₃ M S e u v) := by transfer (sum_ex C S)
theorem par_ex : ∀ x : Num M, ∃ u, x = add u u ∨ x = succ (add u u) := by transfer (fun x => ⟨x / 2, by omega⟩ : ∀ x : ℕ, ∃ u, x = u + u ∨ x = u + u + 1)
theorem par_inj : ∀ u v : Num M, add u u = add v v → u = v := by transfer (fun u v h => by omega : ∀ u v : ℕ, u + u = v + v → u = v)
theorem par_ne : ∀ u v : Num M, ¬ add u u = succ (add v v) := by transfer (fun u v h => by omega : ∀ u v : ℕ, ¬ u + u = v + v + 1)

theorem sum_mins [Ari₃ C] [Ari₃ S] [Ari₃ (Sum C S)] {e : Num M} (h1 : MinsR M (sr₃ M C e)) (h2 : MinsR M (sr₃ M S e)) : MinsR M (sr₃ M (Sum C S) e) := by
  rintro Q ⟨x, hx⟩
  have dA : Dt₁ (M := M) fun u => add u u := ((Qt.last (Cx.nil M)).add (Qt.last _)).dn
  obtain ⟨Z1, z1⟩ := Dn₁.set (M := M) (R := fun u => ∃ x, x = add u u ∧ member x Q) (Dn.ex (Dn.and (Dn.eq (Dt.last _) (Dt.fn₁ dA (Dt.last _).wk)) (Dn.mem Q (Dt.last _))))
  obtain ⟨Z2, z2⟩ := Dn₁.set (M := M) (R := fun u => ∃ x, x = succ (add u u) ∧ member x Q) (Dn.ex (Dn.and (Dn.eq (Dt.last _) (Dt.fn₁ dt_succ (Dt.fn₁ dA (Dt.last _).wk))) (Dn.mem Q (Dt.last _))))
  obtain ⟨u, rfl | rfl⟩ := par_ex x
  · obtain ⟨w, hw, m⟩ := h1 Z1 ⟨u, (z1 u).2 ⟨_, rfl, hx⟩⟩
    obtain ⟨_, rfl, hq⟩ := (z1 w).1 hw
    refine ⟨_, hq, fun y hy hy' => ?_⟩
    obtain ⟨a, b, ⟨rfl, e2, c⟩ | ⟨-, e2, -⟩⟩ := (sum_read _ _ _).1 hy
    · obtain rfl := par_inj _ _ e2; exact m a c ((z1 a).2 ⟨_, rfl, hy'⟩)
    · exact par_ne _ _ e2
  · obtain ⟨w, hw, m⟩ := h2 Z2 ⟨u, (z2 u).2 ⟨_, rfl, hx⟩⟩
    obtain ⟨_, rfl, hq⟩ := (z2 w).1 hw
    refine ⟨_, hq, fun y hy hy' => ?_⟩
    obtain ⟨a, b, ⟨-, e2, -⟩ | ⟨rfl, e2, c⟩⟩ := (sum_read _ _ _).1 hy
    · exact par_ne _ _ e2.symm
    · obtain rfl := par_inj _ _ (succ_inj e2); exact m a c ((z2 a).2 ⟨_, rfl, hy'⟩)
end model

/-- **A bound for a witness with a side condition.** -/
theorem witness_side {n : ℕ} {C S : ℕ → ℕ → ℕ → Prop} (hC : ComputablePred fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hS : ComputablePred fun p : ℕ × ℕ × ℕ => S p.1 p.2.1 p.2.2)
    (H : ∀ M : Str, Theory.Models M (theory n) → Tru M → ∃ e : Num M, MinsR M (sr₃ M C e) ∧ MinsR M (sr₃ M S e)) :
    ∃ e, WellFounded (C e) ∧ ∃ β < pto n, ∀ x, ∃ h : Acc (S e) x, h.rank < β := by
  haveI : Ari₃ C := ari₃ hC
  haveI : Ari₃ S := ari₃ hS
  haveI : Ari₃ (Sum C S) := ari₃ (sum_comp hC hS)
  obtain ⟨e, β, hβ, h⟩ := witness (sum_comp hC hS) fun M hM hT => by
    haveI : Th0 M := Th0.of hM
    obtain ⟨e, h1, h2⟩ := H M hM hT
    exact ⟨e, sum_mins h1 h2⟩
  have key : ∀ (r r' : ℕ → ℕ → Prop) (f : ℕ → ℕ), (∀ u v, r u v → r' (f u) (f v)) → ∀ y, ∀ h : Acc r' y, ∀ x, y = f x → ∃ g : Acc r x, g.rank ≤ h.rank := by
    intro r r' f hf y h
    induction h with
    | intro y hy ih =>
      rintro x rfl
      have k : ∀ u, ∀ hu : r u x, ∃ g : Acc r u, g.rank ≤ (hy (f u) (hf _ _ hu)).rank := fun u hu => ih _ (hf _ _ hu) u rfl
      refine ⟨⟨x, fun u hu => (k u hu).1⟩, ?_⟩
      rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun u => Order.succ_le_of_lt ?_
      obtain ⟨g, l⟩ := k u.1 u.2
      exact l.trans_lt (Acc.rank_lt_of_rel (Acc.intro _ hy) (hf _ _ u.2))
  refine ⟨e, ⟨fun x => ?_⟩, β, hβ, fun x => ?_⟩
  · obtain ⟨a, -⟩ := h (x + x)
    exact (key (C e) (Sum C S e) (fun u => u + u) (fun u v c => (sum_ex _ _ _ _ _).2 ⟨u, v, .inl ⟨rfl, rfl, c⟩⟩) _ a x rfl).1
  · obtain ⟨a, l⟩ := h (x + x + 1)
    obtain ⟨g, l'⟩ := key (S e) (Sum C S e) (fun u => u + u + 1) (fun u v c => (sum_ex _ _ _ _ _).2 ⟨u, v, .inr ⟨rfl, rfl, c⟩⟩) _ a x rfl
    exact ⟨g, l'.trans_lt l⟩

#print axioms witness_side
end QiOutside.Witness
