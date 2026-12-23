import LogicUnity.CrossRepo.RoadCrossRootMainMeasOtPow
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinDef

/-!
# The order of the names of the calculus with order, sums and marks

`Nor X`: the normal names over a linear order X, with the comparison `ltG nlt` of `MeasSumComp`. Neither θ nor a measure occurs in the definition: a name is a finite list of terms, a term
is a seed or "no seed" with a finite nonincreasing list of numbers.

* `Nor.iso`: **`Nor X` is ω^((⊥ + X) ×ₗ ω^ℕ)**, with the order `Pw` of nonincreasing lists. On codes the map changes only the brackets.
* `Nor.iter`: **for all θ and all linear orders X the points of the iterate along X are `Nor X`**, as an order. `cmp_nor`, `nor_iff`: the comparison and the normal form are those of `MeasSumComp`.
  `fin_iter`: the points of the level `fin` are these points.
* `type_nor`: **for a well-order X the order type is ω^(ω^ω·(1 + type X))**; `type_nor_zero`: ω^(ω^ω) without seeds. `type_nor_nat`: ω^(ω^(ω+1)) for X = ℕ.
* `One X`: the names of the calculus with order alone; `one_iter`: they are the points without parameters of its iterate; `type_one`: ω^ω·(1 + type X).
* `wf_iff`: for every linear order X: `Nor X` is a well-order iff X is.
* `fix_iff`: the order type of `Nor X` is that of X iff type X is an epsilon number. `nor_lt_eps`: below an epsilon number it stays below.
-/

namespace LogicUnity.CrossRepo.MainMeasOt
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm Dec norm norm_of_dec norm_dec nf nf_iff nlt ltL ltL_nil_right ltL_nil_cons ltL_cons)
open LogicUnity.CrossRepo.MainMeasSum (Tm Down ltG ltG_nil ltG_nil_cons ltG_cons cmp nrm nrm_iff nrm_idem cmp_iff pt pt_eq_iff all_named plus sm)

set_option autoImplicit false

universe u v w

variable {X : Type v} [LinearOrder X]

/-! ### Terms -/

theorem ltL_lex : ∀ l l' : List ℕ, ltL l l' = true ↔ l < l'
  | l, [] => by rw [ltL_nil_right]; exact iff_of_false Bool.false_ne_true (List.not_lt_nil _)
  | [], _ :: _ => iff_of_true (ltL_nil_cons _ _) (List.nil_lt_cons _ _)
  | a :: l, b :: l' => by rw [ltL_cons, lex_cons, ltL_lex l l']

/-- A term as an element of (⊥ + X) ×ₗ ω^ℕ; on codes it is the identity. -/
def brk (t : Nm X) : WithBot X ×ₗ List ℕ := toLex (t.1, t.2)

omit [LinearOrder X] in
theorem brk_inj : Function.Injective (brk : Nm X → WithBot X ×ₗ List ℕ) := fun _ _ e => e

/-- The comparison of terms in normal form is lexicographic. -/
theorem nlt_brk {t t' : Nm X} (h : Dec t.2) (h' : Dec t'.2) : nlt t t' = true ↔ brk t < brk t' := by
  obtain ⟨o, l⟩ := t
  obtain ⟨o', l'⟩ := t'
  have e : norm l = l := norm_of_dec h
  have e' : norm l' = l' := norm_of_dec h'
  refine Iff.trans ?_ Prod.Lex.toLex_lt_toLex.symm
  rcases o with _ | i <;> rcases o' with _ | j
  · change ltL (norm l) (norm l') = true ↔ _
    rw [e, e', ltL_lex]
    exact ⟨fun k => .inr ⟨rfl, k⟩, fun k => k.elim (fun k => absurd k (lt_irrefl (⊥ : WithBot X))) And.right⟩
  · exact iff_of_true rfl (.inl (WithBot.bot_lt_coe j))
  · refine iff_of_false (by simp [nlt]) ?_
    rintro (k | k)
    · exact absurd k (not_lt_bot (a := (i : WithBot X)))
    · exact Option.some_ne_none i k.1
  · simp only [nlt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e, e', ltL_lex]
    exact or_congr WithBot.coe_lt_coe.symm (and_congr WithBot.coe_inj.symm Iff.rfl)

/-! ### Names -/

/-- **Normal**: the exponents of each term do not increase, and the terms do not increase. -/
def Norm (L : Tm X) : Prop := (∀ t ∈ L, Dec t.2) ∧ Down nlt L

/-- This is the normal form of `MeasSumComp`. -/
theorem nor_iff (L : Tm X) : Norm L ↔ nrm L = L := by
  rw [nrm_iff]
  exact and_congr_left fun _ => forall_congr' fun t => forall_congr' fun _ => (nf_iff t).symm

/-- **N(X)**: the normal names over X. -/
def Nor (X : Type v) [LinearOrder X] : Type v := {L : Tm X // Norm L}

/-- The name as an element of ω^((⊥ + X) ×ₗ List ℕ). -/
def Nor.br (L : Nor X) : List (WithBot X ×ₗ List ℕ) := L.1.map brk

theorem br_inj : Function.Injective (Nor.br : Nor X → _) := fun _ _ e => Subtype.ext (List.map_injective_iff.mpr brk_inj e)

instance : LinearOrder (Nor X) := LinearOrder.lift' Nor.br br_inj

/-- The comparison of normal lists is lexicographic. -/
theorem ltG_brk : ∀ {L L' : Tm X}, (∀ t ∈ L, Dec t.2) → (∀ t ∈ L', Dec t.2) → (ltG nlt L L' = true ↔ L.map brk < L'.map brk)
  | L, [], _, _ => by rw [ltG_nil]; exact iff_of_false Bool.false_ne_true (List.not_lt_nil _)
  | [], _ :: _, _, _ => iff_of_true (ltG_nil_cons _ _ _) (List.nil_lt_cons _ _)
  | a :: L, b :: L', h, h' => by
    have ha := h a List.mem_cons_self
    have hb := h' b List.mem_cons_self
    rw [ltG_cons, List.map_cons, List.map_cons, lex_cons, ← ltG_brk (fun t ht => h t (List.mem_cons_of_mem _ ht)) fun t ht => h' t (List.mem_cons_of_mem _ ht),
      nlt_brk ha hb, ← Bool.not_eq_true, ← Bool.not_eq_true, nlt_brk ha hb, nlt_brk hb ha, not_lt, not_lt, ← and_assoc]
    exact or_congr Iff.rfl (and_congr ⟨fun k => le_antisymm k.2 k.1, fun k => ⟨k.ge, k.le⟩⟩ Iff.rfl)

/-- **The order of N(X) is the computed comparison.** -/
theorem nor_lt (L L' : Nor X) : L < L' ↔ ltG nlt L.1 L'.1 = true := (ltG_brk L.2.1 L'.2.1).symm

theorem cmp_nor (L L' : Nor X) : L < L' ↔ MainMeasSum.cmp L.1 L'.1 = true := by
  rw [nor_lt, MainMeasSum.cmp, (nor_iff _).mp L.2, (nor_iff _).mp L'.2]

/-! ### The brackets -/

/-- The exponents: (⊥ + X) ×ₗ ω^ℕ. -/
abbrev Exp (X : Type v) [LinearOrder X] : Type v := WithBot X ×ₗ Pw ℕ

/-- An exponent as a term. -/
def trm (p : Exp X) : Nm X := ((ofLex p).1, (ofLex p).2.1)

theorem brk_trm {p q : Exp X} : brk (trm p) < brk (trm q) ↔ p < q :=
  Prod.Lex.toLex_lt_toLex.trans (Prod.Lex.lt_iff (x := p) (y := q)).symm

theorem brk_mono : StrictMono fun p : Exp X => brk (trm p) := fun _ _ h => brk_trm.mpr h

theorem trm_norm {M : List (Exp X)} (h : M.Pairwise (· ≥ ·)) : Norm (M.map trm) := by
  refine ⟨fun t ht => ?_, List.pairwise_map.mpr (h.imp fun {p q} l => ?_)⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp ht
    exact (ofLex p).2.2
  · rw [← Bool.not_eq_true, nlt_brk (ofLex p).2.2 (ofLex q).2.2, brk_trm]
    exact not_lt.mpr l

theorem trm_onto : ∀ L : Tm X, (∀ t ∈ L, Dec t.2) → ∃ M : List (Exp X), M.map trm = L
  | [], _ => ⟨[], rfl⟩
  | t :: L, h => by
    obtain ⟨M, e⟩ := trm_onto L fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact ⟨toLex (t.1, ⟨t.2, h t List.mem_cons_self⟩) :: M, by rw [List.map_cons, e]; rfl⟩

theorem trm_lt (M M' : List (Exp X)) : (M.map trm).map brk < (M'.map trm).map brk ↔ M < M' := by
  rw [List.map_map, List.map_map]; exact map_lt brk_mono

/-- **N(X) is ω^((⊥ + X) ×ₗ ω^ℕ)**, for every linear order X. -/
noncomputable def Nor.iso : Pw (Exp X) ≃o Nor X :=
  StrictMono.orderIsoOfSurjective (fun M => ⟨M.1.map trm, trm_norm M.2⟩) (fun M M' h => (trm_lt M.1 M'.1).mpr h) fun L => by
    obtain ⟨M, e⟩ := trm_onto L.1 L.2.1
    refine ⟨⟨M, List.Pairwise.imp_of_mem (fun {p q} _ _ l => ?_) (List.pairwise_map.mp (e ▸ L.2.2 : Down nlt (M.map trm)))⟩, Subtype.ext e⟩
    rw [← Bool.not_eq_true, nlt_brk (ofLex p).2.2 (ofLex q).2.2, brk_trm] at l
    exact not_lt.mp l

/-! ### The iterates -/

section Iter
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **The points of the iterate along X are N(X)**, for every θ and every linear order X. -/
noncomputable def Nor.iter : Nor X ≃o (plus r h).Iter X :=
  StrictMono.orderIsoOfSurjective (fun L => pt r h L.1) (fun L L' l => (cmp_iff r h _ _).mp ((cmp_nor L L').mp l)) fun p => by
    obtain ⟨L, rfl⟩ := all_named r h p
    exact ⟨⟨nrm L, (nor_iff _).mpr (nrm_idem L)⟩, (pt_eq_iff r h _ _).mpr (nrm_idem L)⟩

theorem Nor.iter_apply (L : Nor X) : Nor.iter r h L = pt r h L.1 := rfl
end Iter

/-- The points of the level `fin` are the names. -/
noncomputable def fin_iter (w : MainBench.Iterate.{u, v}) : Nor w.I ≃o MainBench.fin.Pt w := Nor.iter w.reg w.unc

/-- **Different θ give the same order**, by the map that keeps the names. -/
noncomputable def iter_same {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') : (plus r h).Iter X ≃o (plus r' h').Iter X :=
  (Nor.iter r h).symm.trans (Nor.iter r' h')

/-! ### Order types -/

/-- The value of an exponent, from values of the seeds. -/
noncomputable def expo (φ : X → Ordinal.{w}) (p : Exp X) : Ordinal.{w} := ω ^ (ω : Ordinal.{w}) * place φ (ofLex p).1 + sm (fun n : ℕ => (n : Ordinal.{w})) (ofLex p).2.1

theorem onto_exp {φ : X → Ordinal.{w}} {β : Ordinal.{w}} (H : Onto φ β) : Onto (expo φ) (ω ^ (ω : Ordinal.{w}) * (1 + β)) := H.bot.prod onto_nat.pw

theorem onto_nor {φ : X → Ordinal.{w}} {β : Ordinal.{w}} (H : Onto φ β) :
    Onto (fun L : Nor X => sm (expo φ) (Nor.iso.symm L).1) (ω ^ (ω ^ (ω : Ordinal.{w}) * (1 + β))) :=
  ⟨fun _ _ l => (onto_exp H).pw.1 (Nor.iso.symm.strictMono l), fun δ => ((onto_exp H).pw.2 δ).trans ⟨fun ⟨M, e⟩ => ⟨Nor.iso M, by simpa using e⟩, fun ⟨L, e⟩ => ⟨_, e⟩⟩⟩

instance (X : Type u) [LinearOrder X] [WellFoundedLT X] : WellFoundedLT (Nor X) := (onto_nor (onto_type X)).wf

/-- **The order type of N(X)** for a well-order X. -/
theorem type_nor (X : Type u) [LinearOrder X] [WellFoundedLT X] : typeLT (Nor X) = ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + typeLT X)) := (onto_nor (onto_type X)).type

/-- The same for the iterates. -/
theorem type_iter {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (X : Type u) [LinearOrder X] [WellFoundedLT X] :
    typeLT ((plus.{u} r h).Iter X) = Ordinal.lift.{u+1} (ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + typeLT X))) := by
  rw [← type_nor X, ← Ordinal.lift_id'.{u, u+1} (typeLT ((plus.{u} r h).Iter X))]
  exact (Ordinal.lift_type_eq.{u, u+1, 0}.mpr ⟨(Nor.iter (X := X) r h).toRelIsoLT⟩).symm

/-- Without seeds. -/
theorem type_nor_zero (X : Type u) [LinearOrder X] [IsEmpty X] [WellFoundedLT X] : typeLT (Nor X) = ω ^ ω ^ (ω : Ordinal.{u}) := by
  rw [type_nor, type_eq_zero_of_empty, add_zero, mul_one]

theorem type_nor_nat : typeLT (Nor ℕ) = ω ^ ω ^ (ω + 1 : Ordinal.{0}) := by
  rw [type_nor, type_nat_lt, one_add_omega0, ← Order.succ_eq_add_one, opow_succ]

/-! ### Order alone -/

/-- The normal names of the calculus with order alone: a seed or 0, plus an ordinal below ω^ω. -/
abbrev One (X : Type v) [LinearOrder X] : Type v := Exp X

/-- **They are the points without parameters of the iterates of the order structure.** -/
noncomputable def one_iter {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) : One X ≃o {p : (order r h).Iter X // MainMeasCalc.Free r h p} :=
  StrictMono.orderIsoOfSurjective (fun p => ⟨MainMeasCalc.pt r h (MainMeasCalc.ev h (trm p)), (MainMeasCalc.named_iff_free r h _).mp ⟨_, rfl⟩⟩)
    (fun p q l => (MainMeasCalc.nlt_iff r h _ _).mp ((nlt_brk (ofLex p).2.2 (ofLex q).2.2).mpr (brk_trm.mpr l))) fun ⟨p, hp⟩ => by
    obtain ⟨t, rfl⟩ := (MainMeasCalc.named_iff_free r h p).mpr hp
    exact ⟨toLex (t.1, ⟨norm t.2, norm_dec _⟩), Subtype.ext ((MainMeasCalc.pt_eq_iff r h _ _).mpr (MainMeasCalc.nf_idem t))⟩

instance (X : Type u) [LinearOrder X] [WellFoundedLT X] : WellFoundedLT (One X) := (onto_exp (onto_type X)).wf

theorem type_one (X : Type u) [LinearOrder X] [WellFoundedLT X] : typeLT (One X) = ω ^ (ω : Ordinal.{u}) * (1 + typeLT X) := (onto_exp (onto_type X)).type

/-! ### Which X -/

/-- The seeds in N(X). -/
def seed : X ↪o Nor X := OrderEmbedding.ofStrictMono
  (fun i => ⟨[(some i, [])], fun t ht => by rw [List.mem_singleton.mp ht]; exact List.Pairwise.nil, List.pairwise_singleton _ _⟩)
  fun i j l => lex_cons.mpr (.inl (Prod.Lex.toLex_lt_toLex.mpr (.inl (WithBot.coe_lt_coe.mpr l))))

/-- **For every linear order X: N(X) is a well-order iff X is one.** -/
theorem wf_iff (X : Type u) [LinearOrder X] : WellFoundedLT (Nor X) ↔ WellFoundedLT X :=
  ⟨fun _ => (seed (X := X)).strictMono.wellFoundedLT, fun _ => inferInstance⟩

/-! ### Fixed points -/

/-- α ↦ type of N(α). -/
noncomputable def nu (α : Ordinal.{u}) : Ordinal.{u} := ω ^ (ω ^ (ω : Ordinal.{u}) * (1 + α))

theorem le_nu (α : Ordinal.{u}) : ω ^ α ≤ nu α :=
  opow_le_opow_right omega0_pos (le_add_self.trans (le_mul_of_one_le_left (zero_le) (Order.one_le_iff_ne_zero.mpr (opow_ne_zero _ omega0_ne_zero))))

/-- **Below an epsilon number N stays below.** -/
theorem nor_lt_eps {ε α : Ordinal.{u}} (e : ω ^ ε = ε) (l : α < ε) : nu α < ε := by
  have o1 : ω ^ (1 : Ordinal.{u}) ≤ ω ^ ε := opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.mpr fun z => by rw [z] at l; exact not_lt_zero l)
  rw [opow_one, e] at o1
  have up {x : Ordinal.{u}} (h : x < ε) : ω ^ x < ε := by rw [← e]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr h
  have w : ω < ε := by
    have : (1 : Ordinal.{u}) < ε := one_lt_omega0.trans_le o1
    simpa using up this
  have pa : IsPrincipal (· + ·) ε := by rw [← e]; exact isPrincipal_add_omega0_opow ε
  have pm : IsPrincipal (· * ·) ε := by
    have := isPrincipal_mul_omega0_opow_opow ε
    rwa [e, e] at this
  exact up (pm (up w) (pa (one_lt_omega0.trans w) l))

/-- **The type of N(X) is that of X exactly at the epsilon numbers.** -/
theorem fix_iff (α : Ordinal.{u}) : nu α = α ↔ ω ^ α = α := by
  constructor
  · intro e
    exact le_antisymm ((le_nu α).trans e.le) (right_le_opow α one_lt_omega0)
  · intro e
    refine le_antisymm ?_ ((right_le_opow α one_lt_omega0).trans (le_nu α))
    have lim : Order.IsSuccLimit α := by
      rw [← e]
      exact isSuccLimit_opow_left isSuccLimit_omega0 fun z => by rw [z, opow_zero] at e; exact one_ne_zero e
    have n : 1 + α = α := by
      refine one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)
    have o : ω ^ (ω : Ordinal.{u}) * α ≤ α := (Ordinal.mul_le_iff_of_isSuccLimit lim).mpr fun b hb => by
      have := nor_lt_eps e hb
      refine le_trans ?_ this.le
      exact (mul_le_mul_right (le_add_self : b ≤ 1 + b) _).trans (right_le_opow _ one_lt_omega0)
    rw [nu, n]
    exact (opow_le_opow_right omega0_pos o).trans e.le

end LogicUnity.CrossRepo.MainMeasOt
