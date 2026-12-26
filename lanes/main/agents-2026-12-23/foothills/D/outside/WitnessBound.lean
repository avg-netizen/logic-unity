import OnNat

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**A bound for a witness that nobody can name.** R e is a computable family of relations on ℕ, for all numbers e. If `theory n` (with true arithmetic) proves "for some e, R e is
well-founded", then R e is well-founded for a true e, with ranks below an ordinal smaller than `pto n` (`witness`). Nothing is assumed on the R e: no linear order, no comparison
between different e, and no e for which the theory proves the statement.

Proof: a node is a finite list that gives, for each e, the beginning of a descending sequence of R e. The nodes are ordered lexicographically, longer lists first (`KB`).
A set of nodes without least element gives descending sequences for all e at once (`no_min`, in each model of ACA₀); and if the rank of R e is at least κ for each e, then so is
that of the empty node (`rank_ge`). -/
namespace QiOutside.Witness

open QiOutside Ordinal
open LogicUnity.OrderThree (Ord)
open LogicUnity.Strength (HasType)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory pto)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ### 1. The nodes -/
def KB (s t : ℕ) : Prop := ∃ i, (∀ j, j < i → gt s j = gt t j) ∧ i < ln s ∧ (i = ln t ∨ (i < ln t ∧ gt s i < gt t i))
/-- A node: entry ⟨e, i⟩ is the point i of the sequence for e. -/
def Lg (R : ℕ → ℕ → ℕ → Prop) (s : ℕ) : Prop := ∀ e i, Nat.pair e (i + 1) < ln s → R e (gt s (Nat.pair e (i + 1))) (gt s (Nat.pair e i))
def O (R : ℕ → ℕ → ℕ → Prop) (s t : ℕ) : Prop := Lg R s ∧ Lg R t ∧ KB s t

theorem kb_tri (s t : ℕ) : KB s t ∨ s = t ∨ KB t s := by
  classical
  by_cases ex : ∃ i, i = ln s ∨ i = ln t ∨ gt s i ≠ gt t i
  swap
  · push Not at ex; exact absurd rfl (ex (ln s)).1
  have h1 := Nat.find_spec ex
  have h2 : ∀ j < Nat.find ex, ¬ j = ln s ∧ ¬ j = ln t ∧ gt s j = gt t j := fun j hj => by
    have := Nat.find_min ex hj; push Not at this; exact this
  generalize Nat.find ex = i at h1 h2
  have c1 : i ≤ ln s := by by_contra h; exact (h2 (ln s) (by omega)).1 rfl
  have c2 : i ≤ ln t := by by_contra h; exact (h2 (ln t) (by omega)).2.1 rfl
  by_cases e1 : i = ln s
  · by_cases e2 : i = ln t
    · exact .inr (.inl (gt_ext s t (by omega) fun j hj => (h2 j (by omega)).2.2))
    · exact .inr (.inr ⟨i, fun j hj => (h2 j hj).2.2.symm, by omega, .inl e1⟩)
  · by_cases e2 : i = ln t
    · exact .inl ⟨i, fun j hj => (h2 j hj).2.2, by omega, .inl e2⟩
    · rcases lt_trichotomy (gt s i) (gt t i) with h | h | h
      · exact .inl ⟨i, fun j hj => (h2 j hj).2.2, by omega, .inr ⟨by omega, h⟩⟩
      · exact absurd h (by tauto)
      · exact .inr (.inr ⟨i, fun j hj => (h2 j hj).2.2.symm, by omega, .inr ⟨by omega, h⟩⟩)
theorem kb_irr (s : ℕ) : ¬ KB s s := by rintro ⟨i, -, h1, h2 | h2⟩ <;> omega
theorem kb_tr (s t u : ℕ) (h : KB s t) (g : KB t u) : KB s u := by
  obtain ⟨i, a1, a2, a3⟩ := h; obtain ⟨k, b1, b2, b3⟩ := g
  rcases lt_trichotomy i k with l | rfl | l
  · refine ⟨i, fun j hj => (a1 j hj).trans (b1 j (hj.trans l)), a2, ?_⟩
    rw [← b1 i l]; rcases a3 with a3 | a3
    · omega
    · exact .inr ⟨by omega, a3.2⟩
  · refine ⟨i, fun j hj => (a1 j hj).trans (b1 j hj), a2, ?_⟩
    omega
  · refine ⟨k, fun j hj => (a1 j (hj.trans l)).trans (b1 j hj), by omega, ?_⟩
    rw [a1 k l]; exact b3
theorem kb_long (a b m : ℕ) (h : KB a b) (g : ∀ j, j < m → j < ln a ∧ j < ln b ∧ gt a j = gt b j) : m < ln a := by
  obtain ⟨i, h1, h2, h3⟩ := h
  by_contra c
  have := g i (by omega); omega
theorem kb_next (a b m : ℕ) (h : KB a b) (g : ∀ j, j < m → j < ln a ∧ j < ln b ∧ gt a j = gt b j) (hb : m < ln b) : gt a m = gt b m ∨ gt a m < gt b m := by
  obtain ⟨i, h1, h2, h3⟩ := h
  have : ¬ i < m := fun c => by have := g i c; omega
  rcases (not_lt.1 this).eq_or_lt with rfl | l
  · omega
  · exact .inl (h1 m l)

/-! ### 2. In a model of ACA₀ -/
section model
variable {M : Str} [T : Tru M] [Th0 M] {R : ℕ → ℕ → ℕ → Prop}

/-- `KB` in M. -/
def KM (s t : Num M) : Prop := ∃ i, (∀ j, below j i → Gt s j = Gt t j) ∧ below i (Ln s) ∧ (i = Ln t ∨ (below i (Ln t) ∧ below (Gt s i) (Gt t i)))
/-- The pair of two numbers of M. -/
noncomputable abbrev Pr (a b : Num M) : Num M := sf₂ M Nat.pair a b
def LgM (R : ℕ → ℕ → ℕ → Prop) (s : Num M) : Prop := ∀ e i : Num M, below (Pr e (succ i)) (Ln s) → sr₃ M R e (Gt s (Pr e (succ i))) (Gt s (Pr e i))

theorem o_read [hR : Ari₃ R] [hO : Ari₂ (O R)] : ∀ s t : Num M, sr₂ M (O R) s t ↔ LgM R s ∧ LgM R t ∧ KM s t := by
  unfold LgM KM; transfer (fun s t => Iff.rfl : ∀ s t : ℕ, O R s t ↔ _)
theorem km_tri : ∀ s t : Num M, KM s t ∨ s = t ∨ KM t s := by unfold KM; transfer kb_tri
theorem km_tr : ∀ s t u : Num M, KM s t → KM t u → KM s u := by unfold KM; transfer kb_tr
theorem km_long : ∀ a b m : Num M, KM a b → (∀ j, below j m → below j (Ln a) ∧ below j (Ln b) ∧ Gt a j = Gt b j) → below m (Ln a) := by unfold KM; transfer kb_long
theorem km_next : ∀ a b m : Num M, KM a b → (∀ j, below j m → below j (Ln a) ∧ below j (Ln b) ∧ Gt a j = Gt b j) → below m (Ln b) →
    Gt a m = Gt b m ∨ below (Gt a m) (Gt b m) := by unfold KM; transfer kb_next

/-- **A set of nodes without least element gives a descending sequence for each e.** -/
theorem no_min [hR : Ari₃ R] {Q : Real M} {x₀ : Num M} (h0 : member x₀ Q) (h : ∀ x, member x Q → ∃ y, member y Q ∧ LgM R y ∧ LgM R x ∧ KM y x) (e : Num M) :
    ∃ Z : Real M, (∃ x, member x Z) ∧ ∀ x, member x Z → ∃ y, sr₃ M R e y x ∧ member y Z := by
  have dKM : Dn₂ (M := M) KM := by unfold KM; dn
  have P : ∀ m : Num M, ∃ q, member q Q ∧ ∀ q', member q' Q → (q' = q ∨ KM q' q) → ∀ j, below j m → below j (Ln q') ∧ Gt q' j = Gt q j := by
    refine Dn₁.ind (by dn) ⟨x₀, h0, fun _ _ _ j hj => (not_below_zero j hj).elim⟩ ?_
    rintro m ⟨q, hq, H⟩
    obtain ⟨q₁, h1, -, -, k1⟩ := h q hq
    have le1 : ∀ q', (q' = q₁ ∨ KM q' q₁) → KM q' q := fun q' c => c.elim (fun c => c ▸ k1) fun c => km_tr _ _ _ c k1
    have ag : ∀ q', member q' Q → (q' = q₁ ∨ KM q' q₁) → ∀ j, below j m → below j (Ln q') ∧ below j (Ln q) ∧ Gt q' j = Gt q j := fun q' hq' c j hj =>
      ⟨(H q' hq' (.inr (le1 q' c)) j hj).1, (H q hq (.inl rfl) j hj).1, (H q' hq' (.inr (le1 q' c)) j hj).2⟩
    have lo : ∀ q', member q' Q → (q' = q₁ ∨ KM q' q₁) → below m (Ln q') := fun q' hq' c => km_long _ _ _ (le1 q' c) (ag q' hq' c)
    obtain ⟨v, ⟨q₂, h2, c2, rfl⟩, mn⟩ := Dn₁.least (R := fun v => ∃ q', member q' Q ∧ (q' = q₁ ∨ KM q' q₁) ∧ Gt q' m = v) (by dn) ⟨_, q₁, h1, .inl rfl, rfl⟩
    refine ⟨q₂, h2, fun q' hq' c j hj => ?_⟩
    have c' : q' = q₁ ∨ KM q' q₁ := by
      rcases c with rfl | c
      · exact c2
      · exact .inr (c2.elim (fun e => e ▸ c) fun c2 => km_tr _ _ _ c c2)
    rcases below_succ.1 hj with hj | rfl
    · exact ⟨(ag q' hq' c' j hj).1, (ag q' hq' c' j hj).2.2.trans (ag q₂ h2 c2 j hj).2.2.symm⟩
    · refine ⟨lo q' hq' c', ?_⟩
      rcases c with rfl | c
      · rfl
      · refine (km_next _ _ _ c (fun i hi => ⟨(ag q' hq' c' i hi).1, (ag q₂ h2 c2 i hi).1, (ag q' hq' c' i hi).2.2.trans (ag q₂ h2 c2 i hi).2.2.symm⟩) (lo q₂ h2 c2)).resolve_right
          fun l => mn _ l ⟨q', hq', c', rfl⟩
  let St : Num M → Num M → Prop := fun j v => ∃ q, member q Q ∧ ∀ q', member q' Q → (q' = q ∨ KM q' q) → below j (Ln q') ∧ Gt q' j = v
  have dSt : Dn₂ St := by show Dn₂ fun j v => ∃ q, member q Q ∧ ∀ q', member q' Q → (q' = q ∨ KM q' q) → below j (Ln q') ∧ Gt q' j = v; dn
  have ex : ∀ j, ∃ v, St j v := fun j => by
    obtain ⟨q, hq, H⟩ := P (succ j); exact ⟨Gt q j, q, hq, fun q' hq' c => H q' hq' c j (below_succ.2 (.inr rfl))⟩
  obtain ⟨Z, hZ⟩ := Dn₁.set (M := M) (R := fun x => ∃ i, St (Pr e i) x) (by dn)
  refine ⟨Z, ?_, fun x hx => ?_⟩
  · obtain ⟨v, hv⟩ := ex (Pr e (zero M)); exact ⟨v, (hZ v).2 ⟨_, hv⟩⟩
  · obtain ⟨i, qa, ha, Ha⟩ := (hZ x).1 hx
    obtain ⟨y, qb, hb, Hb⟩ := ex (Pr e (succ i))
    refine ⟨y, ?_, (hZ y).2 ⟨_, qb, hb, Hb⟩⟩
    obtain ⟨q, hq, a, b⟩ : ∃ q, member q Q ∧ (q = qa ∨ KM q qa) ∧ (q = qb ∨ KM q qb) := by
      rcases km_tri qa qb with c | c | c
      · exact ⟨qa, ha, .inl rfl, .inr c⟩
      · exact ⟨qa, ha, .inl rfl, .inl c⟩
      · exact ⟨qb, hb, .inr c, .inl rfl⟩
    obtain ⟨_, -, -, l, -⟩ := h q hq
    have := l e i (Hb q hq b).1
    rwa [(Hb q hq b).2, (Ha q hq a).2] at this
end model

/-! ### 3. Ranks, in the real world -/
/-- The rank of x for r is at least α, or x is not accessible. -/
def G (r : ℕ → ℕ → Prop) (α : Ord) (x : ℕ) : Prop := ∀ β, (h : β < α) → ∃ y, r y x ∧ G r β y
termination_by α
decreasing_by exact h

theorem G_mono {r : ℕ → ℕ → Prop} {α β : Ord} {x : ℕ} (h : β ≤ α) (g : G r α x) : G r β x := by
  rw [G] at g ⊢; exact fun γ hγ => g γ (hγ.trans_le h)
theorem acc_of {r : ℕ → ℕ → Prop} (β : Ord) : ∀ x, ¬ G r β x → ∃ h : Acc r x, h.rank < β := by
  induction β using WellFoundedLT.induction with
  | _ β ih =>
    intro x h
    rw [G] at h; push Not at h
    obtain ⟨γ, hγ, k⟩ := h
    have a : Acc r x := ⟨x, fun y hy => (ih γ hγ y (k y hy)).1⟩
    refine ⟨a, lt_of_le_of_lt ?_ hγ⟩
    rw [Acc.rank_eq]
    exact Ordinal.iSup_le fun y => Order.succ_le_of_lt (ih γ hγ y.1 (k y.1 y.2)).2

theorem lg_sn {R : ℕ → ℕ → ℕ → Prop} {s y : ℕ} (hs : Lg R s) (h : ∀ e i, ln s = Nat.pair e (i + 1) → R e y (gt s (Nat.pair e i))) : Lg R (sn s y) := by
  intro e i hi
  rw [ln_sn] at hi
  have l : Nat.pair e i < Nat.pair e (i + 1) := Nat.pair_lt_pair_right e (Nat.lt_succ_self i)
  rw [gt_sn s y (Nat.pair e i) (by omega)]
  rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with c | c
  · rw [c, gt_sn_last]; exact h e i c.symm
  · rw [gt_sn _ _ _ c]; exact hs e i c
theorem kb_sn (s y : ℕ) : KB (sn s y) s := ⟨ln s, fun j hj => gt_sn s y j hj, by rw [ln_sn]; omega, .inl rfl⟩

/-- **The rank of a node is at least the minimum of the ranks that are left.** -/
theorem rank_ge {R : ℕ → ℕ → ℕ → Prop} {κ : Ord} (hA : ∀ e, ∀ β < κ, ∃ x, G (R e) β x) {τ : ℕ → Ord} (hτ : ∀ s t, O R s t → τ s < τ t) (α : Ord) :
    ∀ s, α ≤ κ → Lg R s → (∀ e i, Nat.pair e i < ln s → ¬ Nat.pair e (i + 1) < ln s → G (R e) α (gt s (Nat.pair e i))) → α ≤ τ s := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro s hα hs hl
    refine le_of_forall_lt fun β hβ => ?_
    obtain ⟨e, k, hp⟩ : ∃ e k, ln s = Nat.pair e k := ⟨_, _, (Nat.pair_unpair _).symm⟩
    obtain ⟨y, hy, hr⟩ : ∃ y, G (R e) β y ∧ ∀ i, k = i + 1 → R e y (gt s (Nat.pair e i)) := by
      cases k with
      | zero => obtain ⟨y, hy⟩ := hA e β (hβ.trans_le hα); exact ⟨y, hy, fun i h => by omega⟩
      | succ i =>
        have := hl e i (by rw [hp]; exact Nat.pair_lt_pair_right e (Nat.lt_succ_self i)) (by omega)
        rw [G] at this
        obtain ⟨y, h1, h2⟩ := this β hβ
        exact ⟨y, h2, fun j hj => by obtain rfl : i = j := by omega
                                     exact h1⟩
    have hs' : Lg R (sn s y) := lg_sn hs fun e' i h => by
      obtain ⟨e1, h1⟩ := Nat.pair_eq_pair.1 (hp.symm.trans h); subst e1; exact hr i h1
    refine lt_of_le_of_lt (ih β hβ (sn s y) (hβ.le.trans hα) hs' fun e' i h1 h2 => ?_) (hτ _ _ ⟨hs', hs, kb_sn s y⟩)
    rw [ln_sn] at h1 h2
    rcases (Nat.lt_succ_iff.1 h1).eq_or_lt with c | c
    · obtain ⟨rfl, -⟩ := Nat.pair_eq_pair.1 (c.trans hp)
      rw [c, gt_sn_last]; exact hy
    · rw [gt_sn _ _ _ c]; exact G_mono hβ.le (hl e' i c (by omega))

/-! ### 4. The nodes are computable -/
theorem comp_all {α : Type*} [Primcodable α] {p : α → ℕ → Prop} (hp : ComputablePred fun q : α × ℕ => p q.1 q.2) {f : α → ℕ} (hf : Computable f) :
    ComputablePred fun a => ∀ i, i < f a → p a i := by
  obtain ⟨χ, hχ, e⟩ := ComputablePred.computable_iff.1 hp
  have e : ∀ a i, p a i ↔ χ (a, i) = true := fun a i => iff_of_eq (congrFun e (a, i))
  refine ComputablePred.computable_iff.2 ⟨fun a => Nat.rec true (fun i b => b && χ (a, i)) (f a), Computable.nat_rec hf (Computable.const true)
    (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd) (hχ.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂, funext fun a => propext ?_⟩
  show (∀ i, i < f a → p a i) ↔ (Nat.rec true (fun i b => b && χ (a, i)) (f a) : Bool) = true
  generalize f a = n
  induction n with
  | zero => simp
  | succ n ih =>
    show _ ↔ ((Nat.rec true (fun i b => b && χ (a, i)) n : Bool) && χ (a, n)) = true
    rw [Bool.and_eq_true, ← ih, ← e]
    exact ⟨fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩, fun ⟨h1, h2⟩ i hi => (Nat.lt_succ_iff.1 hi).eq_or_lt.elim (fun c => c ▸ h2) (h1 i)⟩

theorem gt_comp : Computable₂ gt := Primrec.to_comp ((Primrec.list_getD 0).comp (L_prim.comp Primrec.fst) Primrec.snd)
theorem ln_comp : Computable ln := (Primrec.list_length.comp L_prim).to_comp
theorem eq_comp {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : ComputablePred fun a => f a = g a :=
  comp_comp (p := fun q : ℕ × ℕ => q.1 = q.2) (PrimrecPred.computablePred Primrec.eq) (hf.pair hg)
theorem lt_comp {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : ComputablePred fun a => f a < g a :=
  comp_comp (p := fun q : ℕ × ℕ => q.1 < q.2) (PrimrecPred.computablePred Primrec.nat_lt) (hf.pair hg)

theorem kb_comp : ComputablePred fun p : ℕ × ℕ => KB p.1 p.2 := by
  have s : Computable fun q : (ℕ × ℕ) × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have t : Computable fun q : (ℕ × ℕ) × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have i : Computable fun q : (ℕ × ℕ) × ℕ => q.2 := Computable.snd
  have in1 : ComputablePred fun q : (ℕ × ℕ) × ℕ => ∀ j, j < q.2 → gt q.1.1 j = gt q.1.2 j :=
    comp_all (p := fun (q : (ℕ × ℕ) × ℕ) j => gt q.1.1 j = gt q.1.2 j) (eq_comp (gt_comp.comp (s.comp .fst) .snd) (gt_comp.comp (t.comp .fst) .snd)) i
  have body := comp_and in1 (comp_or (eq_comp i (ln_comp.comp t)) (comp_and (lt_comp i (ln_comp.comp t)) (lt_comp (gt_comp.comp s i) (gt_comp.comp t i))))
  refine (comp_all (p := fun (q : ℕ × ℕ) i => ¬ ((∀ j, j < i → gt q.1 j = gt q.2 j) ∧ (i = ln q.2 ∨ (i < ln q.2 ∧ gt q.1 i < gt q.2 i)))) body.not (ln_comp.comp Computable.fst)).not.of_eq fun p => ?_
  unfold KB; push Not
  exact ⟨fun ⟨i, a, b, c⟩ => ⟨i, b, a, c⟩, fun ⟨i, a, b, c⟩ => ⟨i, b, a, c⟩⟩

theorem lg_comp {R : ℕ → ℕ → ℕ → Prop} (hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2) : ComputablePred (Lg R) := by
  have s : Computable fun q : ℕ × ℕ => q.1 := Computable.fst
  have u : Computable fun q : ℕ × ℕ => (Nat.unpair q.2).1 := (Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd
  have v : Computable fun q : ℕ × ℕ => (Nat.unpair q.2).2 := (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd
  have w : Computable fun q : ℕ × ℕ => Nat.pair (Nat.unpair q.2).1 ((Nat.unpair q.2).2 - 1) := (Primrec₂.natPair).to_comp.comp u (Primrec.pred.to_comp.comp v)
  refine (comp_all (p := fun (s : ℕ) q => (Nat.unpair q).2 = 0 ∨ R (Nat.unpair q).1 (gt s q) (gt s (Nat.pair (Nat.unpair q).1 ((Nat.unpair q).2 - 1))))
    (comp_or (eq_comp v (Computable.const 0)) (comp_comp hR (f := fun q : ℕ × ℕ => ((Nat.unpair q.2).1, gt q.1 q.2, gt q.1 (Nat.pair (Nat.unpair q.2).1 ((Nat.unpair q.2).2 - 1))))
      (u.pair ((gt_comp.comp s Computable.snd).pair (gt_comp.comp s w))))) ln_comp).of_eq fun s => ?_
  constructor
  · intro h e i hi
    simpa using h _ hi
  · intro h q hq
    rcases e : (Nat.unpair q).2 with _ | i
    · exact .inl rfl
    · have := h (Nat.unpair q).1 i
      rw [← e, Nat.pair_unpair] at this
      right; simpa [e] using this hq

/-! ### 5. The theorem -/
/-- **The bound for a witness.** -/
theorem witness {n : ℕ} {R : ℕ → ℕ → ℕ → Prop} (hR : ComputablePred fun p : ℕ × ℕ × ℕ => R p.1 p.2.1 p.2.2)
    (H : ∀ M : Str, Theory.Models M (theory n) → Tru M → ∃ e : Num M, ∀ Q : Real M, (∃ x, member x Q) → ∃ x, member x Q ∧ ∀ y, sr₃ M R e y x → ¬ member y Q) :
    ∃ e, ∃ β < pto n, ∀ x, ∃ h : Acc (R e) x, h.rank < β := by
  haveI aR : Ari₃ R := ari₃ hR
  have cO : ComputablePred fun p : ℕ × ℕ => O R p.1 p.2 := comp_and (comp_comp (lg_comp hR) Computable.fst) (comp_and (comp_comp (lg_comp hR) Computable.snd) kb_comp)
  haveI aO : Ari₂ (O R) := ari₂ cO
  obtain ⟨p, hp⟩ := aO.out
  obtain ⟨φ, h1, h2⟩ := Df.formula (Φ := fun M P w => p.holds (M := M) P w) ⟨_, fun _ _ _ => Iff.rfl⟩
  have rd : ∀ (M : Str) [Tru M] (x y : Num M), Rel M φ x y ↔ sr₂ M (O R) x y := fun M T x y => (h2 M x y).trans (sr_iff (M := M) hp ![x, y])
  have rN : ∀ x y : ℕ, Rel fullModel φ x y ↔ O R x y := fun x y => (h2 fullModel x y).trans (hp _)
  -- the nodes are well-founded in each model
  have mins : ∀ M : Str, Theory.Models M (theory n) → Tru M → Mins M φ := fun M hM hT => by
    haveI : Th0 M := Th0.of hM
    rintro Q ⟨x₀, h0⟩
    by_contra c
    push Not at c
    obtain ⟨e, he⟩ := H M hM hT
    obtain ⟨Z, z1, z2⟩ := no_min (R := R) h0 (fun x hx => by
      obtain ⟨y, hy, hq⟩ := c x hx
      obtain ⟨a, b, k⟩ := (o_read y x).1 ((rd M y x).1 hy)
      exact ⟨y, hq, a, b, k⟩) e
    obtain ⟨x, hx, h⟩ := he Z z1
    obtain ⟨y, hy, hz⟩ := z2 x hx
    exact h y hy hz
  obtain ⟨g, a, b, h⟩ := guard_of_true (n := n) (s := sentence φ) fun M hM hT => (mins_read φ M).2 (mins M hM hT)
  have wf : WellFounded (O R) := ⟨fun x => by
    have := (mins_full φ).1 (mins fullModel (fun s v => fullModel_models s (BMSBounds.theory_sub_z2 n v)) tru_full) x
    rwa [show Rel fullModel φ = O R from funext fun x => funext fun y => propext (rN x y)] at this⟩
  -- the order of the nodes
  let r : {s // Lg R s} → {s // Lg R s} → Prop := fun s t => O R s.1 t.1
  haveI : IsWellOrder _ r := { wf := InvImage.wf Subtype.val wf, trichotomous := fun s t h1 h2 => Subtype.ext (((kb_tri s.1 t.1).resolve_left fun h => h1 ⟨s.2, t.2, h⟩).resolve_right fun h => h2 ⟨t.2, s.2, h⟩) }
  have lt : type r < pto n := by
    refine order_lt_pto (A := Lg R) (lt := O R) (lg_comp hR) cO (fun x y h => ⟨h.1, h.2.1⟩) (fun x h => kb_irr x h.2.2) (fun x y z h g => ⟨h.1, g.2.1, kb_tr _ _ _ h.2.2 g.2.2⟩)
      (fun x y hx hy => (kb_tri x y).imp (fun h => ⟨hx, hy, h⟩) (Or.imp_right fun h => ⟨hy, hx, h⟩)) (φ := BMSBounds.guardFormula g φ) ⟨BMSBounds.arithmetic_subst _ _ a, h1⟩
      (fun x y => (BMSBounds.guard_read (M := fullModel) g φ x y).trans ((and_iff_right b).trans (rN x y))) (BMSBounds.guardedProof g φ h) (LogicUnity.Strength.hasType_type r)
  by_contra no
  push Not at no
  have hA : ∀ e, ∀ β < pto n, ∃ x, G (R e) β x := fun e β hβ => by
    by_contra c
    push Not at c
    obtain ⟨x, hx⟩ := no e β hβ
    obtain ⟨h, l⟩ := acc_of β x (c x)
    exact (hx h).not_gt l
  classical
  let τ : ℕ → Ord := fun s => if h : Lg R s then typein r ⟨s, h⟩ else 0
  have hτ : ∀ s t, O R s t → τ s < τ t := fun s t h => by
    simp only [τ, dif_pos h.1, dif_pos h.2.1]; exact (typein_lt_typein r).2 h
  obtain ⟨c, hc⟩ := ln_nil
  have lc : Lg R c := fun e i h => by omega
  have := rank_ge hA hτ (pto n) c le_rfl lc fun e i h => by omega
  simp only [τ, dif_pos lc] at this
  exact (this.trans_lt (typein_lt_type r _)).not_gt lt

#print axioms no_min
#print axioms rank_ge
#print axioms witness
end QiOutside.Witness
