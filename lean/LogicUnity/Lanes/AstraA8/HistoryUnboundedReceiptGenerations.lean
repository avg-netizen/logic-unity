import LogicUnity.Lanes.AstraA8.HistoryUnboundedDemandBirth

/-! The born-frontier reduction has an ordered history:
under full payments no earlier generation of receipts
is lost, and every later Fresh demand is born beyond
their entire reindexed suffix of saved names. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ Θ : List ℕ}

/-- Preserve the literal newest-first list order;
additional saves may appear only at the newer end. -/
def ReceiptSuffix (Γ Δ : List ℕ) : Prop :=
  ∃ g E, Carries Γ g ∧ Δ=E++Γ.map g

theorem ReceiptSuffix.refl (Γ : List ℕ) : ReceiptSuffix Γ Γ := by
  exact ⟨id,[],fun _ _ _ _ h=>h,by simp⟩

theorem ReceiptSuffix.trans (a : ReceiptSuffix Γ Δ) (b : ReceiptSuffix Δ Θ) :
    ReceiptSuffix Γ Θ := by
  obtain ⟨f,E,carry₁,e⟩ := a
  obtain ⟨g,F,carry₂,d⟩ := b
  have sub : Carries (Γ.map f) g := by
    intro x mx y my h
    rw [e] at carry₂
    exact carry₂ _ (List.mem_append_right _ mx) _ (List.mem_append_right _ my) h
  refine ⟨g∘f,F++E.map g,carry₁.comp sub,?_⟩
  rw [d,e,List.map_append,List.map_map,List.append_assoc]

theorem Demand.FullStep.paid_suffix {a b : Demand} (h : FullStep a b) :
    ReceiptSuffix (Paid b.saves b.row b.ctx.length) a.saves := by
  obtain ⟨g,_,_,carry,eq,_⟩ := h
  exact ⟨g,[],carry,by simpa using eq⟩

theorem Demand.FullStep.old_suffix {a b : Demand} (h : FullStep a b) :
    ReceiptSuffix b.saves a.saves := by
  apply ReceiptSuffix.trans (Δ:=Paid b.saves b.row b.ctx.length) _ h.paid_suffix
  exact ⟨id,(Due b.saves b.row b.ctx.length).reverse,fun _ _ _ _ e=>e,by simp [Paid]⟩

def FullUniformPayment : Prop :=
  ∀ d : Demand, Worlds.Plan Tape d.ctx d.saves (Due d.saves d.row d.ctx.length)

noncomputable def Demand.fullIterate (all : FullUniformPayment) (d : Demand) : ℕ→Demand
  | 0 => d
  | n+1 => Classical.choose (fullStep_of_plan (fullIterate all d n) (all (fullIterate all d n)))

theorem Demand.fullIterate_step (all : FullUniformPayment) (d : Demand) (k : ℕ) :
    FullStep (fullIterate all d (k+1)) (fullIterate all d k) := by
  exact Classical.choose_spec (fullStep_of_plan (fullIterate all d k) (all (fullIterate all d k)))

theorem Demand.fullIterate_growth (all : FullUniformPayment) (d : Demand) (k : ℕ) :
    d.saves.length+k≤(fullIterate all d k).saves.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have more := (fullIterate_step all d k).grows
    omega

/-- The actual old slots of every earlier generation
remain, unchanged in their order, as the oldest
suffix of every later family. -/
theorem Demand.fullIterate_keeps_all_earlier (all : FullUniformPayment) (d : Demand)
    {i j : ℕ} (h : i≤j) :
    ReceiptSuffix (fullIterate all d i).saves (fullIterate all d j).saves := by
  induction j generalizing i with
  | zero =>
    have eq : i=0 := by omega
    subst i
    exact ReceiptSuffix.refl _
  | succ j ih =>
    by_cases e : i=j+1
    · subst i
      exact ReceiptSuffix.refl _
    exact (ih (by omega)).trans (fullIterate_step all d j).old_suffix

/-- A demand on the next full step is beyond the
carried names of every earlier generation, even if
all intervening receiving archives were replaced. -/
theorem Demand.fullIterate_birth_after_all_earlier
    (all : FullUniformPayment) (d : Demand) {i j : ℕ} (h : i≤j) :
    let A := fullIterate all d i
    let B := fullIterate all d (j+1)
    ∃ g E s x, Carries A.saves g ∧ B.saves=E++A.saves.map g ∧
      DemandCut B.saves B.ctx B.row x ∧ 3≤s ∧ s≤x ∧
      ∀ a∈A.saves,g a<s := by
  intro A B
  have last := fullIterate_step all d j
  have total := (fullIterate_keeps_all_earlier all d h).trans last.old_suffix
  obtain ⟨g,E,carry,eq⟩ := total
  obtain ⟨k,s,x,_,_,top,lo,hi,before⟩ := last
  exact ⟨g,E,s,x,carry,eq,top,lo,hi,
    fun a m=>before _ (eq.symm ▸ List.mem_append_right _ (List.mem_map_of_mem m))⟩

/-- Exact remaining dichotomy at arbitrary width:
either some full payment plan fails, or there is a
genuinely escalating chain of sparse *tests* whose old
receipts survive. This explicitly does not assert a
single raw E/M run. -/
theorem failure_full_payment_alternatives
    (fail : ¬∀ P, Valid P → Clean P → Ranked P) :
    (∃ d : Demand, ¬Worlds.Plan Tape d.ctx d.saves (Due d.saves d.row d.ctx.length)) ∨
    (∃ (h : ℕ→Demand), (∀ n, Demand.FullStep (h (n+1)) (h n)) ∧
      (∀ n,(h 0).saves.length+n≤(h n).saves.length) ∧
      ∀ {i j}, i≤j → ReceiptSuffix (h i).saves (h j).saves) := by
  by_cases all : FullUniformPayment
  · obtain ⟨d⟩ := failure_has_demand fail
    exact .inr ⟨Demand.fullIterate all d,Demand.fullIterate_step all d,
      Demand.fullIterate_growth all d,fun h=>Demand.fullIterate_keeps_all_earlier all d h⟩
  unfold FullUniformPayment at all
  push Not at all
  exact .inl all

#print axioms ReceiptSuffix.trans
#print axioms Demand.fullIterate_birth_after_all_earlier
#print axioms failure_full_payment_alternatives

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
