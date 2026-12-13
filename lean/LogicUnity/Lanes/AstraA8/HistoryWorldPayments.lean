import LogicUnity.Lanes.AstraA8.HistorySparseFullWorld

/-! Exact sequential payment at arbitrary saved-world depth and with
any number of new addresses. No assumption that one cut alone covers
all of a caller's external images. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {Accept : Pat→Prop} {Γ : List ℕ} {P W : Pat} {i : ℕ}

theorem Real.restrictRight (u : Real Accept Γ W) (v : Valid W) (st : Stable W) (sub : P <+: W)
    (len : 2 ≤ P.length) (save : ∀ x∈Γ, x≤P.length) : Real Accept Γ P := by
  induction Γ generalizing P W with
  | nil =>
    refine ⟨len,?_⟩
    rcases sub.length_le.eq_or_lt with e|lt
    · have same := sub.eq_of_length_le e.ge
      rw [same]; exact u.base.2
    have prior := RawStablePrefixAccess.complete_proper_prefix_strict v st
      ((ranked_iff_acc v).mpr u.base.2) len lt
    have eq : W.take P.length=P := (List.prefix_iff_eq_take.mp sub).symm
    rw [eq] at prior
    exact acc_transGen_iff.mp ((acc_transGen_iff.mpr u.base.2).inv prior)
  | cons i Γ ih =>
    obtain ⟨r,low,hi,past,more⟩ := pushed.mp u
    have here : i≤P.length := save i (by simp)
    refine pushed.mpr ⟨ih r v st sub len (fun x hx => save x (List.mem_cons_of_mem _ hx)),
      low,here,?_,?_⟩
    · have e : P.take (i-1)=W.take (i-1) := by
        obtain ⟨T,rfl⟩ := sub
        exact (List.take_append_of_le_length (by omega)).symm
      rwa [e]
    · apply more.pre
      obtain ⟨T,rfl⟩ := sub
      rw [List.drop_append_of_le_length (by omega)]
      exact List.prefix_append ..

theorem Real.saveAbove (u : Real Accept Γ W) (v : Valid W) (st : Stable W) (lo : 3 ≤ i) (hi : i≤W.length)
    (old : ∀ x∈Γ, x < i) :
    Real Accept (i::Γ) W ↔ Block Accept Γ i (W.drop (i-1)) := by
  constructor
  · exact fun r => (pushed.mp r).2.2.2.2
  intro b
  have past := u.restrictRight v st (List.take_prefix (i-1) W)
    (by rw [List.length_take];omega)
    (by intro x hx; have := old x hx; rw [List.length_take];omega)
  exact pushed.mpr ⟨u,lo,hi,past,b⟩

/-- Each certificate is checked over the old family and the addresses
that precede this one in the plan. -/
def Plan (Accept : Pat→Prop) (W : Pat) (Γ : List ℕ) : List ℕ→Prop
  | [] => True
  | i::T => Block Accept Γ i (Suffix W i) ∧ Plan Accept W (i::Γ) T

theorem Real.plan_iff (u : Real Accept Γ W) (v : Valid W) (st : Stable W)
    {T : List ℕ} (order : T.Pairwise (·<·))
    (bounds : ∀ i∈T,3 ≤ i ∧ i≤W.length ∧ ∀ j∈Γ,j < i) :
    Plan Accept W Γ T ↔ Real Accept (T.reverse++Γ) W := by
  induction T generalizing Γ with
  | nil => simpa [Plan] using u
  | cons i T ih =>
    obtain ⟨all,pair⟩ := List.pairwise_cons.mp order
    obtain ⟨lo,hi,old⟩ := bounds i (by simp)
    have step : Real Accept (i::Γ) W ↔ Block Accept Γ i (Suffix W i) :=
      u.saveAbove v st lo hi old
    have past (x : ℕ) (mx : x∈T) : 3≤x ∧ x≤W.length ∧ ∀ j∈i::Γ,j<x := by
      obtain ⟨a,b,c⟩ := bounds x (List.mem_cons_of_mem _ mx)
      refine ⟨a,b,?_⟩
      intro j mj
      rcases List.mem_cons.mp mj with rfl|m
      · exact all _ mx
      exact c _ m
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    constructor
    · rintro ⟨pay,rest⟩
      exact (ih (step.mpr pay) pair past).mp rest
    intro paid
    have behind : ∀ V : List ℕ, Real Accept (V++i::Γ) W → Real Accept (i::Γ) W := by
      intro V
      induction V with
      | nil => exact id
      | cons a V ind =>
        intro x
        exact ind x.tail
    have u' := behind _ paid
    exact ⟨step.mp u',(ih u' pair past).mpr paid⟩

#print axioms Real.restrictRight
#print axioms Real.plan_iff
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
