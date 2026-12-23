import CoitGameClosed
import LogicUnity.CrossRepo.RoadCrossRootMainCoitWeak

/-!
# Answers in the filter game from a normal ideal

A normal ideal on Ω is given by its dual filter N (`NormalFilter`). `Pos N` are the positive sets, ordered by inclusion up to N. The
filter of a positive set S is N ⊓ 𝓟 S, the sets that contain S up to N.

* `NormalFilter.answers`: if `Pos N` is distributive for |Ω| many open dense sets, then `Answers Ω δ` for all δ with at most |Ω| elements.
* `exists_level_ideal`: so for an uncountable κ with such an ideal there are an ample δ, κ < δ < κ⁺, and V with `NormalAt V κ δ` and
  well-founded iterates along all well-orders.
* `NormalFilter.distrib_of_dense`: a dense family of positive sets that is closed under descending sequences of length < κ⁺ is enough;
  but under 2^κ = κ⁺ it gives a normal measure on all subsets (`NormalFilter.measure_of_dense`).
* `of_measure`, `distrib_of_measure`: a normal measure is a special case. `measure_iff_atom`: there is a normal measure iff some normal
  ideal has an atom.

Foreman, Magidor and Zeman, "Games with filters I" (arXiv 2009.04074v4), Proposition 6.12, give a model of GCH in which κ carries normal
ideals that are (κ⁺, ∞)-distributive and has no measure. That is a reading of the source, nothing of it is proved here.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal
open MainCoit (Stage clubs)
open Rel
open SubtleOmega (NormalMeasure)

set_option autoImplicit false

universe u

/-- **The dual filter of a normal ideal** that contains the bounded sets. -/
structure NormalFilter {Ω : Type u} [LinearOrder Ω] (N : Filter Ω) : Prop where
  neBot : N.NeBot
  tail : ∀ a : Ω, Ioi a ∈ N
  countable : ∀ S : ℕ → Set Ω, (∀ n, S n ∈ N) → (⋂ n, S n) ∈ N
  diag : ∀ S : Ω → Set Ω, (∀ a, S a ∈ N) → {x | ∀ a < x, x ∈ S a} ∈ N

/-- The positive sets. -/
def Pos {Ω : Type u} (N : Filter Ω) : Type u := {S : Set Ω // Sᶜ ∉ N}

/-- Inclusion up to N. -/
instance {Ω : Type u} (N : Filter Ω) : Preorder (Pos N) where
  le S T := T.1 ∈ N ⊓ Filter.principal S.1
  le_refl S := Filter.mem_inf_of_right (Filter.mem_principal_self S.1)
  le_trans S T R h k := by
    rw [Filter.mem_inf_principal] at h k ⊢
    filter_upwards [h, k] with x h k m using k (h m)

section
variable {Ω : Type u} {N : Filter Ω}

theorem pos_le {S T : Pos N} : S ≤ T ↔ {x | x ∈ S.1 → x ∈ T.1} ∈ N := Filter.mem_inf_principal

/-- The sets that contain S up to N. -/
def Pos.filter (S : Pos N) : Filter Ω := N ⊓ Filter.principal S.1

theorem mem_filter {S : Pos N} {X : Set Ω} : X ∈ S.filter ↔ {x | x ∈ S.1 → x ∈ X} ∈ N := Filter.mem_inf_principal

variable [LinearOrder Ω]

/-- **The system of filters of a normal ideal.** -/
theorem NormalFilter.sys (h : NormalFilter N) : FilterSys Ω (Pos N) Pos.filter where
  anti S T l X hX := by
    rw [mem_filter] at hX ⊢
    filter_upwards [pos_le.mp l, hX] with x h k m using k (h m)
  tail S a := Filter.mem_inf_of_left (h.tail a)
  common S X hX := by
    by_contra no
    refine S.2 (Filter.mem_of_superset (h.countable _ fun n => mem_filter.mp (hX n)) fun x hx m => no ⟨x, ?_⟩)
    exact mem_iInter.mpr fun n => mem_iInter.mp hx n m
  ultra S X := by
    by_cases k : (S.1 ∩ X)ᶜ ∈ N
    · refine ⟨⟨S.1 ∩ Xᶜ, fun k' => S.2 ?_⟩, pos_le.mpr (Filter.univ_mem' fun x m => m.1), .inr (mem_filter.mpr (Filter.univ_mem' fun x m => m.2))⟩
      filter_upwards [k, k'] with x a b m
      exact b ⟨m, fun q => a ⟨m, q⟩⟩
    · exact ⟨⟨S.1 ∩ X, k⟩, pos_le.mpr (Filter.univ_mem' fun x m => m.1), .inl (mem_filter.mpr (Filter.univ_mem' fun x m => m.2))⟩
  press S f hf := by
    by_cases k : ∃ y, (S.1 ∩ {x | f x = y})ᶜ ∉ N
    · obtain ⟨y, k⟩ := k
      exact ⟨⟨_, k⟩, pos_le.mpr (Filter.univ_mem' fun x m => m.1), y, mem_filter.mpr (Filter.univ_mem' fun x m => m.2)⟩
    · push Not at k
      refine absurd ?_ S.2
      filter_upwards [h.diag _ k, mem_filter.mp hf] with x a b m
      exact a (f x) (b m) ⟨m, rfl⟩

theorem NormalFilter.top (h : NormalFilter N) : Nonempty (Pos N) := ⟨⟨univ, by
  have := h.neBot
  rw [compl_univ]; exact Filter.empty_notMem N⟩⟩

/-- **A distributive normal ideal answers** in every game with at most |Ω| steps. -/
theorem NormalFilter.answers (h : NormalFilter N) (d : Distrib (Pos N) #Ω) (inf : ℵ₀ ≤ #Ω) {δ : Ordinal.{u}} (small : δ.card ≤ #Ω) :
    Answers Ω δ :=
  have := h.top
  h.sys.answers d inf small

/-- **With a closed dense family of positive sets** the answers go through the length |Ω|⁺. -/
theorem NormalFilter.answers_long (h : NormalFilter N) (E : Set (Pos N)) (dense : ∀ p, ∃ q ≤ p, q ∈ E) (cl : ClosedDown E #Ω)
    (inf : ℵ₀ ≤ #Ω) : Answers Ω (Order.succ #Ω).ord :=
  (h.sys.restrict E dense).answers_long cl inf

/-- **Under 2^κ = κ⁺ a closed dense family gives a normal measure on all subsets.** -/
theorem NormalFilter.measure_of_dense [WellFoundedLT Ω] (h : NormalFilter N) (E : Set (Pos N)) (dense : ∀ p, ∃ q ≤ p, q ∈ E)
    (cl : ClosedDown E #Ω) (inf : ℵ₀ ≤ #Ω) (ch : 2 ^ #Ω = Order.succ #Ω) : Nonempty (NormalMeasure Ω) :=
  measure_of_answers inf ch (h.answers_long E dense cl inf)

/-! ### Measures and atoms -/

theorem of_measure (W : NormalMeasure Ω) : NormalFilter (W.U : Filter Ω) := ⟨inferInstance, W.tail, W.countable, W.diag⟩

/-- For a measure any two positive sets are equal up to the ideal. -/
theorem measure_le (W : NormalMeasure Ω) (S T : Pos (W.U : Filter Ω)) : S ≤ T :=
  Filter.mem_inf_of_left ((W.U.mem_or_compl_mem T.1).resolve_right T.2)

/-- **A normal measure is a special case**, for every cardinal c. -/
theorem distrib_of_measure (W : NormalMeasure Ω) (c : Cardinal.{u}) : Distrib (Pos (W.U : Filter Ω)) c := fun T D _ down dense p =>
  ⟨p, le_rfl, fun t => by
    obtain ⟨q, -, k⟩ := dense t p
    exact down t q p (measure_le W p q) k⟩

/-- S is an atom: positive, and not the union of two disjoint positive sets. -/
def Atom (N : Filter Ω) (S : Set Ω) : Prop := Sᶜ ∉ N ∧ ∀ X, (S ∩ X)ᶜ ∈ N ∨ (S \ X)ᶜ ∈ N

/-- **An atom gives a normal measure on all subsets.** -/
theorem NormalFilter.measure_of_atom (h : NormalFilter N) {S : Set Ω} (a : Atom N S) : Nonempty (NormalMeasure Ω) := by
  let p : Pos N := ⟨S, a.1⟩
  have ult (X : Set Ω) : X ∈ p.filter ∨ Xᶜ ∈ p.filter := by
    rw [mem_filter, mem_filter]
    refine (a.2 X).symm.imp (fun k => ?_) fun k => ?_
    · filter_upwards [k] with x k m
      by_contra no
      exact k ⟨m, no⟩
    · filter_upwards [k] with x k m q using k ⟨m, q⟩
  let U : Ultrafilter Ω := Ultrafilter.ofComplNotMemIff p.filter fun X =>
    ⟨fun no => (ult X).resolve_right no, fun m no => h.sys.not_both m no⟩
  refine ⟨U, h.sys.tail p, fun X hX => ?_, fun X hX => ?_⟩
  · refine mem_filter.mpr (Filter.mem_of_superset (h.countable _ fun n => mem_filter.mp (hX n)) fun x hx m => ?_)
    exact mem_iInter.mpr fun n => mem_iInter.mp hx n m
  · refine mem_filter.mpr (Filter.mem_of_superset (h.diag _ fun y => mem_filter.mp (hX y)) fun x hx m y hy => ?_)
    exact hx y hy m

/-- **There is a normal measure iff some normal ideal has an atom.** -/
theorem measure_iff_atom : Nonempty (NormalMeasure Ω) ↔ ∃ N : Filter Ω, NormalFilter N ∧ ∃ S, Atom N S := by
  refine ⟨fun ⟨W⟩ => ⟨W.U, of_measure W, univ, ?_, fun X => ?_⟩, fun ⟨N, h, S, a⟩ => h.measure_of_atom a⟩
  · rw [compl_univ]; exact W.U.empty_notMem
  · rw [univ_inter, ← compl_eq_univ_sdiff, compl_compl]; exact (W.U.mem_or_compl_mem X).symm

end

/-- **The level from an ideal.** κ is uncountable, and there is a normal ideal on κ whose positive sets are distributive for κ many open
dense families. Then there are an ample δ with κ < δ < κ⁺ and V such that V is a normal measure on κ for L_δ[V], and the iterates of
(L_δ[V], ∈, V) along all well-orders are well-founded. -/
theorem exists_level_ideal {κ : Cardinal.{u}} (h : ℵ₀ < κ) {N : Filter κ.ord.ToType} (hN : NormalFilter N) (d : Distrib (Pos N) κ) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)) (V : Set ZFSet.{u})
      (H : NormalAt V (place c) (typeLT A)), place c = κ.ord ∧ typeLT A < (Order.succ κ).ord ∧
      (∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], WellFounded (SIter.mem hE H I)) ∧
      ∀ θ : Cardinal.{u}, θ.IsRegular → κ < θ → ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ θ.ord < E ∧
        ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e := by
  have hc : #κ.ord.ToType = κ := by rw [mk_toType, card_ord]
  exact exists_level_card h fun δ hδ => hN.answers (by rw [hc]; exact d) (by rw [hc]; exact h.le)
    (by rw [hc]; exact Order.lt_succ_iff.mp (lt_ord.mp hδ))

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.exists_level_ideal
#print axioms LogicUnity.CrossRepo.MainCoitPart.NormalFilter.measure_of_dense
#print axioms LogicUnity.CrossRepo.MainCoitPart.distrib_of_measure
#print axioms LogicUnity.CrossRepo.MainCoitPart.measure_iff_atom
