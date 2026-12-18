import LogicUnity.CrossRepo.DotWilkenHeightBoundaryClosure

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel2 rel1_le rel1_refl rel2_le_rel1 admissible_epsilon native_kappa_gt_one on_grid)
open RnKappaIndex (IsLh Min1)
open RnKappaRecursion RnCarlsonRow2Recurrence
open Alexander313.Carlson (coreBound)

noncomputable def relRoot (ρ b : O) : O := sInf {a : O | rel1 ρ a b}

theorem relRoot_reaches (ρ b : O) : rel1 ρ (relRoot ρ b) b :=
  csInf_mem (s:={a : O | rel1 ρ a b}) ⟨b,rel1_refl ρ b⟩

theorem relRoot_le {ρ a b : O} (h : rel1 ρ a b) : relRoot ρ b≤a :=
  csInf_le ⟨0,fun _ _=>zero_le⟩ h

theorem relRoot_eq_of_first {ρ a b : O} (p : 0<ρ) (h : rel1 ρ a b) :
    relRoot ρ a=relRoot ρ b := by
  apply le_antisymm
  · exact relRoot_le (relative_first_between (relRoot_le h) (rel1_le h) (relRoot_reaches ρ b))
  · exact relRoot_le (relative_first_trans p (relRoot_reaches ρ a) h)

theorem relRoot_minimal {ρ b : O} (p : 0<ρ) : Min1 (rel1 ρ) (relRoot ρ b) := by
  intro x h h'
  exact h.not_ge (relRoot_le (relative_first_trans p h' (relRoot_reaches ρ b)))

theorem relRoot_pos {ρ b : O} (p : 0<ρ) (b0 : 0<b) : 0<relRoot ρ b := by
  rcases (rel1_le (relRoot_reaches ρ b)).lt_or_eq with l|e
  · exact strict_rel1_pos p l (relRoot_reaches ρ b)
  · exact e.symm ▸ b0

theorem relRoot_endpoint_of_cut {ρ b : O} (p : 0<ρ) (b0 : 0<b)
    (closed : ∀ a, 0<a → a≤b → ∀ c,rel1 ρ a c → c≤b) :
    IsLh (rel1 ρ) (relRoot ρ b) b :=
  ⟨relRoot_reaches ρ b,fun _ h=>closed _ (relRoot_pos p b0) (rel1_le (relRoot_reaches ρ b)) _ h⟩

theorem nonterminal_relative_component_exact {rows : Rows}
    (hR : presents (·≤2) false rows) {α ξ b : O} (aa : α<A) (ep : (ω:O)^α=α)
    (ξμ : ξ<muVal rows α) (b0 : 0<b)
    (eb : liftChart rows α (nuVal rows α ξ) b=nuVal rows α (ξ+1)) :
    Min1 (rel1 α) (relRoot α b) ∧ IsLh (rel1 α) (relRoot α b) b := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  exact ⟨relRoot_minimal a0,relRoot_endpoint_of_cut a0 b0 fun _ p le _ r=>
    nonterminal_chart_bounds_relative_component hR aa ep ξμ p le eb r⟩

theorem terminal_relative_component_exact {rows : Rows}
    (hR : presents (·≤2) false rows) {α : O} (aa : α<A) (ep : (ω:O)^α=α)
    {b : O} (eb : b=lowerChart rows α (nuVal rows α (muVal rows α)) (lhVal α))
    (b0 : 0<b) :
    Min1 (rel1 α) (relRoot α b) ∧ IsLh (rel1 α) (relRoot α b) b := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  refine ⟨relRoot_minimal a0,relRoot_endpoint_of_cut a0 b0 ?_⟩
  intro _ p le _ r
  subst b
  exact terminal_chart_bounds_relative_component hR aa ep p le r

theorem rooted_chain_transport {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ W : O} {n : ℕ} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α) :
    (∃ f : Fin n→O, StrictMono f ∧
      (∀ i, nuVal rows α ξ<f i ∧ f i<coreBound ∧ f i<W ∧ rows 2 (nuVal rows α ξ) (f i)) ∧
      ∀ i j, i<j → rows 2 (f i) (f j)) ↔
    (∃ g : Fin n→O, StrictMono g ∧
      (∀ i, 0<g i ∧ α∣g i ∧ liftChart rows α (nuVal rows α ξ) (g i)∈blockJ rows α ξ ∧
        liftChart rows α (nuVal rows α ξ) (g i)<coreBound ∧ liftChart rows α (nuVal rows α ξ) (g i)<W) ∧
      ∀ i j, i<j → rel2 α (g i) (g j)) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have m := chart_strictMono (v:=v) hR aa ep
  have ve : l 0=v := chart_zero rows hR
  constructor
  · intro ex
    obtain ⟨f,fm,hf,fr⟩ := ex
    have fj (i : Fin n) := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).1 (hf i).2.2.2
    let g := fun i=>lowerChart rows α v (f i)
    have exactF (i : Fin n) : l (g i)=f i :=
      (expand_root hR aa ep vd (hf i).1.le (fj i).2 id).1
    have gp (i : Fin n) : 0<g i := m.lt_iff_lt.mp (ve.trans_lt ((hf i).1.trans_eq (exactF i).symm))
    have gd (i : Fin n) : α∣g i := by
      obtain ⟨q,hq⟩ := on_grid kp vd (fj i).2 (hf i).1.le
      have ql : l (α*q)=f i := by
        change liftChart rows α v (α*q)=_
        rw [←add_zero (α*q),lift_mul_add ap,kappaVal_zero hR,add_zero]
        exact hq.symm
      have e := m.injective ((exactF i).trans ql.symm)
      exact e ▸ dvd_mul_right _ _
    have L (i : Fin n) : l (g i)∈blockJ rows α ξ ∧ l (g i)<coreBound ∧ l (g i)<W := by
      rw [exactF i]; exact ⟨(fj i).1,(hf i).2.1,(hf i).2.2.1⟩
    refine ⟨g,fun i j ij=>m.lt_iff_lt.mp ((exactF i).trans_lt ((fm ij).trans_eq (exactF j).symm)),
      fun i=>⟨gp i,gd i,L i⟩,?_⟩
    intro i j ij
    apply (chart_order_reduction hR aa ep ξμ (gp i) (L j).1 (L j).2.1).2.2
    change rows 2 (l (g i)) (l (g j))
    rw [exactF i,exactF j]
    exact fr i j ij
  · rintro ⟨g,gm,hg,gr⟩
    refine ⟨l ∘ g,m.comp gm,fun i=>⟨ve.symm.trans_lt (m (hg i).1),(hg i).2.2.2.1,(hg i).2.2.2.2,?_⟩,?_⟩
    · exact (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).2
        ⟨(hg i).2.2.1,chart_dvd hR ap vd (hg i).2.1⟩
    · intro i j ij
      exact (chart_order_reduction hR aa ep ξμ (hg i).1 (hg j).2.2.1 (hg j).2.2.2.1).2.1 (gr i j ij)

set_option pp.fullNames true in
#print axioms nonterminal_relative_component_exact
set_option pp.fullNames true in
#print axioms terminal_relative_component_exact
set_option pp.fullNames true in
#print axioms rooted_chain_transport
end LogicUnity.CrossRepo.DotWilkenHeight
