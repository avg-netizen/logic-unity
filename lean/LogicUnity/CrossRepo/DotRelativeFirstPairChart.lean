import LogicUnity.CrossRepo.DotWilkenHeightOrderReduction
import LogicUnity.CrossRepo.DotWilkenHeightRelativeComponents

namespace LogicUnity.CrossRepo.DotRelativeFirstPairChart
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel2)
open RnCarlsonRow2Recurrence
open DotWilkenHeight
open Alexander313.Carlson (coreBound)

/-- The exact chart-domain test for importing a first relative pair. This
compares the chart's offset cap to the target, not the outer ε-index. -/
theorem pair_in_positive_chart_iff {R : Rows} (hR : presents (·≤2) false R)
    {α ξ c s t : O} (aa : α<A) (ep : (ω:O)^α=α) (dom : ξ≤muVal R α)
    (mem : liftChart R α (nuVal R α ξ) c ∈ blockJ R α ξ)
    (core : liftChart R α (nuVal R α ξ) c<coreBound)
    (s0 : 0<s) (st : s<t) (pair : rel2 α s t)
    (least : ∀ a b,a<b → rel2 α a b → t≤b) :
    (∃ a b, 0<a ∧ a<b ∧ b≤c ∧
      R 2 (liftChart R α (nuVal R α ξ) a) (liftChart R α (nuVal R α ξ) b)) ↔ t≤c := by
  let v := nuVal R α ξ
  have m := chart_strictMono (v:=v) hR aa ep
  have localize {b : O} (bc : b≤c) :
      liftChart R α v b∈blockJ R α ξ ∧ liftChart R α v b<coreBound :=
    ⟨⟨chart_base_le R α v b,(m.monotone bc).trans mem.2⟩,(m.monotone bc).trans_lt core⟩
  constructor
  · rintro ⟨a,b,a0,ab,bc,r⟩
    obtain ⟨B,C⟩ := localize bc
    exact (least a b ab ((chart_order_reduction hR aa ep dom a0 B C).2.mpr r)).trans bc
  · intro tc
    obtain ⟨B,C⟩ := localize tc
    exact ⟨s,t,s0,st,tc,(chart_order_reduction hR aa ep dom s0 B C).2.mp pair⟩

/-- Least relative target gives the threshold for a native three-point
chain rooted at the chart base, provided the witnessing pair is on the
relative grid. This uses native endpoint inversion in the converse. -/
theorem base_three_chain_iff {R : Rows} (hR : presents (·≤2) false R)
    {α ξ c s t : O} (aa : α<A) (ep : (ω:O)^α=α) (dom : ξ≤muVal R α)
    (mem : liftChart R α (nuVal R α ξ) c ∈ blockJ R α ξ)
    (core : liftChart R α (nuVal R α ξ) c<coreBound)
    (s0 : 0<s) (st : s<t) (ds : α∣s) (dt : α∣t)
    (pair : rel2 α s t) (least : ∀ a b,a<b → rel2 α a b → t≤b) :
    (∃ f : Fin 2→O, StrictMono f ∧
      (∀ i, nuVal R α ξ<f i ∧ f i<coreBound ∧
        f i<liftChart R α (nuVal R α ξ) c+1 ∧ R 2 (nuVal R α ξ) (f i)) ∧
      ∀ i j,i<j → R 2 (f i) (f j)) ↔ t≤c := by
  let v := nuVal R α ξ
  let l := liftChart R α v
  have m := chart_strictMono (v:=v) hR aa ep
  rw [rooted_chain_transport hR aa ep dom]
  constructor
  · rintro ⟨g,gm,hg,h⟩
    have q := least (g 0) (g 1) (gm (by decide : (0:Fin 2)<1)) (h 0 1 (by decide))
    exact q.trans (m.le_iff_le.mp (Order.lt_add_one_iff.mp (hg 1).2.2.2.2))
  · intro tc
    have lc {b : O} (bc : b≤c) : l b∈blockJ R α ξ ∧ l b<coreBound ∧ l b<l c+1 :=
      ⟨⟨chart_base_le R α v b,(m.monotone bc).trans mem.2⟩,
        (m.monotone bc).trans_lt core,(m.monotone bc).trans_lt (lt_add_one _)⟩
    let g : Fin 2→O := ![s,t]
    have gm : StrictMono g := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [g]
    refine ⟨g,gm,?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨s0,ds,lc (st.le.trans tc)⟩
      · exact ⟨s0.trans st,dt,lc tc⟩
    · intro i j ij
      fin_cases i <;> fin_cases j <;> simp_all [g]

#print axioms base_three_chain_iff
#print axioms pair_in_positive_chart_iff
end LogicUnity.CrossRepo.DotRelativeFirstPairChart
