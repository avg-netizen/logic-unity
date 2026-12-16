import LogicUnity.CrossRepo.O14Gain2Exact

/-! Keep the copy head at the end of phase A. Its second dyadic branch
can repeat the *operator* of the K-prime diagonal, not just the diagonal. -/
namespace LogicUnity.CrossRepo.O15Gain2
open Ordinal O6Gain2 O9Gain2 O10Gain2 O13Gain2 O14Gain2
open DeepRequests (Term Items)
open DeepRequests.Block (blockRoot blockRoot_ok blockRoot_rank)
open Gain2KPrimePath (P1 phaseA top)
open Gain2KPrimeProduct (Good r)
open O11Gain2 (copyLow one)
open scoped Ordinal

def live : D := .ask head
def layer : B := copy delta live

theorem liveOwn : Own P1 live := by
  refine .mv (j := .unit .nil (.req 0 .nil .nil)) (fun i => .unit
    (Term.Move.mark0 (gs := frame i) (F := ⟨some 0,.nil⟩))) ?_
  refine .ask (j := fun i => .unit .nil (.node .nil (i.lift 0 2)))
    (fun i => .unit (.reqLeaf (by simp [frame]))) ?_
  exact fun p => Own.nil.unit (Plain.nil.node p)

theorem blockGood : Good blockRoot :=
  ⟨blockRoot_ok,Gain2Strict.c0_valid,Gain2Strict.c0_stable,_,blockRoot_rank⟩

theorem blockEq : r blockRoot = BOCutSeries.gain 2 := RawNumericLeaves.value_eq blockRoot_rank

theorem phaseExact : r (top.plug (.node P1 .nil)) = mass (ht (copy delta (.s live) K .z)) :=
  rootRank (blockGood.down phaseA).1 (action .nil (.leaf liveOwn)).2.tree

theorem layersBelow (n : ℕ) : ht (dy layer K n .z) ≤ BOCutSeries.gain 2 := by
  have l := (blockGood.down phaseA).2
  rw [phaseExact,blockEq] at l
  have m (x : O) : x ≤ mass x := (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)
  refine le_trans ?_ ((m _).trans l)
  rw [copy.eq_2,ht]
  exact (copyLow layer live K .z n).trans (Ordinal.le_iSup _ 1)

private theorem cover (g : F) (x : S) : ht (forest g .z x) ≤ ht (layer g x) := by
  have h (y : S) : ht (forest g .z x) ≤ ht (forest g y x) := by
    induction y with
    | z => exact le_rfl
    | s y ih => rw [forest.eq_2,ht]; exact ih.trans (Ordinal.le_iSup _ 0)
    | lim v ih => rw [forest.eq_3,ht]; exact (ih 0).trans (Ordinal.le_iSup _ 0)
  exact (h x).trans (copyLow delta live g x 0)

private theorem orbit {g : F} (d : ∀ x, ht x < ht (g x)) (x : S) :
    (∀ n : ℕ, ht (g^[n] x) < ht (forest g .z x)) ∧
    O11Gain2.Cof (one g) (ht (forest g .z x)) := by
  have inc : StrictMono (fun n : ℕ => ht (g^[n] x)) := by
    apply strictMono_nat_of_lt_succ; intro n; rw [Function.iterate_succ_apply']; exact d _
  have bound (n : ℕ) : ht (g^[n] x) < ht (forest g .z x) := by
    rw [forest,ht]; exact (inc (Nat.lt_two_pow_self (n := n))).trans_le
      (Ordinal.le_iSup (fun j => ht (dy g x j)) n)
  refine ⟨bound,?_⟩
  intro y hy; rw [forest,ht] at hy
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g,rfl,_,h.le,?_⟩
  simpa only [dy,Function.iterate_succ_apply'] using bound (2^n+1)

private theorem diagonalBase : Base 0 (band Ω) (one (layer K)) := by
  constructor
  · rintro _ rfl x _; exact grows (head x) x
  intro a pa c
  have via (y) (h : y < a) : ∃ x, y ≤ ht x ∧ ht (Φ x x) < a := by
    obtain ⟨_,rfl,x,l,k⟩ := c y h; exact ⟨x,l,k⟩
  have e : E a := by
    refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y,hy,m⟩ := O11Gain2.pre (isNormal_opow one_lt_omega0) pa h
    obtain ⟨x,l,k⟩ := via y hy
    exact k.not_ge ((m _ (l.trans_lt (grows (head x) x))).le.trans_eq (phiE x x))
  rw [Reflect]; refine ⟨e,?_⟩
  intro z hz d y hy
  obtain ⟨j,hj,m⟩ := O11Gain2.pre bandNormal (omega_pos 1) hz
  have bound : ∃ i < a, z < band i := by
    rcases lt_or_ge a Ω with small|l
    · exact boundedHull e small d
    exact ⟨j+1,(omegaSucc hj).trans_le l,m _ (lt_add_one j)⟩
  obtain ⟨i,b,k⟩ := bound
  obtain ⟨x,l,u⟩ := via _ (max_lt b hy)
  obtain ⟨v,w,t⟩ := via _ u
  have p : 0 < ht v := (zero_le.trans_lt (grows (head x) x)).trans_le w
  have r := (psiSpec (band (ω^(ω^ht v))) (htSmall v)).2.2
  rw [←phiExact v v p le_rfl] at r
  have f : ht x < ht v := (grows (head x) x).trans_le w
  exact ⟨_,(((le_max_right ..).trans l).trans_lt f).trans (grows (head v) v),t,
    r.down (k.le.trans (bandNormal.monotone ((((le_max_left ..).trans l).trans f.le).trans
      ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)))))⟩

theorem nextLayer (x : S) : psi (band Ω) (ht x) ≤ ht (layer (layer K) x) := by
  have d := orbit (g := layer K) (fun v => grows (head v) v) x
  exact (least (d.1 0) (diagonalBase.2 (zero_le.trans_lt (d.1 0)) d.2)).trans (cover ..)

private theorem increasing (n : ℕ) (x : S) : ht (layer^[n] K x) < ht (layer^[n+1] K x) := by
  have g (j : ℕ) (v : S) : ht v < ht (layer^[j] K v) := by
    induction j with
    | zero => exact O11Gain2.kRank.1 (g := K) rfl zero_le
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans_le (O11Gain2.encloses ..)
  rw [Function.iterate_succ_apply']
  exact ((orbit (g n) x).1 1).trans_le (cover ..)

theorem collapseOmega : (⨆ n : ℕ, (psi (band Ω))^[n] 0) < BOCutSeries.gain 2 := by
  let g := layer (layer K)
  have d (x : S) : ht x < ht (g x) := (psiSpec (band Ω) (htSmall x)).1.trans_le (nextLayer x)
  have le (m : ℕ) : (psi (band Ω))^[m] 0 ≤ ht (g^[m] .z) := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have h := psiSpec (band Ω) (htSmall (g^[m] .z))
      exact (least (ih.trans_lt h.1) h.2.2).trans (nextLayer _)
  have b : ht (layer g .z) < ht (dy layer K 2 .z) := increasing 3 .z
  refine lt_of_le_of_lt (Ordinal.iSup_le fun n => ?_) (b.trans_le (layersBelow 2))
  exact (le n).trans (((orbit d .z).1 n).le.trans (cover ..))

theorem collapseIter (n : ℕ) : (psi (band Ω))^[n] 0 < BOCutSeries.gain 2 :=
  (Ordinal.le_iSup _ n).trans_lt collapseOmega

theorem gainStrict : psi (band Ω) 0 < BOCutSeries.gain 2 := collapseIter 1

#print axioms liveOwn
#print axioms blockGood
#print axioms blockEq
#print axioms phaseExact
#print axioms layersBelow
#print axioms nextLayer
#print axioms collapseOmega
#print axioms collapseIter
#print axioms gainStrict
end LogicUnity.CrossRepo.O15Gain2
