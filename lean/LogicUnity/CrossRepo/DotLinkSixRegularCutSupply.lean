import LogicUnity.CrossRepo.DotLinkSixDiagramCuts
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion
import LogicUnity.CrossRepo.ReflectionFiniteArityHull
import Mathlib.SetTheory.Cardinal.Regular

namespace LogicUnity.CrossRepo.DotLinkSixRegularCutSupply
open Classical Ordinal Cardinal Set
open scoped Ordinal Cardinal
open DotAnswerCoreWall (O rel2)
open DotWilkenHeight
open DotLinkSixFiniteDiagram DotLinkSixElementaryCuts DotLinkSixDiagramCuts

abbrev Op := ULift.{1} (Σ n : ℕ, Shape n × Bool)
abbrev Arg (k : Op) := Bool ⊕ (Fin k.down.1 ⊕ Fin k.down.1)

private noncomputable def ops (b : O) (k : Op) (x : Arg k→O) : Finset O :=
  let s := k.down.2.1
  let ρ := x (.inl false)
  let u := x (.inl true)
  let v := fun i=>x (.inr (.inl i))
  let pin := fun i=>x (.inr (.inr i))
  if k.down.2.2 then
    if h : ∃ g,Places ρ b b u s v pin g then
      Finset.univ.image (Classical.choose h)
    else ∅
  else
    if h : ∃ z<b, ¬∃ g,Places ρ b b z s v pin g then
      {Classical.choose h}
    else ∅

private theorem out_below {b z : O} {k : Op} {x : Arg k→O} (m : z∈ops b k x) : z<b := by
  unfold ops at m
  split at m
  · dsimp at m
    split at m
    · rename_i _ h
      obtain ⟨i,_,e⟩ := Finset.mem_image.1 m
      exact e ▸ (Classical.choose_spec h).2.1 i
    · exact (Finset.notMem_empty _ m).elim
  · dsimp at m
    split at m
    · rename_i _ h
      exact (Finset.mem_singleton.1 m).symm ▸ (Classical.choose_spec h).1
    · exact (Finset.notMem_empty _ m).elim

private def args {n : ℕ} (ρ u : O) (v pin : Fin n→O) :
    Bool ⊕ (Fin n ⊕ Fin n) → O :=
  Sum.elim (fun z=>if z then u else ρ) (Sum.elim v pin)

private theorem args_below {n : ℕ} {a ρ u : O} {v pin : Fin n→O}
    (r : ρ<a) (h : u<a) (V : ∀ i,v i<a) (P : ∀ i,pin i<a) :
    ∀ i,args ρ u v pin i<a := by
  rintro (i|i|i)
  · cases i <;> assumption
  · exact V _
  · exact P _

/-- Every initial segment of an uncountable regular initial ordinal
extends to a cut closed under all real finite relative diagrams for
every strictly smaller base parameter. -/
theorem diagramCut_above_regular {κ : Cardinal.{0}} (reg : κ.IsRegular) (unc : ℵ₀<κ)
    {z : O} (zb : z<κ.ord) : ∃ a, z<a ∧ DiagramCut κ.ord a := by
  let b := κ.ord
  have unc' : ℵ₀ < Cardinal.lift.{1} κ := by simpa using unc
  have loc (x : O) (xB : x<b) : #(Iio x)<Cardinal.lift.{1} κ := by
    rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_lt]
    exact Cardinal.lt_ord.1 xB
  have seed : #(↥({z}:Set O))<Cardinal.lift.{1} κ := (Cardinal.mk_singleton z).trans_lt
    (Cardinal.one_lt_aleph0.trans unc')
  have opcount : #Op≤ℵ₀ := Cardinal.mk_le_aleph0
  obtain ⟨A,zA,size,closed,down⟩ :=
    ReflectionSmallHull.exists_typed_hull (ops b) reg.lift unc' opcount loc seed
  let J := A∩Iio b
  let a := ⨆ i : J, i.val+1
  have Jsmall : #J<Cardinal.lift.{1} κ := (Cardinal.mk_le_mk_of_subset inter_subset_left).trans_lt size
  have ab : a<b := by
    apply Ordinal.lift_iSup_add_one_lt_of_lt_cof
    · rw [←Ordinal.lift_cof,reg.cof_ord,Cardinal.lift_id']
      exact Jsmall
    · exact fun i=>i.2.2
  have za : z<a := (lt_add_one z).trans_le
    (Ordinal.le_iSup (fun i : J=>i.val+1) ⟨z,zA (by simp),zb⟩)
  have inA (u : O) (ua : u<a) : u∈A := by
    obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.1 ua
    rcases (Order.le_of_lt_succ hi).lt_or_eq with lt|eq
    · exact down _ i.2.1 i.2.2 _ lt
    · exact eq.symm ▸ i.2.1
  have inCut (u : O) (uA : u∈A) (ub : u<b) : u<a := (lt_add_one u).trans_le
    (Ordinal.le_iSup (fun i : J=>i.val+1) ⟨u,uA,ub⟩)
  refine ⟨a,za,⟨ab,?_,?_⟩⟩
  · intro n s ρ u v pin r h V P W
    let k : Op := ⟨⟨n,s,true⟩⟩
    let x : Arg k→O := args ρ u v pin
    have xA (i) : x i∈A := inA _ (args_below r h V P i)
    refine ⟨Classical.choose W,?_⟩
    obtain ⟨M,_,tail⟩ := Classical.choose_spec W
    refine ⟨M,fun i=>?_,tail⟩
    have mem : Classical.choose W i∈ops b k x := by
      dsimp [ops,k,x,args]
      rw [dif_pos W]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact inCut _ (closed k x xA _ mem) (out_below mem)
  · intro n s ρ v pin r V P W
    have a0 : 0<a := (bot_le : (0:O)≤z).trans_lt za
    let k : Op := ⟨⟨n,s,false⟩⟩
    let x : Arg k→O := args ρ 0 v pin
    have xA (i) : x i∈A := inA _ (args_below r a0 V P i)
    by_cases H : ∀ z<b, ∃ g,Places ρ b b z s v pin g
    · exact H
    have no : ∃ z<b, ¬∃ g,Places ρ b b z s v pin g := by
      by_contra q
      exact H (fun z hz=>not_not.mp (fun k=>q ⟨z,hz,k⟩))
    let u := Classical.choose no
    have ub : u<b := (Classical.choose_spec no).1
    have mem : u∈ops b k x := by
      dsimp [ops,k,x,args]
      rw [dif_pos no]
      exact Finset.mem_singleton_self _
    exfalso
    exact (Classical.choose_spec no).2 (W u (inCut _ (closed k x xA _ mem) ub))

/-- One increasing ω-sequence, all of whose edges are row-two
edges simultaneously over every positive base at or below z. -/
theorem simultaneous_chain_below_regular {κ : Cardinal.{0}} (reg : κ.IsRegular) (unc : ℵ₀<κ)
    {z : O} (zb : z<κ.ord) :
    ∃ f : ℕ→O, StrictMono f ∧ (∀ i,z<f i ∧ f i<κ.ord) ∧
      ∀ ρ,0<ρ → ρ≤z → ∀ i j : ℕ,i≤j → rel2 ρ (f i) (f j) := by
  let b := κ.ord
  have ex (w : Iio b) : ∃ a : Iio b, w<a ∧ DiagramCut b a.val := by
    obtain ⟨a,h,C⟩ := diagramCut_above_regular reg unc w.2
    exact ⟨⟨a,C.below⟩,h,C⟩
  choose next lt cut using ex
  let g : ℕ→Iio b := Nat.rec ⟨z,zb⟩ (fun _ w=>next w)
  have gs : StrictMono g := strictMono_nat_of_lt_succ fun i=>lt (g i)
  let f (i : ℕ) := (g (i+1)).val
  have above (i) : z<f i := gs (Nat.succ_pos i)
  refine ⟨f,fun i j ij=>gs (Nat.succ_lt_succ ij),fun i=>⟨above i,(g (i+1)).2⟩,?_⟩
  intro ρ p r i j ij
  exact cut_second p
    (diagramCut_to_cutTransfer (cut (g i)) p (r.trans_lt (above i)))
    (diagramCut_to_cutTransfer (cut (g j)) p (r.trans_lt (above j)))
    (gs.monotone (Nat.succ_le_succ ij))

/-- On a bounded interval of base parameters there is a single
ordinal below the chosen regular cardinal bounding the tops and hence
the roots of witnesses for *all* finite lengths. -/
theorem simultaneous_chain_top_bound {κ : Cardinal.{0}} (reg : κ.IsRegular) (unc : ℵ₀<κ)
    {z : O} (zb : z<κ.ord) :
    ∃ M<κ.ord, ∀ ρ, 0<ρ → ρ≤z → ∀ d : ℕ,
      ∃ t≤M, RelativeChainTop ρ d t := by
  obtain ⟨f,S,B,R⟩ := simultaneous_chain_below_regular reg unc zb
  have card : #(ℕ)<(κ.ord).cof := by rw [reg.cof_ord]; simpa using unc
  refine ⟨⨆ i,f i,Ordinal.iSup_lt_of_lt_cof card (fun i=>(B i).2),?_⟩
  intro ρ p le d
  let g : Fin (d+2)→O := fun i=>f i.val
  use g nativeChainLast, Ordinal.le_iSup f _
  exact ⟨g,fun i j h=>S h,fun i j h=>R ρ p le i.val j.val h,rfl⟩

/-- At every positive ordinal base, every finite relative chain length
exists. No well-foundedness supplier for general valid patterns is used. -/
theorem relative_chain_every_length {ρ : O} (p : 0<ρ) (d : ℕ) :
    ∃ t, RelativeChainTop ρ d t := by
  let κ := Order.succ (max (ℵ₀ : Cardinal.{0}) ρ.card)
  have small : (ℵ₀ : Cardinal.{0})≤max ℵ₀ ρ.card := le_max_left _ _
  have reg : κ.IsRegular := Cardinal.isRegular_succ small
  have unc : ℵ₀<κ := small.trans_lt (Order.lt_succ _)
  have rb : ρ<κ.ord := Cardinal.lt_ord.2 ((le_max_right _ _).trans_lt (Order.lt_succ _))
  obtain ⟨M,_,F⟩ := simultaneous_chain_top_bound reg unc rb
  obtain ⟨t,_,L⟩ := F ρ p le_rfl d
  exact ⟨t,L⟩

#print axioms diagramCut_above_regular
#print axioms simultaneous_chain_below_regular

#print axioms simultaneous_chain_top_bound
#print axioms relative_chain_every_length
end LogicUnity.CrossRepo.DotLinkSixRegularCutSupply
