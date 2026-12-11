import LogicUnity.Lanes.AstraC4.FinitePairEndPad
import LogicUnity.Lanes.AstraC4.SingletonAdjacentFullPadSharing

/-! In a nonpersistent end pair, subtracting the two binary pad choices
supplies the second difference needed to kill the pair block. This is
a shared coefficient, not a vanishing coefficient for either pad. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private abbrev F (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev D (I : MatrixInterp 4) := (leading I .t-leading I .f).mulVecLin

private abbrev FinitePair (I : MatrixInterp 4) (o : Fin 4) : Prop :=
  ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
    bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)

private theorem end_diff_linear (I : MatrixInterp 4) :
    D I=(leading I .t).mulVecLin-F I := by
  apply LinearMap.ext
  intro y
  exact Matrix.sub_mulVec (leading I .t) (leading I .f) y

private theorem singleton_pad_minor_zero {I : MatrixInterp 4} {mid : Fin 1 ↪ Fin 4}
    {p : Sym} (zp : leading I p (mid 0) (mid 0)=0) : componentMinor I mid p=0 := by
  ext i j
  fin_cases i
  fin_cases j
  exact zp

theorem qpn_finite_binary_pad_share (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (o : Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range pair) (finite : FinitePair I o)
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) (x : V4) :
    word (F I) (D I) l (leading I p *ᵥ leading I .t *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l (leading I p *ᵥ leading I .f *ᵥ word (F I) (D I) r x) := by
  let A : ThreeBlockFactor := some ⟨p,digit⟩
  have R : 2≤(true::r).count true := by simpa [List.count_cons,Nat.succ_eq_add_one] using Nat.succ_le_succ hr
  have H := three_component_product_zero I pair mid last ord (blockMask (true::r)) [A] (blockMask l)
    (fun y=>by simpa only [blockMask_action,LinearMap.zero_apply] using
      LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o pair actual finite (true::r) R) y)
    (fun y=>by simp [A,threeBlockAction,singleton_pad_minor_zero zp])
    (fun y=>by simpa only [blockMask_action] using matching_singleton_word_zero I last matching y l hl) x
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  have Z : word (F I) (D I) l (leading I p *ᵥ (D I (word (F I) (D I) r x)))=0 := by
    rw [end_diff_linear]
    simpa only [F,A,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Option.elim_some,Matrix.mulVecLin_apply,DifferenceSpace.word_cons,if_true,Module.End.mul_apply] using H
  apply sub_eq_zero.mp
  rw [end_diff_linear] at Z
  simpa only [LinearMap.sub_apply,Matrix.mulVecLin_apply,
    show ∀ u v : V4, leading I p *ᵥ (u-v)=leading I p *ᵥ u-leading I p *ᵥ v from
      fun u v=>(leading I p).mulVecLin.map_sub u v,map_sub,end_diff_linear] using Z

theorem npq_finite_binary_pad_share (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (o : Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range pair) (finite : FinitePair I o)
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) (x : V4) :
    word (F I) (D I) l (leading I .t *ᵥ leading I p *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l (leading I .f *ᵥ leading I p *ᵥ word (F I) (D I) r x) := by
  let A : ThreeBlockFactor := some ⟨p,digit⟩
  have R : 2≤(l++[true]).count true := by simpa [List.count_append,Nat.succ_eq_add_one] using Nat.succ_le_succ hl
  have H := three_component_product_zero I first mid pair ord (blockMask r) [A] (blockMask (l++[true]))
    (fun y=>by simpa only [blockMask_action] using matching_singleton_word_zero I first matching y r hr)
    (fun y=>by simp [A,threeBlockAction,singleton_pad_minor_zero zp])
    (fun y=>by simpa only [blockMask_action,LinearMap.zero_apply] using
      LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o pair actual finite (l++[true]) R) y) x
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  have Z : word (F I) (D I) l (D I (leading I p *ᵥ word (F I) (D I) r x))=0 := by
    rw [end_diff_linear]
    simpa only [F,A,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Option.elim_some,Matrix.mulVecLin_apply,word_append,DifferenceSpace.word_cons,
      DifferenceSpace.word_nil,if_true,Module.End.mul_apply,Module.End.one_apply] using H
  apply sub_eq_zero.mp
  rw [end_diff_linear] at Z
  simpa only [LinearMap.sub_apply,Matrix.mulVecLin_apply,map_sub,end_diff_linear] using Z

theorem qpn_finite_binary_pad_full_share (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last)
    (o : Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range pair) (finite : FinitePair I o)
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (l r : List Bool) (hl : 1≤l.count true) :
    (1≤r.count true → ∀ u v : List Sym,
      fullSplitCoefficient I [p,.t] u l r-fullSplitCoefficient I [p,.t] v l r=
      fullSplitCoefficient I [p,.f] u l r-fullSplitCoefficient I [p,.f] v l r) ∧
    (2≤r.count true → ∀ u : List Sym,
      fullSplitCoefficient I [p,.t] u l r=fullSplitCoefficient I [p,.f] u l r) := by
  have H (r : List Bool) (x : V4) (hr : 1≤r.count true) :
      word (F I) (D I) l ((I.eval [p,.t]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l ((I.eval [p,.f]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x) := by
    simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←Matrix.mulVec_mulVec]
    exact qpn_finite_binary_pad_share I pair mid last ord o actual finite matching digit zp l r hl hr x
  exact ⟨fun hr u v=>fullSplitCoefficient_gap_agrees_of_leading I [p,.t] [p,.f] l r
      (fun x=>H r x hr) u v,
    fun hr u=>full_coefficient_agrees_of_leading I [p,.t] [p,.f] l H r hr u⟩

theorem npq_finite_binary_pad_full_share (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (o : Fin 4) (actual : ∀ i, InClass I o i ↔ i∈Set.range pair) (finite : FinitePair I o)
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (l r : List Bool) (hl : 1≤l.count true) :
    (1≤r.count true → ∀ u v : List Sym,
      fullSplitCoefficient I [.t,p] u l r-fullSplitCoefficient I [.t,p] v l r=
      fullSplitCoefficient I [.f,p] u l r-fullSplitCoefficient I [.f,p] v l r) ∧
    (2≤r.count true → ∀ u : List Sym,
      fullSplitCoefficient I [.t,p] u l r=fullSplitCoefficient I [.f,p] u l r) := by
  have H (r : List Bool) (x : V4) (hr : 1≤r.count true) :
      word (F I) (D I) l ((I.eval [.t,p]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x)=
      word (F I) (D I) l ((I.eval [.f,p]).submatrix Fin.castSucc Fin.castSucc *ᵥ word (F I) (D I) r x) := by
    simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←Matrix.mulVec_mulVec]
    exact npq_finite_binary_pad_share I first mid pair ord o actual finite matching digit zp l r hl hr x
  exact ⟨fun hr u v=>fullSplitCoefficient_gap_agrees_of_leading I [.t,p] [.f,p] l r
      (fun x=>H r x hr) u v,
    fun hr u=>full_coefficient_agrees_of_leading I [.t,p] [.f,p] l H r hr u⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_finite_binary_pad_share
#print axioms LogicUnity.Lanes.AstraC4.npq_finite_binary_pad_share
#print axioms LogicUnity.Lanes.AstraC4.qpn_finite_binary_pad_full_share
#print axioms LogicUnity.Lanes.AstraC4.npq_finite_binary_pad_full_share
