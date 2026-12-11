import LogicUnity.Lanes.AstraC4.ActualPairPosition
import LogicUnity.Lanes.AstraC4.SingletonPadProfile

/-! End-position nonpersistent pairs give genuinely split
difference cutoffs on the original affine marked interpretation. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private theorem middle_singleton_diag_product (I : MatrixInterp 4) {n m : ℕ}
    (first : Fin n ↪ Fin 4) (middle : Fin 1 ↪ Fin 4) (last : Fin m ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last)
    (a b : Sym) (ha : IsDigit a) (hb : IsDigit b) :
    (leading I a * leading I b) (middle 0) (middle 0) =
      leading I a (middle 0) (middle 0) * leading I b (middle 0) (middle 0) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (middle 0)]
  · intro j _ hj
    have hmid : order.level (middle 0) = 1 := (order.middle_iff _).mpr ⟨0, rfl⟩
    have ne : order.level j ≠ 1 := by
      intro heq
      obtain ⟨i, rfl⟩ := (order.middle_iff j).mp heq
      fin_cases i
      exact hj rfl
    rcases lt_or_gt_of_ne ne with lo | hi
    · rw [order.zero b hb j (middle 0) (by omega), mul_zero]
    · rw [order.zero a ha (middle 0) j (by omega), zero_mul]
  · simp

private theorem middle_rule_diags {I : MatrixInterp 4} {n m : ℕ}
    (hw : I.WeaklyOrients) {first : Fin n ↪ Fin 4} {middle : Fin 1 ↪ Fin 4}
    {last : Fin m ↪ Fin 4} (order : ThreeComponentOrder I first middle last)
    {a b c e : Sym} (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (he : IsDigit e)
    {r : Rule} (hr : DigitRule r) (lhs : r.lhs=[a,b]) (rhs : r.rhs=[c,e]) :
    leading I a (middle 0) (middle 0)*leading I b (middle 0) (middle 0)=
      leading I c (middle 0) (middle 0)*leading I e (middle 0) (middle 0) := by
  have p := digit_eq_diagonal I hw hr (middle 0).castSucc
  rw [lhs,rhs] at p
  have side (x y : Sym) :
      (leading I x*leading I y) (middle 0) (middle 0)=
      I.eval [x,y] (middle 0).castSucc (middle 0).castSucc := by
    have H := congrFun (congrFun (leading_eval I [x,y]) (middle 0)) (middle 0)
    simpa [Matrix.submatrix_apply] using H.symm
  rw [←middle_singleton_diag_product I first middle last order a b ha hb,
    ←middle_singleton_diag_product I first middle last order c e hc he,side,side]
  exact p

theorem PadZeroProfile.of_unequal_middle (I : MatrixInterp 4)
    {n m : ℕ} (first : Fin n ↪ Fin 4) (middle : Fin 1 ↪ Fin 4) (last : Fin m ↪ Fin 4)
    (order : ThreeComponentOrder I first middle last) (hw : I.WeaklyOrients)
    (ne : leading I .t (middle 0) (middle 0)≠leading I .f (middle 0) (middle 0)) :
    ∃ a : PadZeroProfile, ∀ i, leading I (a.letter i) (middle 0) (middle 0)=0 := by
  let D (a : Sym) := leading I a (middle 0) (middle 0)
  have one : D .d1=0 := three_component_middle_unequal_zero I hw first middle last order ne
  have eq0 : D .t*D .d0=D .d1*D .t :=
    middle_rule_diags hw order trivial trivial trivial trivial (r:=.t0) trivial rfl rfl
  have eq2 : D .f*D .d2=D .d1*D .f :=
    middle_rule_diags hw order trivial trivial trivial trivial (r:=.f2) trivial rfl rfl
  rw [one,zero_mul] at eq0 eq2
  by_cases f : D .f=0
  · have t : D .t≠0 := by simpa only [show leading I .f (middle 0) (middle 0)=0 from f] using ne
    have a := (mul_eq_zero.mp eq0).resolve_left t
    refine ⟨.fZero,fun j=>?_⟩
    fin_cases j <;> first | exact a | exact one | exact f
  by_cases t : D .t=0
  · have c := (mul_eq_zero.mp eq2).resolve_left f
    refine ⟨.tZero,fun j=>?_⟩
    fin_cases j <;> first | exact one | exact c | exact t
  · have a := (mul_eq_zero.mp eq0).resolve_left t
    have c := (mul_eq_zero.mp eq2).resolve_left f
    refine ⟨.regular,fun j=>?_⟩
    fin_cases j <;> first | exact a | exact one | exact c

private theorem three_end_single_pad_zero (I : MatrixInterp 4)
    {n m : ℕ} {first : Fin n ↪ Fin 4} {middle : Fin 1 ↪ Fin 4} {last : Fin m ↪ Fin 4}
    (order : ThreeComponentOrder I first middle last)
    {a : Sym} (digit : IsDigit a) (z : leading I a (middle 0) (middle 0)=0)
    (l r : List Bool)
    (hr : ∀ x, word (componentMinor I first .f).mulVecLin
      ((componentMinor I first .t).mulVecLin-(componentMinor I first .f).mulVecLin) r x =0)
    (hl : ∀ x, word (componentMinor I last .f).mulVecLin
      ((componentMinor I last .t).mulVecLin-(componentMinor I last .f).mulVecLin) l x =0)
    (x : V4) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      (leading I a *ᵥ word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0 := by
  have ma : componentMinor I middle a=0 := by
    ext i j
    fin_cases i
    fin_cases j
    exact z
  have H := three_component_product_zero I first middle last order (blockMask r)
    [some ⟨a,digit⟩] (blockMask l)
    (fun y=>by simpa only [blockMask_action] using hr y)
    (fun y=>by simp [threeBlockAction,ma])
    (fun y=>by simpa only [blockMask_action] using hl y) x
  have eqE : (leading I .t-leading I .f).mulVecLin =
      (leading I .t).mulVecLin-(leading I .f).mulVecLin := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  rw [eqE]
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  simpa only [threeBlockAction,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,Option.elim_some,Matrix.mulVecLin_apply] using H

inductive FinitePairSide where | qpn | npq
  deriving DecidableEq

def FinitePairSide.left : FinitePairSide→ℕ | .qpn=>2 | .npq=>3
def FinitePairSide.right : FinitePairSide→ℕ | .qpn=>3 | .npq=>2
def FinitePairSide.cuts : FinitePairSide→List (ℕ×ℕ) | .qpn=>[(1,2)] | .npq=>[(2,1)]

def finitePairFeatures (side : FinitePairSide) (e : PadPoint) : List ((List (Fin 3) × SingletonAffineKey) × ℕ) :=
  (singletonJointAffineTerms side.left side.right side.cuts e).map (fun ⟨k,w⟩=>((e.trits,k),w))

def finitePairWord (side : FinitePairSide) (profile : PadZeroProfile) (e : PadPoint) : List Sym :=
  singletonAffineWord side.left [profile.letter (e.trits.getD 0 0)] e

private theorem finite_pair_model_of_leading (I : MatrixInterp 4) (side : FinitePairSide) (p : PadZeroProfile)
    (zero : ∀ i a b, (a,b)∈side.cuts → ∀ (x : V4) (l r : List Bool), a≤l.count true → b≤r.count true →
      word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
        (leading I (p.letter i) *ᵥ word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0) :
    PadModelFor I 5 1 (fun _=>true) (finitePairFeatures side) (finitePairWord side p) := by
  refine ⟨fun k=>singletonAffineCoeff I [p.letter (k.1.getD 0 0)] k.2,?_⟩
  intro x hx _ _
  have bits : x.prefixBits.length=side.left+side.right := by cases side <;> exact hx
  have H := singleton_affine_eval_of_leading_splits I [p.letter (x.trits.getD 0 0)] side.left side.right side.cuts
    (fun a b mem v l r hl hr=>by
      simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      exact zero _ a b mem v l r hl hr) x bits
  simpa only [finitePairFeatures,finitePairWord,valueOfTerms,List.map_map,Function.comp_def] using H

theorem qpn_nonpersistent_pad_model (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (middle last : Fin 1 ↪ Fin 4)
    (order : ThreeComponentOrder I pair middle last)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0))
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (p : PadZeroProfile) (z : ∀ i, leading I (p.letter i) (middle 0) (middle 0)=0) :
    PadModelFor I 5 1 (fun _=>true) (finitePairFeatures .qpn) (finitePairWord .qpn p) := by
  apply finite_pair_model_of_leading
  intro i a b mem x l r hl hr
  have eq : (a,b)=(1,2) := List.mem_singleton.mp mem
  injection eq with ha hb
  subst a
  subst b
  exact three_end_single_pad_zero I order (p.letter_digit i) (z i) l r
    (fun y=>LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o pair hc finite r hr) y)
    (fun y=>matching_singleton_word_zero I last matching y l hl) x

theorem npq_nonpersistent_pad_model (I : MatrixInterp 4)
    (first middle : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (order : ThreeComponentOrder I first middle pair)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0))
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (p : PadZeroProfile) (z : ∀ i, leading I (p.letter i) (middle 0) (middle 0)=0) :
    PadModelFor I 5 1 (fun _=>true) (finitePairFeatures .npq) (finitePairWord .npq p) := by
  apply finite_pair_model_of_leading
  intro i a b mem x l r hl hr
  have eq : (a,b)=(2,1) := List.mem_singleton.mp mem
  injection eq with ha hb
  subst a
  subst b
  exact three_end_single_pad_zero I order (p.letter_digit i) (z i) l r
    (fun y=>matching_singleton_word_zero I first matching y r hr)
    (fun y=>LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o pair hc finite l hl) y) x

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_nonpersistent_pad_model
#print axioms LogicUnity.Lanes.AstraC4.npq_nonpersistent_pad_model
