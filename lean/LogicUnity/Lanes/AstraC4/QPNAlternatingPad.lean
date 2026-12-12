import LogicUnity.Lanes.AstraC4.SingularPairEndPad

/-! An actual persistent first pair can reuse every interleaved
NPNP affine certificate. The right pad is applied before the right
binary difference word; both offsets and markers are left intact. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private abbrev H := Fin 5→ℝ
private abbrev head (x : H) : V4 := fun i=>x i.castSucc
private abbrev hF (I : MatrixInterp 4) := (I.mat .f).mulVecLin
private abbrev hE (I : MatrixInterp 4) := (I.mat .t-I.mat .f).mulVecLin
private abbrev lF (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev lE (I : MatrixInterp 4) := (leading I .t-leading I .f).mulVecLin

private theorem pad_on_leading (I : MatrixInterp 4) (s : Sym) (x : H)
    (last : x (Fin.last 4)=0) :
    (I.mat s *ᵥ x) (Fin.last 4)=0 ∧ head (I.mat s *ᵥ x)=leading I s *ᵥ head x := by
  constructor
  · simpa only [Matrix.mulVec,dotProduct,I.bottom_row,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] using last
  · funext i
    change (I.mat s *ᵥ x) i.castSucc=_
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,last,mul_zero,add_zero]
    rfl

private theorem word_as_mat {n : ℕ} (F E : Matrix (Fin n) (Fin n) ℝ)
    (w : List Bool) (v : Fin n→ℝ) :
    word F.mulVecLin E.mulVecLin w v=bitTerm F E w *ᵥ v := by
  induction w with
  | nil=>simp [DifferenceSpace.word,bitTerm]
  | cons b w ih=>
    cases b <;> simp [DifferenceSpace.word_cons,bitTerm,Module.End.mul_apply,ih,Matrix.mulVec_mulVec]

private theorem interleaved_anchored_transport (I : MatrixInterp 4) (p q : Sym)
    (l r : List Bool)
    (vanishes : ∀ x : V4, word (lF I) (lE I) l
      (leading I p *ᵥ word (lF I) (lE I) r (leading I q *ᵥ x))=0)
    (u v : List Sym) :
    fullSplitCoefficient I [p] (.cons q u) l r=
      fullSplitCoefficient I [p] (.cons q v) l r := by
  let x : H := fun i=>I.eval u i (Fin.last 4)-I.eval v i (Fin.last 4)
  have hx : x (Fin.last 4)=0 := by
    change I.eval u (Fin.last 4) (Fin.last 4)-I.eval v (Fin.last 4) (Fin.last 4)=0
    rw [I.eval_bottom,I.eval_bottom]
    simp
  have qx := pad_on_leading I q x hx
  have rr := homogeneous_difference_on_leading I r (I.mat q *ᵥ x) qx.1
  have rrHead := rr.2
  change head (word (hF I) (hE I) r (I.mat q *ᵥ x))=
    word (lF I) (lE I) r (head (I.mat q *ᵥ x)) at rrHead
  have pp := pad_on_leading I p _ rr.1
  have ll := homogeneous_difference_on_leading I l _ pp.1
  have L := ll.2
  change head (word (hF I) (hE I) l (I.mat p *ᵥ word (hF I) (hE I) r (I.mat q *ᵥ x)))=
    word (lF I) (lE I) l (head (I.mat p *ᵥ word (hF I) (hE I) r (I.mat q *ᵥ x))) at L
  rw [pp.2,rrHead,qx.2,vanishes _] at L
  have vanish : word (hF I) (hE I) l (I.mat p *ᵥ word (hF I) (hE I) r (I.mat q *ᵥ x))=0 := by
    funext i
    refine Fin.lastCases ?_ (fun j=>congrFun L j) i
    exact ll.1
  have V := congrArg (fun y : H=>(I.mat .lmark *ᵥ y) 0) vanish
  rw [word_as_mat,word_as_mat] at V
  simp only [Matrix.mulVec_zero,Pi.zero_apply] at V
  let W := I.mat .lmark*bitTerm (I.mat .f) (I.mat .t-I.mat .f) l*I.mat p*
    bitTerm (I.mat .f) (I.mat .t-I.mat .f) r*I.mat q
  have V' : (W *ᵥ x) 0=0 := by simpa only [W,Matrix.mulVec_mulVec,Matrix.mul_assoc] using V
  apply sub_eq_zero.mp
  have read (tail : List Sym) : fullSplitCoefficient I [p] (q::tail) l r=
      (W*I.eval tail) 0 (Fin.last 4) := by
    simp [fullSplitCoefficient,W,MatrixInterp.eval,Matrix.mul_assoc]
  rw [read,read]
  simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,x,mul_sub,Finset.sum_sub_distrib] using V'

private def alternatingKeep (l r : List Bool) : Bool :=
  decide (l.count true=0 ∨ r.count true=0)

private def affineMaskTerms {κ : Type} (k j : ℕ) (keep : List Bool → List Bool → Bool)
    (p : List Bool)
    (key : List Bool → List Bool → κ) : List (κ × ℕ) :=
  (allMasks k).flatMap fun l => (allMasks j).flatMap fun r =>
    if fitsB l (p.take k) && fitsB r (p.drop k) && keep l r then
      [(key l r, 1)] else []

private def affineTermsWith (k j : ℕ) (offset tail : List Bool → List Bool → Bool)
    (e : PadPoint) : List (SingletonAffineKey × ℕ) :=
  affineMaskTerms k j offset e.prefixBits .offset ++
    if e.tailBits.isEmpty then [] else
      affineMaskTerms k j tail e.prefixBits (.tail e.tailBits)


private abbrev LocalAlternatingPadKey := List (Fin 3) × SingletonAffineKey

private def transportedAltFeatures (e : PadPoint) : List (LocalAlternatingPadKey × ℕ) :=
  (affineTermsWith 2 3 (fun _ _=>true) alternatingKeep e).map
    (fun ⟨key,w⟩=>((e.trits,key),w))

private def alternatingWord (k : ℕ) (p q : Sym) (e : PadPoint) : List Sym :=
  [.lmark]++binWord (e.prefixBits.take k)++[p]++binWord (e.prefixBits.drop k)++
    [q]++binWord e.tailBits++[.rmark]

private def transportedAltWord (a b : PadZeroProfile) (e : PadPoint) : List Sym :=
  alternatingWord 2 (a.letter (e.trits.getD 0 0)) (b.letter (e.trits.getD 1 0)) e

noncomputable section

private def affineMaskValue (k j : ℕ) (p : List Bool)
    (f : List Bool → List Bool → ℝ) : ℝ :=
  ((allMasks k).map fun l => if fitsB l (p.take k) then
    ((allMasks j).map fun r => if fitsB r (p.drop k) then f l r else 0).sum else 0).sum

private theorem value_flatMap {α κ : Type} (v : κ → ℝ) (xs : List α)
    (f : α → List (κ × ℕ)) :
    valueOfTerms v (xs.flatMap f) = (xs.map fun x => valueOfTerms v (f x)).sum := by
  induction xs with
  | nil => simp [valueOfTerms]
  | cons x xs ih =>
    simp only [List.flatMap_cons, valueOfTerms, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem affineMaskTerms_value {κ : Type} (k j : ℕ)
    (keep : List Bool → List Bool → Bool) (p : List Bool)
    (key : List Bool → List Bool → κ) (v : κ → ℝ)
    (zero : ∀ l r, keep l r = false → v (key l r) = 0) :
    valueOfTerms v (affineMaskTerms k j keep p key) =
      affineMaskValue k j p (fun l r => v (key l r)) := by
  unfold affineMaskTerms affineMaskValue
  rw [value_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  rw [value_flatMap]
  by_cases hl : fitsB l (p.take k) = true
  · simp only [hl, if_true, Bool.true_and]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    by_cases hr : fitsB r (p.drop k) = true
    · simp only [hr, if_true, Bool.true_and]
      by_cases hk : keep l r = true
      · simp [hk, valueOfTerms]
      · simp [hk, valueOfTerms, zero l r (Bool.eq_false_iff.mpr hk)]
    · simp [hr, valueOfTerms]
  · simp [hl, valueOfTerms]

private theorem affineMaskValue_add (k j : ℕ) (p : List Bool)
    (f g : List Bool → List Bool → ℝ) :
    affineMaskValue k j p (fun l r => f l r + g l r) =
      affineMaskValue k j p f + affineMaskValue k j p g := by
  unfold affineMaskValue
  have inner (l : List Bool) :
      ((allMasks j).map fun r => if fitsB r (p.drop k) then f l r + g l r else 0).sum =
        ((allMasks j).map fun r => if fitsB r (p.drop k) then f l r else 0).sum +
        ((allMasks j).map fun r => if fitsB r (p.drop k) then g l r else 0).sum := by
    rw [← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro r _
    split <;> simp
  simp_rw [inner]
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro l _
  split <;> simp


private def alternatingCoeff (I : MatrixInterp 4) (p q : Sym) : SingletonAffineKey→ℝ
  | .offset l r=>fullSplitCoefficient I [p] [q,.rmark] l r
  | .tail t l r=>fullSplitCoefficient I [p] (q::(binWord t++[.rmark])) l r -
      fullSplitCoefficient I [p] [q,.rmark] l r

private theorem alternating_eval_of_coefficient_cuts (I : MatrixInterp 4)
    (p q : Sym) (k j : ℕ) (keepOffset keepTail : List Bool → List Bool → Bool)
    (offset_zero : ∀ l r, keepOffset l r = false →
      fullSplitCoefficient I [p] [q,.rmark] l r = 0)
    (tail_zero : ∀ s l r, keepTail l r = false →
      fullSplitCoefficient I [p] (q::(binWord s ++ [.rmark])) l r -
        fullSplitCoefficient I [p] [q,.rmark] l r = 0) :
    ∀ (e : PadPoint), e.prefixBits.length = k+j → I.eval (alternatingWord k p q e) 0 4 =
      valueOfTerms (alternatingCoeff I p q) (affineTermsWith k j keepOffset keepTail e) := by
  let base (l r : List Bool) := fullSplitCoefficient I [p] [q,.rmark] l r
  let gap (s l r : List Bool) :=
    fullSplitCoefficient I [p] (q::(binWord s ++ [.rmark])) l r - base l r
  let value := alternatingCoeff I p q
  intro e hp
  have expansion (s : List Bool) :
      I.eval (alternatingWord k p q ⟨e.prefixBits, [], s⟩) 0 4 =
        affineMaskValue k j e.prefixBits
          (fun l r => fullSplitCoefficient I [p] (q::(binWord s ++ [.rmark])) l r) := by
    simpa [alternatingWord, affineMaskValue, hp, List.append_assoc] using
      fullSplit_value_expand I [p] (q::(binWord s ++ [.rmark]))
        (e.prefixBits.take k) (e.prefixBits.drop k)
  have offsetValue : valueOfTerms value
      (affineMaskTerms k j keepOffset e.prefixBits .offset) =
        affineMaskValue k j e.prefixBits base := by
    apply affineMaskTerms_value
    exact offset_zero
  have tailValue : valueOfTerms value
      (affineMaskTerms k j keepTail e.prefixBits (.tail e.tailBits)) =
        affineMaskValue k j e.prefixBits (gap e.tailBits) := by
    apply affineMaskTerms_value
    exact tail_zero e.tailBits
  have ext : I.eval (alternatingWord k p q e) 0 4 =
      affineMaskValue k j e.prefixBits base +
        affineMaskValue k j e.prefixBits (gap e.tailBits) := by
    rw [← affineMaskValue_add]
    simpa [alternatingWord, gap, base, add_sub_cancel_left] using expansion e.tailBits
  by_cases ht : e.tailBits = []
  · have hgap : gap [] = 0 := by funext l r; simp [gap, base, binWord]
    have hz : affineMaskValue k j e.prefixBits 0 = 0 := by simp [affineMaskValue]
    rw [ht, hgap, hz, add_zero] at ext
    simpa [affineTermsWith, ht, valueOfTerms] using ext.trans offsetValue.symm
  · have hn : e.tailBits.isEmpty = false := Bool.eq_false_iff.mpr (by simpa using ht)
    rw [affineTermsWith]
    simp only [hn, Bool.false_eq_true, if_false, valueOfTerms, List.map_append, List.sum_append]
    exact ext.trans (congrArg₂ (· + ·) offsetValue.symm tailValue.symm)


private theorem qpn_interleaved_leading_zero (I : MatrixInterp 4)
    {pair : Fin 2 ↪ Fin 4} {mid last : Fin 1 ↪ Fin 4}
    (ord : ThreeComponentOrder I pair mid last) {p q : Sym}
    (dp : IsDigit p) (dq : IsDigit q) (zp : leading I p (mid 0) (mid 0)=0)
    (matchLast : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (pad : EndPairPad I pair q)
    (x : V4) (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) :
    word (lF I) (lE I) l (leading I p *ᵥ word (lF I) (lE I) r (leading I q *ᵥ x))=0 := by
  let A : ThreeBlockFactor := some ⟨p,dp⟩
  let B : ThreeBlockFactor := some ⟨q,dq⟩
  have z : componentMinor I mid p=0 := by
    ext i j
    fin_cases i
    fin_cases j
    exact zp
  have H := three_component_product_zero I pair mid last ord (blockMask r++[B]) [A] (blockMask l)
    (fun y=>by
      simp only [block_action_append,blockMask_action,Module.End.mul_apply]
      simpa only [B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,Option.elim_some] using word_right_pad_zero _ _ _ pad.1 pad.2.1 r hr y)
    (fun y=>by simp [A,threeBlockAction,z])
    (fun y=>by simpa only [blockMask_action] using matching_singleton_word_zero I last matchLast y l hl) x
  have diff : lE I=(leading I .t).mulVecLin-lF I := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  rw [diff]
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  simpa only [A,B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Option.elim_some,Matrix.mulVecLin_apply] using H

theorem qpn_persistent_interleaved_model (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4) (order : ThreeComponentOrder I pair mid last)
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (a b : PadZeroProfile)
    (za : ∀ i, leading I (a.letter i) (mid 0) (mid 0)=0)
    (zb : ∀ i, EndPairPad I pair (b.letter i)) :
    PadModelFor I 5 2 (fun _=>true) alternatingPadFeatures (alternatingPadWord a b) := by
  change PadModelFor I 5 2 (fun _=>true) transportedAltFeatures (transportedAltWord a b)
  refine ⟨fun k=>alternatingCoeff I (a.letter (k.1.getD 0 0)) (b.letter (k.1.getD 1 0)) k.2,?_⟩
  intro x hx _ _
  let i := x.trits.getD 0 0
  let j := x.trits.getD 1 0
  have E := alternating_eval_of_coefficient_cuts I (a.letter i) (b.letter j) 2 3 (fun _ _=>true)
    alternatingKeep (by intro l r h; contradiction)
    (fun s l r h=>by
      have m : 1≤l.count true ∧ 1≤r.count true := by
        have F : ¬(l.count true=0 ∨ r.count true=0) := by
          intro hh
          have pos : alternatingKeep l r=true := by simp [alternatingKeep,hh]
          rw [pos] at h
          contradiction
        constructor <;> omega
      exact sub_eq_zero.mpr (interleaved_anchored_transport I _ _ l r
        (fun y=>qpn_interleaved_leading_zero I order (a.letter_digit i) (b.letter_digit j)
          (za i) matching (zb j) y l r m.1 m.2) _ _))
    x hx
  simpa only [transportedAltFeatures,transportedAltWord,valueOfTerms,List.map_map,Function.comp_def,i,j] using E

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_persistent_interleaved_model
