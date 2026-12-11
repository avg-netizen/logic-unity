import LogicUnity.Lanes.AstraC4.FinitePairDirectionalPad

/-! Keep all empty-tail offsets when a two-sided word expansion is
surrounded by different fixed pad positions. The sharp mask cut
removes only coefficients relative to their own empty-tail anchor. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private abbrev H := Fin 5→ℝ
private abbrev head (x : H) : V4 := fun i=>x i.castSucc
private abbrev hF (I : MatrixInterp 4) := (I.mat .f).mulVecLin
private abbrev hE (I : MatrixInterp 4) := (I.mat .t-I.mat .f).mulVecLin
private abbrev lF (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev lE (I : MatrixInterp 4) := (leading I .t-leading I .f).mulVecLin

private abbrev lead (I : MatrixInterp 4) (u : List Sym) := (I.eval u).submatrix Fin.castSucc Fin.castSucc

noncomputable section

/-- The coefficient of a pair of masks in the full marked split pfx. -/
def prefixedSplitCoefficient (I : MatrixInterp 4) (pfx middle suffix : List Sym)
    (l r : List Bool) : ℝ :=
  (I.eval pfx * bitTerm (I.mat .f) (I.mat .t - I.mat .f) l * I.eval middle *
    bitTerm (I.mat .f) (I.mat .t - I.mat .f) r * I.eval suffix) 0 (Fin.last 4)

private def prefixedSplitRead (I : MatrixInterp 4) (pfx middle suffix : List Sym) :
    Matrix (Fin 5) (Fin 5) ℝ →+ Matrix (Fin 5) (Fin 5) ℝ →+ ℝ where
  toFun := fun L =>
    { toFun := fun R => (I.eval pfx * L * I.eval middle * R * I.eval suffix) 0 (Fin.last 4)
      map_zero' := by simp
      map_add' := by intro R R'; simp [Matrix.mul_add, Matrix.add_mul] }
  map_zero' := by ext R; simp
  map_add' := by intro L L'; ext R; simp [Matrix.mul_add, Matrix.add_mul]

/-- Exact two-segment expansion of the original marked scalar. Both marker
matrices and the full affine columns occur inside its coefficient definition. -/
theorem prefixedSplit_value_expand (I : MatrixInterp 4) (pfx middle suffix : List Sym)
    (p q : List Bool) :
    I.eval (pfx ++ binWord p ++ middle ++ binWord q ++ suffix) 0 (Fin.last 4) =
      ((allMasks p.length).map (fun l => if fitsB l p then
        ((allMasks q.length).map (fun r => if fitsB r q then
          prefixedSplitCoefficient I pfx middle suffix l r else 0)).sum else 0)).sum := by
  have raw : I.eval (pfx ++ binWord p ++ middle ++ binWord q ++ suffix) 0 (Fin.last 4) =
      prefixedSplitRead I pfx middle suffix (I.eval (binWord p)) (I.eval (binWord q)) := by
    simp [prefixedSplitRead, I.eval_append, MatrixInterp.eval, Matrix.mul_assoc]
  rw [raw, eval_binWord, eval_binWord, map_list_sum (prefixedSplitRead I pfx middle suffix)]
  have sumApply (fs : List (Matrix (Fin 5) (Fin 5) ℝ →+ ℝ)) (x) :
      fs.sum x = (fs.map (fun f => f x)).sum := by
    induction fs with
    | nil => rfl
    | cons f fs ih => simp [ih]
  rw [sumApply]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  by_cases fitl : fitsB l p = true
  · simp only [fitl, if_true, map_list_sum, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    by_cases fitr : fitsB r q = true
    · simp [fitr, prefixedSplitRead, prefixedSplitCoefficient]
    · simp [fitr]
  · simp [fitl]

private theorem word_as_mat {n : ℕ} (F E : Matrix (Fin n) (Fin n) ℝ)
    (w : List Bool) (v : Fin n→ℝ) :
    word F.mulVecLin E.mulVecLin w v=bitTerm F E w *ᵥ v := by
  induction w with
  | nil=>simp [DifferenceSpace.word,bitTerm]
  | cons b w ih=>
    cases b <;> simp [DifferenceSpace.word_cons,bitTerm,Module.End.mul_apply,ih,Matrix.mulVec_mulVec]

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


private theorem context_on_leading (I : MatrixInterp 4) (s : List Sym) (x : H)
    (last : x (Fin.last 4)=0) :
    (I.eval s *ᵥ x) (Fin.last 4)=0 ∧ head (I.eval s *ᵥ x)=lead I s *ᵥ head x := by
  constructor
  · have row (j : Fin 5) : I.eval s (Fin.last 4) j=if j=Fin.last 4 then 1 else 0 :=
      I.eval_bottom s j
    simpa only [Matrix.mulVec,dotProduct,row,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] using last
  · funext i
    change (I.eval s *ᵥ x) i.castSucc=_
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,last,mul_zero,add_zero]
    rfl

theorem prefixed_anchored_transport (I : MatrixInterp 4) (pre mid post : List Sym)
    (l r : List Bool)
    (vanishes : ∀ x : V4,
      lead I pre *ᵥ word (lF I) (lE I) l
        (lead I mid *ᵥ word (lF I) (lE I) r (lead I post *ᵥ x))=0)
    (u v : List Sym) :
    prefixedSplitCoefficient I pre mid (post++u) l r=
      prefixedSplitCoefficient I pre mid (post++v) l r := by
  let x : H := fun i=>I.eval u i (Fin.last 4)-I.eval v i (Fin.last 4)
  have hx : x (Fin.last 4)=0 := by
    change I.eval u (Fin.last 4) (Fin.last 4)-I.eval v (Fin.last 4) (Fin.last 4)=0
    rw [I.eval_bottom,I.eval_bottom]
    simp
  let qr := I.eval post *ᵥ x
  let rr := word (hF I) (hE I) r qr
  let pc := I.eval mid *ᵥ rr
  let ll := word (hF I) (hE I) l pc
  have qx := context_on_leading I post x hx
  have rwrd := homogeneous_difference_on_leading I r qr qx.1
  have pm := context_on_leading I mid rr rwrd.1
  have lwrd := homogeneous_difference_on_leading I l pc pm.1
  have st := context_on_leading I pre ll lwrd.1
  have rrHead : head rr=word (lF I) (lE I) r (head qr) := rwrd.2
  have llHead : head ll=word (lF I) (lE I) l (head pc) := lwrd.2
  have vanish : I.eval pre *ᵥ ll=0 := by
    have H := st.2
    rw [llHead,pm.2,rrHead,qx.2,vanishes _] at H
    funext i
    refine Fin.lastCases ?_ (fun j=>congrFun H j) i
    exact st.1
  have V := congrArg (fun y : H=>y 0) vanish
  dsimp only [ll,pc,rr,qr] at V
  rw [word_as_mat,word_as_mat] at V
  let W := I.eval pre*bitTerm (I.mat .f) (I.mat .t-I.mat .f) l*I.eval mid*
    bitTerm (I.mat .f) (I.mat .t-I.mat .f) r*I.eval post
  have V' : (W *ᵥ x) 0=0 := by simpa only [W,Matrix.mulVec_mulVec,Matrix.mul_assoc,Pi.zero_apply] using V
  apply sub_eq_zero.mp
  have read (tail : List Sym) : prefixedSplitCoefficient I pre mid (post++tail) l r=
      (W*I.eval tail) 0 (Fin.last 4) := by
    simp only [prefixedSplitCoefficient,W,I.eval_append,Matrix.mul_assoc]
  rw [read,read]
  simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct,x,mul_sub,Finset.sum_sub_distrib] using V'

private def affWord (k : ℕ) (pre mid post : List Sym) (e : PadPoint) : List Sym :=
  pre++binWord (e.prefixBits.take k)++mid++binWord (e.prefixBits.drop k)++post++
    binWord e.tailBits++[.rmark]

private def prefixCoeff (I : MatrixInterp 4) (pre mid post : List Sym) : SingletonAffineKey→ℝ
  | .offset l r=>prefixedSplitCoefficient I pre mid (post++[.rmark]) l r
  | .tail t l r=>prefixedSplitCoefficient I pre mid (post++(binWord t++[.rmark])) l r -
      prefixedSplitCoefficient I pre mid (post++[.rmark]) l r

private theorem prefix_eval_of_coefficient_cuts (I : MatrixInterp 4)
    (pre mid post : List Sym) (k j : ℕ) (keepOffset keepTail : List Bool → List Bool → Bool)
    (offset_zero : ∀ l r, keepOffset l r = false →
      prefixedSplitCoefficient I pre mid (post++[.rmark]) l r = 0)
    (tail_zero : ∀ s l r, keepTail l r = false →
      prefixedSplitCoefficient I pre mid (post++(binWord s++[.rmark])) l r -
        prefixedSplitCoefficient I pre mid (post++[.rmark]) l r = 0) :
    ∀ (e : PadPoint), e.prefixBits.length = k+j → I.eval (affWord k pre mid post e) 0 4 =
      valueOfTerms (prefixCoeff I pre mid post) (affineTermsWith k j keepOffset keepTail e) := by
  let base (l r : List Bool) := prefixedSplitCoefficient I pre mid (post++[.rmark]) l r
  let gap (s l r : List Bool) :=
    prefixedSplitCoefficient I pre mid (post++(binWord s++[.rmark])) l r-base l r
  let value := prefixCoeff I pre mid post
  intro e hp
  have expansion (s : List Bool) :
      I.eval (affWord k pre mid post ⟨e.prefixBits, [], s⟩) 0 4 =
        affineMaskValue k j e.prefixBits
          (fun l r => prefixedSplitCoefficient I pre mid (post++(binWord s++[.rmark])) l r) := by
    simpa [affWord,affineMaskValue,hp,List.append_assoc] using
      prefixedSplit_value_expand I pre mid (post++(binWord s++[.rmark]))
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
  have ext : I.eval (affWord k pre mid post e) 0 4 =
      affineMaskValue k j e.prefixBits base+
        affineMaskValue k j e.prefixBits (gap e.tailBits) := by
    rw [←affineMaskValue_add]
    simpa [affWord,gap,base,add_sub_cancel_left] using expansion e.tailBits
  by_cases ht : e.tailBits=[]
  · have hgap : gap [] = 0 := by funext l r; simp [gap,base,binWord]
    have hz : affineMaskValue k j e.prefixBits 0=0 := by simp [affineMaskValue]
    rw [ht,hgap,hz,add_zero] at ext
    simpa [affineTermsWith,ht,valueOfTerms] using ext.trans offsetValue.symm
  · have hn : e.tailBits.isEmpty=false := Bool.eq_false_iff.mpr (by simpa using ht)
    rw [affineTermsWith]
    simp only [hn,Bool.false_eq_true,if_false,valueOfTerms,List.map_append,List.sum_append]
    exact ext.trans (congrArg₂ (·+·) offsetValue.symm tailValue.symm)

def directionalFeatures (k j : ℕ) (e : PadPoint) : List (ZeroNeighborKey×ℕ) :=
  (affineTermsWith k j (fun _ _=>true) alternatingKeep e).map
    (fun ⟨key,w⟩=>((e.trits,key),w))

def directionalRenderedWord (k : ℕ)
    (pre mid post : Fin 3→Fin 3→List Sym) (e : PadPoint) : List Sym :=
  let i := e.trits.getD 0 0
  let j := e.trits.getD 1 0
  affWord k (pre i j) (mid i j) (post i j) e

theorem directional_affine_model (I : MatrixInterp 4) (k j : ℕ) (len : k+j=5)
    (pre mid post : Fin 3→Fin 3→List Sym)
    (cut : ∀ i p (l r : List Bool), 1≤l.count true → 1≤r.count true → ∀ x : V4,
      lead I (pre i p) *ᵥ word (lF I) (lE I) l
        (lead I (mid i p) *ᵥ word (lF I) (lE I) r (lead I (post i p) *ᵥ x))=0) :
    PadModelFor I 5 2 (fun _=>true) (directionalFeatures k j) (directionalRenderedWord k pre mid post) := by
  refine ⟨fun a=>prefixCoeff I (pre (a.1.getD 0 0) (a.1.getD 1 0)) (mid (a.1.getD 0 0) (a.1.getD 1 0))
    (post (a.1.getD 0 0) (a.1.getD 1 0)) a.2,?_⟩
  intro e he _ _
  let i := e.trits.getD 0 0
  let p := e.trits.getD 1 0
  have goal := prefix_eval_of_coefficient_cuts I (pre i p) (mid i p) (post i p) k j (fun _ _=>true)
    alternatingKeep (by intro l r h; contradiction) (fun s l r h=>by
      have n : ¬(l.count true=0 ∨ r.count true=0) := by
        intro z
        have H : alternatingKeep l r=true := by simp [alternatingKeep,z]
        rw [H] at h
        contradiction
      exact sub_eq_zero.mpr (prefixed_anchored_transport I _ _ _ l r (cut i p l r (by omega) (by omega)) _ _))
    e (len.symm ▸ he)
  simpa only [directionalRenderedWord,directionalFeatures,valueOfTerms,List.map_map,Function.comp_def,i,p] using goal

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.directional_affine_model
