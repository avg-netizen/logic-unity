import LogicUnity.Lanes.AstraC4.FinitePairTritAffineSharing

/-! Exact affine model for the nonmatching regular finite end pair.
Its two adjacent letters are the middle singleton's zero letter
and a freely varying trit on the end pair's side. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

noncomputable section

def regularFiniteSymbols (side : FinitePairSide) (P : PadZeroProfile) (s : List (Fin 3)) : List Sym :=
  match side with
  | .qpn => [P.letter (s.getD 0 0),tritSym (s.getD 1 0)]
  | .npq => [tritSym (s.getD 0 0),P.letter (s.getD 1 0)]

def regularFiniteTag (side : FinitePairSide) (s : List (Fin 3)) (key : SingletonAffineKey) :
    List (Fin 3) :=
  let share := match key with
    | .offset l r => decide (1≤l.count true ∧ 2≤r.count true)
    | .tail _ l r => decide (1≤l.count true ∧ 1≤r.count true)
  if share then
    match side with | .qpn => [s.getD 0 0,0] | .npq => [0,s.getD 1 0]
  else s

def regularFiniteFeatures (side : FinitePairSide) (k j : ℕ) (e : PadPoint) :
    List ((List (Fin 3) × SingletonAffineKey) × ℕ) :=
  (singletonJointAffineTerms k j side.cuts e).map
    (fun ⟨key,w⟩=>((regularFiniteTag side e.trits key,key),w))

def regularFiniteWord (side : FinitePairSide) (k : ℕ) (P : PadZeroProfile) (e : PadPoint) : List Sym :=
  singletonAffineWord k (regularFiniteSymbols side P e.trits) e

private theorem two_pad_leading_zero (I : MatrixInterp 4)
    {n m : ℕ} {first : Fin n ↪ Fin 4} {middle : Fin 1 ↪ Fin 4} {last : Fin m ↪ Fin 4}
    (ord : ThreeComponentOrder I first middle last)
    {a b : Sym} (ad : IsDigit a) (bd : IsDigit b)
    (zero : leading I a (middle 0) (middle 0)=0 ∨ leading I b (middle 0) (middle 0)=0)
    (l r : List Bool)
    (hr : ∀ x, word (componentMinor I first .f).mulVecLin
      ((componentMinor I first .t).mulVecLin-(componentMinor I first .f).mulVecLin) r x=0)
    (hl : ∀ x, word (componentMinor I last .f).mulVecLin
      ((componentMinor I last .t).mulVecLin-(componentMinor I last .f).mulVecLin) l x=0)
    (x : V4) :
    word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
      ((leading I a * leading I b) *ᵥ
        word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0 := by
  have zm {s} (z : leading I s (middle 0) (middle 0)=0) : componentMinor I middle s=0 := by
    ext i j
    fin_cases i
    fin_cases j
    exact z
  have H := three_component_product_zero I first middle last ord (blockMask r)
    [some ⟨a,ad⟩,some ⟨b,bd⟩] (blockMask l)
    (fun y=>by simpa only [blockMask_action] using hr y)
    (fun y=>by
      rcases zero with za|zb
      · simp [threeBlockAction,zm za]
      · simp [threeBlockAction,zm zb])
    (fun y=>by simpa only [blockMask_action] using hl y) x
  have eqE : (leading I .t-leading I .f).mulVecLin =
      (leading I .t).mulVecLin-(leading I .f).mulVecLin := by
    apply LinearMap.ext
    intro y
    exact Matrix.sub_mulVec (leading I .t) (leading I .f) y
  rw [eqE]
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  simpa only [threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Option.elim_some,mul_one,Module.End.mul_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec] using H

private theorem model_of_share (I : MatrixInterp 4) (side : FinitePairSide)
    (k j : ℕ) (sz : k+j=5) (P : PadZeroProfile)
    (zero : ∀ s a b, (a,b)∈side.cuts → ∀ (x : V4) (l r : List Bool),
      a≤l.count true → b≤r.count true →
      word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
        ((I.eval (regularFiniteSymbols side P s)).submatrix Fin.castSucc Fin.castSucc *ᵥ
          word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0)
    (share : ∀ s key, singletonAffineCoeff I (regularFiniteSymbols side P
      (regularFiniteTag side s key)) key=singletonAffineCoeff I (regularFiniteSymbols side P s) key) :
    PadModelFor I 5 2 (fun _=>true) (regularFiniteFeatures side k j) (regularFiniteWord side k P) := by
  refine ⟨fun key=>singletonAffineCoeff I (regularFiniteSymbols side P key.1) key.2,?_⟩
  intro e h _ _
  have hh : e.prefixBits.length=k+j := sz.symm ▸ h
  have E := singleton_affine_eval_of_leading_splits I (regularFiniteSymbols side P e.trits)
    k j side.cuts (zero e.trits) e hh
  rw [regularFiniteWord,E]
  simp only [regularFiniteFeatures,valueOfTerms,List.map_map,Function.comp_def,share]

theorem qpn_regular_finite_shared_pad_model (I : MatrixInterp 4) (k j : ℕ) (sz : k+j=5)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4)
    (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0))
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (sharing : TritWordSharing I pair) (P : PadZeroProfile)
    (zp : ∀ i, leading I (P.letter i) (mid 0) (mid 0)=0) :
    PadModelFor I 5 2 (fun _=>true) (regularFiniteFeatures .qpn k j) (regularFiniteWord .qpn k P) := by
  apply model_of_share I .qpn k j sz P
  · intro s a b mem x l r ha hb
    obtain ⟨rfl,rfl⟩ : a=1 ∧ b=2 := by simpa [FinitePairSide.cuts] using mem
    have d : IsDigit (tritSym (s.getD 1 0)) := by generalize s.getD 1 0=i; fin_cases i <;> trivial
    simpa only [regularFiniteSymbols,leading_eval,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one] using two_pad_leading_zero I ord (P.letter_digit _) d (Or.inl (zp _)) l r
      (fun y=>LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o pair hc finite r hb) y)
      (fun y=>matching_singleton_word_zero I last matching y l ha) x
  · intro s key
    cases key with
    | offset l r=>
      by_cases h : 1≤l.count true ∧ 2≤r.count true
      · simpa [regularFiniteTag,regularFiniteSymbols,singletonAffineCoeff,h] using
          (qpn_finite_trit_pad_full_share I pair mid last ord sharing matching
            (P.letter_digit (s.getD 0 0)) (zp _) 0 (s.getD 1 0) l r h.1).2 h.2 [.rmark]
      · have dh : decide (1≤l.count true ∧ 2≤r.count true)=false := decide_eq_false h
        simp only [regularFiniteTag,dh,Bool.false_eq_true,if_false]
    | tail t l r=>
      by_cases h : 1≤l.count true ∧ 1≤r.count true
      · simpa [regularFiniteTag,regularFiniteSymbols,singletonAffineCoeff,h] using
          (qpn_finite_trit_pad_full_share I pair mid last ord sharing matching
            (P.letter_digit (s.getD 0 0)) (zp _) 0 (s.getD 1 0) l r h.1).1 h.2 (binWord t++[.rmark]) [.rmark]
      · have dh : decide (1≤l.count true ∧ 1≤r.count true)=false := decide_eq_false h
        simp only [regularFiniteTag,dh,Bool.false_eq_true,if_false]

theorem npq_regular_finite_shared_pad_model (I : MatrixInterp 4) (k j : ℕ) (sz : k+j=5)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0))
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (sharing : TritWordSharing I pair) (P : PadZeroProfile)
    (zp : ∀ i, leading I (P.letter i) (mid 0) (mid 0)=0) :
    PadModelFor I 5 2 (fun _=>true) (regularFiniteFeatures .npq k j) (regularFiniteWord .npq k P) := by
  apply model_of_share I .npq k j sz P
  · intro s a b mem x l r ha hb
    obtain ⟨rfl,rfl⟩ : a=2 ∧ b=1 := by simpa [FinitePairSide.cuts] using mem
    have d : IsDigit (tritSym (s.getD 0 0)) := by generalize s.getD 0 0=i; fin_cases i <;> trivial
    simpa only [regularFiniteSymbols,leading_eval,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one] using two_pad_leading_zero I ord d (P.letter_digit _) (Or.inr (zp _)) l r
      (fun y=>matching_singleton_word_zero I first matching y r hb)
      (fun y=>LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o pair hc finite l ha) y) x
  · intro s key
    cases key with
    | offset l r=>
      by_cases h : 1≤l.count true ∧ 2≤r.count true
      · simpa [regularFiniteTag,regularFiniteSymbols,singletonAffineCoeff,h] using
          (npq_finite_trit_pad_full_share I first mid pair ord sharing matching
            (P.letter_digit (s.getD 1 0)) (zp _) 0 (s.getD 0 0) l r h.1).2 h.2 [.rmark]
      · have dh : decide (1≤l.count true ∧ 2≤r.count true)=false := decide_eq_false h
        simp only [regularFiniteTag,dh,Bool.false_eq_true,if_false]
    | tail t l r=>
      by_cases h : 1≤l.count true ∧ 1≤r.count true
      · simpa [regularFiniteTag,regularFiniteSymbols,singletonAffineCoeff,h] using
          (npq_finite_trit_pad_full_share I first mid pair ord sharing matching
            (P.letter_digit (s.getD 1 0)) (zp _) 0 (s.getD 0 0) l r h.1).1 h.2 (binWord t++[.rmark]) [.rmark]
      · have dh : decide (1≤l.count true ∧ 1≤r.count true)=false := decide_eq_false h
        simp only [regularFiniteTag,dh,Bool.false_eq_true,if_false]

end
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_regular_finite_shared_pad_model
#print axioms LogicUnity.Lanes.AstraC4.npq_regular_finite_shared_pad_model
