import LogicUnity.Lanes.AstraC4.DirectionalFiniteAffineModel

/-! When the adjacent direction does not clear a finite singular
pair, put either binary pad on the opposite side of its masked
binary word. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

private abbrev F (I : MatrixInterp 4) := (leading I .f).mulVecLin
private abbrev D (I : MatrixInterp 4) := (leading I .t-leading I .f).mulVecLin
private abbrev Q (I : MatrixInterp 4) (e : Fin 2 ↪ Fin 4) (s : Sym) := (componentMinor I e s).mulVecLin

private theorem diff (I : MatrixInterp 4) :
    D I=(leading I .t).mulVecLin-F I :=
  LinearMap.ext fun y=>Matrix.sub_mulVec (leading I .t) (leading I .f) y

private theorem zero_minor {I : MatrixInterp 4} {mid : Fin 1 ↪ Fin 4}
    {p : Sym} (zp : leading I p (mid 0) (mid 0)=0) : componentMinor I mid p=0 := by
  ext i j
  fin_cases i
  fin_cases j
  exact zp

def directionalBinaryLetter (i : Fin 3) : Sym := if i=0 then .f else .t

private theorem directionalBinaryLetter_digit (i : Fin 3) : IsDigit (directionalBinaryLetter i) := by
  unfold directionalBinaryLetter
  split <;> trivial

private theorem directionalBinaryLetter_right (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4)
    (i : Fin 3)
    (right : (Q I pair .t-Q I pair .f)*Q I pair .f=0)
    (sq : (Q I pair .t-Q I pair .f)*(Q I pair .t-Q I pair .f)=0) :
    (Q I pair .t-Q I pair .f)*Q I pair (directionalBinaryLetter i)=0 := by
  by_cases e : i=0
  · simpa [directionalBinaryLetter,e] using right
  · have EQ : Q I pair .t=Q I pair .f+(Q I pair .t-Q I pair .f) := by abel
    rw [directionalBinaryLetter,if_neg e]
    conv_lhs => arg 2; rw [EQ]
    rw [mul_add,right,sq,zero_add]

private theorem directionalBinaryLetter_left (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4)
    (i : Fin 3)
    (left : Q I pair .f*(Q I pair .t-Q I pair .f)=0)
    (sq : (Q I pair .t-Q I pair .f)*(Q I pair .t-Q I pair .f)=0) :
    Q I pair (directionalBinaryLetter i)*(Q I pair .t-Q I pair .f)=0 := by
  by_cases e : i=0
  · simpa [directionalBinaryLetter,e] using left
  · have EQ : Q I pair .t=Q I pair .f+(Q I pair .t-Q I pair .f) := by abel
    rw [directionalBinaryLetter,if_neg e]
    conv_lhs => arg 1; rw [EQ]
    rw [add_mul,left,sq,zero_add]

theorem qpn_directional_right_leading_zero (I : MatrixInterp 4)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4) (ord : ThreeComponentOrder I pair mid last)
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q : Fin 3)
    (right : (Q I pair .t-Q I pair .f)*Q I pair .f=0)
    (sq : (Q I pair .t-Q I pair .f)*(Q I pair .t-Q I pair .f)=0)
    (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) (x : V4) :
    word (F I) (D I) l (leading I p *ᵥ word (F I) (D I) r (leading I (directionalBinaryLetter q) *ᵥ x))=0 := by
  let A : ThreeBlockFactor := some ⟨p,digit⟩
  let B : ThreeBlockFactor := some ⟨directionalBinaryLetter q,directionalBinaryLetter_digit q⟩
  have E := directionalBinaryLetter_right I pair q right sq
  have H := three_component_product_zero I pair mid last ord (blockMask r++[B]) [A] (blockMask l)
    (fun y=>by
      simp only [block_action_append,blockMask_action,Module.End.mul_apply]
      have Z := LinearMap.congr_fun (right_pad_word_zero right sq E r hr) y
      simpa only [B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        Option.elim_some,Module.End.mul_apply,LinearMap.zero_apply] using Z)
    (fun y=>by simp [A,threeBlockAction,zero_minor zp])
    (fun y=>by simpa only [blockMask_action] using matching_singleton_word_zero I last matching y l hl) x
  rw [diff]
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  simpa only [A,B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Option.elim_some,Matrix.mulVecLin_apply] using H

theorem npq_directional_left_leading_zero (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4) (ord : ThreeComponentOrder I first mid pair)
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    {p : Sym} (digit : IsDigit p) (zp : leading I p (mid 0) (mid 0)=0)
    (q : Fin 3)
    (left : Q I pair .f*(Q I pair .t-Q I pair .f)=0)
    (sq : (Q I pair .t-Q I pair .f)*(Q I pair .t-Q I pair .f)=0)
    (l r : List Bool) (hl : 1≤l.count true) (hr : 1≤r.count true) (x : V4) :
    leading I (directionalBinaryLetter q) *ᵥ word (F I) (D I) l (leading I p *ᵥ word (F I) (D I) r x)=0 := by
  let A : ThreeBlockFactor := some ⟨p,digit⟩
  let B : ThreeBlockFactor := some ⟨directionalBinaryLetter q,directionalBinaryLetter_digit q⟩
  have E := directionalBinaryLetter_left I pair q left sq
  have H := three_component_product_zero I first mid pair ord (blockMask r) [A] ([B]++blockMask l)
    (fun y=>by simpa only [blockMask_action] using matching_singleton_word_zero I first matching y r hr)
    (fun y=>by simp [A,threeBlockAction,zero_minor zp])
    (fun y=>by
      simp only [block_action_append,blockMask_action,Module.End.mul_apply]
      have Z := LinearMap.congr_fun (left_pad_word_zero left sq E l hl) y
      simpa only [B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        Option.elim_some,Module.End.mul_apply,LinearMap.zero_apply] using Z) x
  rw [diff]
  simp only [block_action_append,blockMask_action,Module.End.mul_apply] at H
  simpa only [A,B,threeBlockAction,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Option.elim_some,Matrix.mulVecLin_apply] using H

inductive DirectionalFiniteSide where | qpn | npq
  deriving DecidableEq

def DirectionalFiniteSide.word (side : DirectionalFiniteSide) (k : ℕ) (a : PadZeroProfile) :
    PadPoint→List Sym :=
  match side with
  | .qpn=>directionalRenderedWord k (fun _ _=>[.lmark]) (fun i _=>[a.letter i])
      (fun _ j=>[directionalBinaryLetter j])
  | .npq=>directionalRenderedWord k (fun i _=>[.lmark,directionalBinaryLetter i])
      (fun _ j=>[a.letter j]) (fun _ _=>[])

theorem qpn_directional_right_affine_model (I : MatrixInterp 4)
    (k j : ℕ) (len : k+j=5)
    (pair : Fin 2 ↪ Fin 4) (mid last : Fin 1 ↪ Fin 4) (ord : ThreeComponentOrder I pair mid last)
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (a : PadZeroProfile) (za : ∀ i, leading I (a.letter i) (mid 0) (mid 0)=0)
    (right : (Q I pair .t-Q I pair .f)*Q I pair .f=0)
    (sq : (Q I pair .t-Q I pair .f)*(Q I pair .t-Q I pair .f)=0) :
    PadModelFor I 5 2 (fun _=>true) (directionalFeatures k j) (DirectionalFiniteSide.qpn.word k a) := by
  unfold DirectionalFiniteSide.word
  apply directional_affine_model I k j len
  intro i p l r hl hr x
  simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [qpn_directional_right_leading_zero I pair mid last ord matching (a.letter_digit i)
    (za i) p right sq l r hl hr x,Matrix.mulVec_zero]

theorem npq_directional_left_affine_model (I : MatrixInterp 4)
    (k j : ℕ) (len : k+j=5)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4) (ord : ThreeComponentOrder I first mid pair)
    (matching : leading I .t (first 0) (first 0)=leading I .f (first 0) (first 0))
    (a : PadZeroProfile) (za : ∀ i, leading I (a.letter i) (mid 0) (mid 0)=0)
    (left : Q I pair .f*(Q I pair .t-Q I pair .f)=0)
    (sq : (Q I pair .t-Q I pair .f)*(Q I pair .t-Q I pair .f)=0) :
    PadModelFor I 5 2 (fun _=>true) (directionalFeatures k j) (DirectionalFiniteSide.npq.word k a) := by
  unfold DirectionalFiniteSide.word
  apply directional_affine_model I k j len
  intro i p l r hl hr x
  simp only [leading_eval,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Matrix.one_mulVec,
    ←Matrix.mulVec_mulVec]
  rw [npq_directional_left_leading_zero I first mid pair ord matching (a.letter_digit p)
    (za p) i left sq l r hl hr x,Matrix.mulVec_zero]

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.qpn_directional_right_affine_model
#print axioms LogicUnity.Lanes.AstraC4.npq_directional_left_affine_model
