import LogicUnity.Lanes.AstraC4.FiniteEndPadPaletteModel
import LogicUnity.Lanes.AstraC4.FinitePairTritAffineSharing

/-! The regular finite QPN end pair may use all five digits on its
adjacent pad. Ternary and binary sharing are separate classes;
only mixed masks may merge any of these labels. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix DifferenceSpace

namespace QPNFullPalette

def digit (a b : Fin 3) : Sym :=
  if a=0 then tritSym b else if a=1 ∧ b=0 then .f else if a=1 ∧ b=1 then .t else .d0

def rep (a b : Fin 3) : Fin 3 :=
  if a=1 ∧ (b=0 ∨ b=1) then 1 else 0

theorem digit_ok (a b : Fin 3) : IsDigit (digit a b) := by
  fin_cases a <;> fin_cases b <;> simp [digit,tritSym,IsDigit]

def symbols (P : PadZeroProfile) (s : List (Fin 3)) : List Sym :=
  [P.letter (s.getD 0 0),digit (s.getD 1 0) (s.getD 2 0)]

def tag (s : List (Fin 3)) (key : SingletonAffineKey) : List (Fin 3) :=
  let shared := match key with
    | .offset l r => decide (1≤l.count true ∧ 2≤r.count true)
    | .tail _ l r => decide (1≤l.count true ∧ 1≤r.count true)
  if shared then [s.getD 0 0,rep (s.getD 1 0) (s.getD 2 0),0] else s

def features (k j : ℕ) (e : PadPoint) : List ((List (Fin 3) × SingletonAffineKey) × ℕ) :=
  (singletonJointAffineTerms k j FinitePairSide.qpn.cuts e).map
    (fun ⟨key,w⟩=>((tag e.trits key,key),w))

def padWord (k : ℕ) (P : PadZeroProfile) (e : PadPoint) : List Sym :=
  singletonAffineWord k (symbols P e.trits) e

theorem digit_share (I : MatrixInterp 4) (pair : Fin 2 ↪ Fin 4)
    (trits : TritWordSharing I pair) (binary : DigitWordSharing I pair .f .t) (a b : Fin 3) :
    DigitWordSharing I pair (digit (rep a b) 0) (digit a b) := by
  have R (c : Sym) : DigitWordSharing I pair c c := fun _ _=>⟨rfl,rfl⟩
  fin_cases a <;> fin_cases b <;> simp [digit,rep,tritSym] <;>
    first
    | exact R _
    | exact binary
    | exact fun w h=>trits w h 0 1
    | exact fun w h=>trits w h 0 2

theorem model (I : MatrixInterp 4) (k j : ℕ) (pair : Fin 2 ↪ Fin 4)
    (mid last : Fin 1 ↪ Fin 4) (ord : ThreeComponentOrder I pair mid last) (o : Fin 4)
    (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0))
    (matching : leading I .t (last 0) (last 0)=leading I .f (last 0) (last 0))
    (trits : TritWordSharing I pair) (P : PadZeroProfile)
    (zp : ∀ i, leading I (P.letter i) (mid 0) (mid 0)=0) :
    PadModelFor I (k+j) 3 (fun _=>true) (features k j) (padWord k P) := by
  let sharing := digit_share I pair trits (nonpersistent_actual_pair_binary_sharing I o pair hc finite)
  have zero (s : List (Fin 3)) : ∀ a b, (a,b)∈FinitePairSide.qpn.cuts → ∀ (x : V4) (l r : List Bool),
      a≤l.count true → b≤r.count true →
      word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin l
        ((I.eval (symbols P s)).submatrix Fin.castSucc Fin.castSucc *ᵥ
          word (leading I .f).mulVecLin (leading I .t-leading I .f).mulVecLin r x)=0 := by
    intro a b mem x l r ha hb
    obtain ⟨rfl,rfl⟩ : a=1 ∧ b=2 := by simpa [FinitePairSide.cuts] using mem
    have hd : IsDigit (digit (s.getD 1 0) (s.getD 2 0)) := digit_ok _ _
    simpa only [symbols,leading_eval,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one] using two_pad_leading_zero I ord (P.letter_digit _) hd (Or.inl (zp _)) l r
      (fun y=>LinearMap.congr_fun (two_state_minor_word_zero_of_nonpersistent I o pair hc finite r hb) y)
      (fun y=>matching_singleton_word_zero I last matching y l ha) x
  have share (s : List (Fin 3)) (key : SingletonAffineKey) :
      singletonAffineCoeff I (symbols P (tag s key)) key=singletonAffineCoeff I (symbols P s) key := by
    cases key with
    | offset l r=>
      by_cases h : 1≤l.count true ∧ 2≤r.count true
      · simpa [tag,symbols,singletonAffineCoeff,h] using
          (qpn_finite_digit_pad_full_share I pair mid last ord matching (P.letter_digit (s.getD 0 0)) (zp _)
            (digit (rep (s.getD 1 0) (s.getD 2 0)) 0) (digit (s.getD 1 0) (s.getD 2 0))
            (digit_ok _ _) (digit_ok _ _) (sharing _ _) l r h.1).2 h.2 [.rmark]
      · have dh : decide (1≤l.count true ∧ 2≤r.count true)=false := decide_eq_false h
        simp only [tag,dh,Bool.false_eq_true,if_false]
    | tail t l r=>
      by_cases h : 1≤l.count true ∧ 1≤r.count true
      · simpa [tag,symbols,singletonAffineCoeff,h] using
          (qpn_finite_digit_pad_full_share I pair mid last ord matching (P.letter_digit (s.getD 0 0)) (zp _)
            (digit (rep (s.getD 1 0) (s.getD 2 0)) 0) (digit (s.getD 1 0) (s.getD 2 0))
            (digit_ok _ _) (digit_ok _ _) (sharing _ _) l r h.1).1 h.2 (binWord t++[.rmark]) [.rmark]
      · have dh : decide (1≤l.count true ∧ 1≤r.count true)=false := decide_eq_false h
        simp only [tag,dh,Bool.false_eq_true,if_false]
  refine ⟨fun key=>singletonAffineCoeff I (symbols P key.1) key.2,?_⟩
  intro e h _ _
  have E := singleton_affine_eval_of_leading_splits I (symbols P e.trits)
    k j FinitePairSide.qpn.cuts (zero e.trits) e h
  rw [padWord,E]
  simp only [features,valueOfTerms,List.map_map,Function.comp_def,share]

end QPNFullPalette
end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.QPNFullPalette.model
