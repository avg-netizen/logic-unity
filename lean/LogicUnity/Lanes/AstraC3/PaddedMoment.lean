import LogicUnity.TrackC.ProofsBitMoments
import LogicUnity.Lanes.AstraC3.BinaryRange

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

def tritSym (n : Fin 3) : Sym := ![Sym.d0,.d1,.d2] n

def bitNumber : List Bool → ℕ
  | [] => 0
  | b :: t => (if b then 2^t.length else 0) + bitNumber t

structure PadPoint where
  prefixBits : List Bool
  trits : List (Fin 3)
  tailBits : List Bool
  deriving DecidableEq

def PadPoint.word (e : PadPoint) : List Sym :=
  [.lmark] ++ binWord e.prefixBits ++ e.trits.map tritSym ++ binWord e.tailBits ++ [.rmark]

def PadPoint.endsInFalse (e : PadPoint) : Bool := e.prefixBits.getLast? == some false

inductive PadKey where
  | offset (p : List Bool) (c : List (Fin 3))
  | term (c : List (Fin 3)) (s : List Bool) (degree : ℕ)
  deriving DecidableEq

def terms (D : ℕ) (e : PadPoint) : List (PadKey × ℕ) :=
  (.offset e.prefixBits e.trits,1) :: (List.range (D+1)).map
    (fun j => (.term e.trits e.tailBits j,(bitNumber e.prefixBits).choose j))

def valueOfTerms {κ : Type} (v : κ → ℝ) (l : List (κ × ℕ)) : ℝ :=
  (l.map fun t => (t.2:ℝ) * v t.1).sum

def keyWeight {κ : Type} [DecidableEq κ] (j : κ) (l : List (κ × ℕ)) : ℕ :=
  (l.map fun t => if j = t.1 then t.2 else 0).sum

/-- A feature expansion on words rendered from binary prefix, pad, and binary tail data. -/
def PadModelFor {κ : Type} (I : MatrixInterp 4) (k h : ℕ) (allow : PadPoint → Bool)
    (features : PadPoint → List (κ × ℕ)) (render : PadPoint → List Sym) : Prop :=
  ∃ v : κ → ℝ, ∀ e : PadPoint, e.prefixBits.length = k → e.trits.length = h → allow e = true →
    I.eval (render e) 0 4 = valueOfTerms v (features e)

def PadModelWith {κ : Type} (I : MatrixInterp 4) (k h : ℕ) (allow : PadPoint → Bool)
    (features : PadPoint → List (κ × ℕ)) : Prop :=
  PadModelFor I k h allow features PadPoint.word

def PadModelWhere (I : MatrixInterp 4) (k h D : ℕ) (allow : PadPoint → Bool) : Prop :=
  PadModelWith I k h allow (terms D)

def PadModel (I : MatrixInterp 4) (k h D : ℕ) (allow : List (Fin 3) → Bool := fun _ => true) : Prop :=
  PadModelWhere I k h D (fun e => allow e.trits)

private theorem eval_terms {κ : Type} [DecidableEq κ] (v : κ → ℝ) (K : Finset κ) (l : List (κ × ℕ))
    (inc : ∀ t ∈ l, t.1 ∈ K) :
    valueOfTerms v l = ∑ j ∈ K, (keyWeight j l : ℝ) * v j := by
  induction l with
  | nil => simp [valueOfTerms,keyWeight]
  | cons t l ih =>
    have ht := inc t (by simp)
    have hl := ih (fun s hs => inc s (by simp [hs]))
    simp only [valueOfTerms,List.map_cons,List.sum_cons] at hl ⊢
    rw [hl]
    simp only [keyWeight,List.map_cons,List.sum_cons,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    congr 1
    simp [apply_ite,ite_mul,ht,Finset.sum_ite_eq']

structure PadEdge where
  src : PadPoint
  dst : PadPoint
  weight : ℕ
  path : List (Rule × ℕ)

def featureTally {κ : Type} [DecidableEq κ] (features : PadPoint → List (κ × ℕ))
    (data : List PadEdge) (side : PadEdge → PadPoint) (j : κ) :=
  (data.map fun e => e.weight * keyWeight j (features (side e))).sum

def tally (D : ℕ) := featureTally (terms D)

def goodPadEdgeFor (render : PadPoint → List Sym) (e : PadEdge) : Bool :=
  runDerivation e.path (render e.src) == some (render e.dst)

def goodPadEdge (e : PadEdge) : Bool := goodPadEdgeFor PadPoint.word e

def goodShape (k h : ℕ) (e : PadEdge) : Bool :=
  e.src.prefixBits.length == k && e.dst.prefixBits.length == k &&
  e.src.trits.length == h && e.dst.trits.length == h

def usesFeatureKeys {κ : Type} [DecidableEq κ] (features : PadPoint → List (κ × ℕ))
    (K : List κ) (e : PadEdge) : Bool :=
  (features e.src ++ features e.dst).all (fun t => K.contains t.1)

def usesKeys (D : ℕ) := usesFeatureKeys (terms D)

private theorem pad_expand {κ : Type} [DecidableEq κ] (I : MatrixInterp 4)
    (features : PadPoint → List (κ × ℕ)) (render : PadPoint → List Sym) (v : κ → ℝ)
    (K : Finset κ) (data : List PadEdge) (s : PadEdge → PadPoint)
    (h : ∀ e ∈ data, I.eval (render (s e)) 0 4 = valueOfTerms v (features (s e)))
    (inc : ∀ e ∈ data, ∀ t ∈ features (s e), t.1 ∈ K) :
    (data.map fun e => (e.weight:ℝ) * I.eval (render (s e)) 0 4).sum =
      ∑ j ∈ K, (featureTally features data s j : ℝ) * v j := by
  induction data with
  | nil => simp [featureTally]
  | cons e l ih =>
    have ev := (h e (by simp)).trans (eval_terms v K _ (inc e (by simp)))
    have tail := ih (fun e he => h e (by simp [he])) (fun e he => inc e (by simp [he]))
    simp only [List.map_cons,List.sum_cons,ev,tail,Finset.mul_sum]
    simp only [featureTally,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,add_mul,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- A balanced certificate excludes strict orientation for its chosen word layout. -/
theorem no_strict_of_pad_layout {κ : Type} [DecidableEq κ]
    (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {k h : ℕ} (allow : PadPoint → Bool) (features : PadPoint → List (κ × ℕ))
    (render : PadPoint → List Sym)
    (model : PadModelFor I k h allow features render) (K : List κ) (e0 : PadEdge) (rest : List PadEdge)
    (valid : (e0::rest).all (goodPadEdgeFor render) = true) (shape : (e0::rest).all (goodShape k h) = true)
    (admissible : (e0::rest).all (fun e => allow e.src && allow e.dst) = true)
    (keys : (e0::rest).all (usesFeatureKeys features K) = true)
    (bal : K.all (fun j => featureTally features (e0::rest) PadEdge.src j ==
      featureTally features (e0::rest) PadEdge.dst j) = true)
    (pos : Rule → ℕ) (mem : ∀ r, (r,pos r) ∈ e0.path) (weight : 0 < e0.weight) :
    ∀ r, ¬ I.StrictlyOrients r := by
  obtain ⟨v,hv⟩ := model
  let L := e0::rest
  have valid' (e) (he : e ∈ L) : runDerivation e.path (render e.src) = some (render e.dst) := by
    simpa [goodPadEdgeFor] using (List.all_eq_true.mp valid e he)
  have shape' (e) (he : e ∈ L) := List.all_eq_true.mp shape e he
  simp only [goodShape,Bool.and_eq_true,beq_iff_eq] at shape'
  have ok (e) (he : e ∈ L) : allow e.src = true ∧ allow e.dst = true := by
    simpa using List.all_eq_true.mp admissible e he
  have keys' (e) (he : e ∈ L) := List.all_eq_true.mp keys e he
  simp only [usesFeatureKeys,List.all_eq_true,List.contains_iff_mem] at keys'
  have source := pad_expand I features render v K.toFinset L PadEdge.src
    (fun e he => hv e.src (shape' e he).1.1.1 (shape' e he).1.2 (ok e he).1)
    (fun e he t ht => List.mem_toFinset.mpr (keys' e he t (List.mem_append_left _ ht)))
  have dest := pad_expand I features render v K.toFinset L PadEdge.dst
    (fun e he => hv e.dst (shape' e he).1.1.2 (shape' e he).2 (ok e he).2)
    (fun e he t ht => List.mem_toFinset.mpr (keys' e he t (List.mem_append_right _ ht)))
  have equal : (L.map fun e => (e.weight:ℝ) * I.eval (render e.src) 0 4).sum =
      (L.map fun e => (e.weight:ℝ) * I.eval (render e.dst) 0 4).sum := by
    rw [source,dest]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show featureTally features L PadEdge.src j = featureTally features L PadEdge.dst j from
      beq_iff_eq.mp (List.all_eq_true.mp bal j (List.mem_toFinset.mp hj))]
  intro r hs
  have we (e) (he : e ∈ rest) : (e.weight:ℝ)*I.eval (render e.dst) 0 4 ≤ (e.weight:ℝ)*I.eval (render e.src) 0 4 :=
    mul_le_mul_of_nonneg_left (I.rewrites_matGE hw (runDerivation_sound _ _ _ (valid' e (List.mem_cons_of_mem _ he))) 0 4) (Nat.cast_nonneg _)
  have strict : I.eval (render e0.dst) 0 4 < I.eval (render e0.src) 0 4 := lt_of_not_ge fun hn =>
    no_strict_of_cert I hw h00 _ _ _ (valid' e0 (by simp [L])) pos mem hn r hs
  have result := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left strict (show 0 < (e0.weight:ℝ) by exact_mod_cast weight)) (List.sum_le_sum we)
  simp only [L,List.map_cons,List.sum_cons] at equal
  linarith

theorem no_strict_of_pad_features {κ : Type} [DecidableEq κ]
    (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {k h : ℕ} (allow : PadPoint → Bool) (features : PadPoint → List (κ × ℕ))
    (model : PadModelWith I k h allow features) (K : List κ) (e0 : PadEdge) (rest : List PadEdge)
    (valid : (e0::rest).all goodPadEdge = true) (shape : (e0::rest).all (goodShape k h) = true)
    (admissible : (e0::rest).all (fun e => allow e.src && allow e.dst) = true)
    (keys : (e0::rest).all (usesFeatureKeys features K) = true)
    (bal : K.all (fun j => featureTally features (e0::rest) PadEdge.src j ==
      featureTally features (e0::rest) PadEdge.dst j) = true)
    (pos : Rule → ℕ) (mem : ∀ r, (r,pos r) ∈ e0.path) (weight : 0 < e0.weight) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad_layout I hw h00 allow features PadPoint.word model K e0 rest valid shape
    admissible keys bal pos mem weight

theorem no_strict_of_pad_point_where (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {k h D : ℕ} (allow : PadPoint → Bool) (model : PadModelWhere I k h D allow) (K : List PadKey) (e0 : PadEdge) (rest : List PadEdge)
    (valid : (e0::rest).all goodPadEdge = true) (shape : (e0::rest).all (goodShape k h) = true)
    (admissible : (e0::rest).all (fun e => allow e.src && allow e.dst) = true)
    (keys : (e0::rest).all (usesKeys D K) = true)
    (bal : K.all (fun j => tally D (e0::rest) PadEdge.src j == tally D (e0::rest) PadEdge.dst j) = true)
    (pos : Rule → ℕ) (mem : ∀ r, (r,pos r) ∈ e0.path) (weight : 0 < e0.weight) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad_features I hw h00 allow (terms D) model K e0 rest valid shape admissible keys bal pos mem weight

theorem no_strict_of_pad_where (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {k h D : ℕ} (allow : List (Fin 3) → Bool) (model : PadModel I k h D allow) (K : List PadKey) (e0 : PadEdge) (rest : List PadEdge)
    (valid : (e0::rest).all goodPadEdge = true) (shape : (e0::rest).all (goodShape k h) = true)
    (admissible : (e0::rest).all (fun e => allow e.src.trits && allow e.dst.trits) = true)
    (keys : (e0::rest).all (usesKeys D K) = true)
    (bal : K.all (fun j => tally D (e0::rest) PadEdge.src j == tally D (e0::rest) PadEdge.dst j) = true)
    (pos : Rule → ℕ) (mem : ∀ r, (r,pos r) ∈ e0.path) (weight : 0 < e0.weight) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad_point_where I hw h00 (fun e => allow e.trits) model K e0 rest valid shape
    admissible keys bal pos mem weight

theorem no_strict_of_pad (I : MatrixInterp 4) (hw : I.WeaklyOrients) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    {k h D : ℕ} (model : PadModel I k h D) (K : List PadKey) (e0 : PadEdge) (rest : List PadEdge)
    (valid : (e0::rest).all goodPadEdge = true) (shape : (e0::rest).all (goodShape k h) = true)
    (keys : (e0::rest).all (usesKeys D K) = true)
    (bal : K.all (fun j => tally D (e0::rest) PadEdge.src j == tally D (e0::rest) PadEdge.dst j) = true)
    (pos : Rule → ℕ) (mem : ∀ r, (r,pos r) ∈ e0.path) (weight : 0 < e0.weight) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_pad_where I hw h00 (fun _ => true) model K e0 rest valid shape (by simp) keys bal pos mem weight

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_pad
#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_pad_point_where
