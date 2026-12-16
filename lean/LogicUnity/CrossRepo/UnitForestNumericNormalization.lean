import LogicUnity.CrossRepo.UnitForestNumericComparator
import LogicUnity.CrossRepo.UnitForestNumericCalls

namespace LogicUnity.CrossRepo.UnitForestNumericNormalization
open LogicUnity.TrackA LogicUnity.CrossRepo.UnitForestNF
open UnitForestNumericCalls (node tag init last encode tag_node init_node last_node node_ne_zero
  init_lt last_lt node_primitive tag_primitive init_primitive last_primitive)
open UnitForestNumericComparator (reprNF reprOrd compareNat compareNat_primitive compareNat_correct
  reprNF_injective)

/-- A reusable arithmetic fold over the two children of a tagged pair.
The history is indexed by smaller natural-number codes. -/
def codeFold {A : Type} (op : A → ℕ × ℕ × ℕ → ℕ) (a : A) (x : ℕ) : ℕ :=
  if _h : x = 0 then op a (0,0,0)
  else op a (x,codeFold op a (init x),codeFold op a (last x))
termination_by x
decreasing_by
  · exact init_lt _h
  · exact last_lt _h

theorem codeFold_zero {A : Type} (op : A → ℕ × ℕ × ℕ → ℕ) (a : A) :
    codeFold op a 0 = op a (0,0,0) := by rw [codeFold]; simp

theorem codeFold_node {A : Type} (op : A → ℕ × ℕ × ℕ → ℕ) (a : A) (t i k : ℕ) :
    codeFold op a (node t i k) =
      op a (node t i k,codeFold op a i,codeFold op a k) := by
  rw [codeFold]; simp

theorem codeFold_primitive {A : Type} [Primcodable A] {op : A → ℕ × ℕ × ℕ → ℕ}
    (hp : Primrec₂ op) : Primrec₂ (codeFold op) := by
  let tab (a : A) (L : List ℕ) : Option ℕ :=
    some (op a (L.length,L.getD (init L.length) 0,L.getD (last L.length) 0))
  have ptab : Primrec₂ tab :=
    Primrec₂.option_some_iff.2 (hp.comp Primrec.fst (Primrec.pair
      (Primrec.list_length.comp Primrec.snd)
      (Primrec.pair ((Primrec.list_getD 0).comp Primrec.snd (init_primitive.comp (Primrec.list_length.comp Primrec.snd)))
        ((Primrec.list_getD 0).comp Primrec.snd (last_primitive.comp (Primrec.list_length.comp Primrec.snd))))))
  apply Primrec.nat_strong_rec (codeFold op) ptab
  intro a x
  by_cases h : x = 0
  · subst x; simp [tab,codeFold_zero]
  unfold tab
  rw [List.length_map,List.length_range]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (init_lt h),
    List.getElem?_range (last_lt h),Option.map_some,Option.getD_some]
  conv_rhs => rw [codeFold,dif_neg h]

@[simp] theorem repr_nil : reprNF .nil = 0 := rfl
@[simp] theorem repr_eps (i r : NF) : reprNF (.eps i r) = node 1 (reprNF i) (reprNF r) := rfl
@[simp] theorem repr_pow (i r : NF) : reprNF (.pow i r) = node 2 (reprNF i) (reprNF r) := rfl

def oneC : ℕ := node 2 0 0
@[simp] theorem repr_one : reprNF NF.one = oneC := rfl

theorem repr_compare_lt (a b : NF) :
    compareNat (reprNF a) (reprNF b) = 1 ↔ NF.cmp a b = .lt := by
  rw [compareNat_correct]
  cases a.cmp b <;> decide

def opwC (x : ℕ) : ℕ :=
  if tag x = 1 then if last x = 0 then x else node 2 x 0 else node 2 x 0

def dropOneC (x : ℕ) : ℕ :=
  if tag x = 2 then if init x = 0 then last x else x else x

theorem opwC_primitive : Primrec opwC := by
  have h := node_primitive (Primrec.const 2) Primrec.id (Primrec.const 0)
  exact Primrec.ite (Primrec.eq.comp tag_primitive (Primrec.const 1))
    (Primrec.ite (Primrec.eq.comp last_primitive (Primrec.const 0)) Primrec.id h) h

theorem dropOneC_primitive : Primrec dropOneC :=
  Primrec.ite (Primrec.eq.comp tag_primitive (Primrec.const 2))
    (Primrec.ite (Primrec.eq.comp init_primitive (Primrec.const 0)) last_primitive Primrec.id) Primrec.id

theorem opwC_spec (a : NF) : opwC (reprNF a) = reprNF (a.opw) := by
  cases a with
  | nil => rfl
  | pow i r => simp [opwC,NF.opw]
  | eps i r => cases r <;> simp [opwC,NF.opw]

theorem dropOneC_spec (a : NF) : dropOneC (reprNF a) = reprNF (a.dropOne) := by
  cases a with
  | nil => rfl
  | eps i r => simp [dropOneC,NF.dropOne]
  | pow i r => cases i <;> simp [dropOneC,NF.dropOne]

/-- A fixed summand parameter; recursion only follows the current tail. -/
def addCStep (t : ℕ) (z : ℕ × ℕ × ℕ) : ℕ :=
  let x := z.1
  let p := node (tag x) (init x) 0
  if x = 0 then t else if compareNat p t = 1 then t
  else node (tag x) (init x) z.2.2

def addC (x t : ℕ) : ℕ := codeFold addCStep t x

theorem addCStep_primitive : Primrec₂ addCStep := by
  have hx := Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ × ℕ))
  have hi := init_primitive.comp hx
  have ht := tag_primitive.comp hx
  have h0 := Primrec.eq.comp hx (Primrec.const 0)
  have hp := node_primitive ht hi (Primrec.const 0)
  have hc := Primrec.eq.comp (compareNat_primitive.comp hp Primrec.fst) (Primrec.const 1)
  exact Primrec.ite h0 Primrec.fst (Primrec.ite hc Primrec.fst
    (node_primitive ht hi (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

theorem addC_primitive : Primrec₂ addC :=
  ((codeFold_primitive addCStep_primitive).comp Primrec.snd Primrec.fst).to₂

theorem addC_spec (t : NF) : ∀ a : NF,
    addC (reprNF a) (reprNF t) = reprNF (a.add1 t)
  | .nil => by simp [addC,codeFold_zero,addCStep,NF.add1]
  | .eps i r => by
    simp only [repr_eps,addC,codeFold_node,addCStep,node_ne_zero,if_false,tag_node,init_node,NF.add1]
    rw [show node 1 (reprNF i) 0 = reprNF (.eps i .nil) from rfl,
      ← addC,addC_spec t r]
    simp only [repr_compare_lt]
    split_ifs <;> simp
  | .pow i r => by
    simp only [repr_pow,addC,codeFold_node,addCStep,node_ne_zero,if_false,tag_node,init_node,NF.add1]
    rw [show node 2 (reprNF i) 0 = reprNF (.pow i .nil) from rfl,
      ← addC,addC_spec t r]
    simp only [repr_compare_lt]
    split_ifs <;> simp

def nxtStep (_ : Unit) (z : ℕ × ℕ × ℕ) : ℕ :=
  if z.1 = 0 then 0
  else if tag z.1 = 1 then addC (init z.1) oneC else z.2.1

def nxtC (x : ℕ) : ℕ := codeFold nxtStep () x

theorem nxtStep_primitive : Primrec₂ nxtStep := by
  have hx := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  exact Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (tag_primitive.comp hx) (Primrec.const 1))
      (addC_primitive.comp (init_primitive.comp hx) (Primrec.const oneC))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))

theorem nxtC_primitive : Primrec nxtC :=
  (codeFold_primitive nxtStep_primitive).comp (Primrec.const ()) Primrec.id

theorem nxtC_spec : ∀ a : NF, nxtC (reprNF a) = reprNF a.nxt
  | .nil => by simp [nxtC,nxtStep,NF.nxt,codeFold_zero]
  | .eps i r => by simp [nxtC,nxtStep,NF.nxt,codeFold_node,←repr_one,addC_spec]
  | .pow e r => by
    simp only [repr_pow,nxtC,codeFold_node,nxtStep,node_ne_zero,if_false,tag_node,NF.nxt]
    exact nxtC_spec e

def evalJC (l a : ℕ) : ℕ :=
  if l = 0 then addC a (opwC a)
  else if l = oneC then node 1 (nxtC a) 0
  else node 1 (addC (nxtC a) (opwC (dropOneC l))) 0

theorem evalJC_primitive : Primrec₂ evalJC := by
  have hn := nxtC_primitive.comp (Primrec.snd (α:=ℕ) (β:=ℕ))
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    (addC_primitive.comp Primrec.snd (opwC_primitive.comp Primrec.snd))
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const oneC))
      (node_primitive (Primrec.const 1) hn (Primrec.const 0))
      (node_primitive (Primrec.const 1)
        (addC_primitive.comp hn (opwC_primitive.comp (dropOneC_primitive.comp Primrec.fst)))
        (Primrec.const 0)))

theorem evalJC_spec (l a : NF) : evalJC (reprNF l) (reprNF a) = reprNF (NF.evalJ l a) := by
  unfold evalJC NF.evalJ
  simp only [← repr_nil,← repr_one,reprNF_injective.eq_iff]
  split_ifs <;> simp [nxtC_spec,opwC_spec,dropOneC_spec,addC_spec]

def evalStep (_ : Unit) (z : ℕ × ℕ × ℕ) : ℕ :=
  if z.1 = 0 then 0
  else if tag z.1 = 1 then addC z.2.1 (opwC z.2.2)
  else evalJC z.2.2 z.2.1

def evalC (x : ℕ) : ℕ := codeFold evalStep () x

theorem evalStep_primitive : Primrec₂ evalStep := by
  have hx := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have hk := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  exact Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (tag_primitive.comp hx) (Primrec.const 1))
      (addC_primitive.comp hi (opwC_primitive.comp hk)) (evalJC_primitive.comp hk hi))

theorem evalC_primitive : Primrec evalC :=
  (codeFold_primitive evalStep_primitive).comp (Primrec.const ()) Primrec.id

theorem evalC_spec : ∀ u : U, evalC (encode u) = reprNF (evalU u)
  | .nil => by simp [encode,evalC,codeFold_zero,evalStep,evalU]
  | .child i k => by
    simp only [encode,evalC,codeFold_node,evalStep,node_ne_zero,if_false,tag_node,if_true,evalU]
    rw [← evalC,← evalC,evalC_spec i,evalC_spec k,opwC_spec,addC_spec]
  | .unit i l => by
    simp only [encode,evalC,codeFold_node,evalStep,node_ne_zero,if_false,tag_node,
      show (2:ℕ) ≠ 1 from by decide,evalU]
    rw [← evalC,← evalC,evalC_spec i,evalC_spec l,evalJC_spec]

def hdC (x : ℕ) : ℕ := if x = 0 then 0 else node (tag x) (init x) 0

def atomC (x : ℕ) : Bool := decide (tag x = 1 ∧ last x = 0)

def normStep (_ : Unit) (z : ℕ × ℕ × ℕ) : ℕ :=
  let x := z.1
  if x = 0 then 1
  else if z.2.1 = 1 then
    if z.2.2 = 1 then
      if compareNat (hdC (last x)) (hdC x) = 2 then 0
      else if tag x = 1 then 1 else if atomC (init x) then 0 else 1
    else 0
  else 0

def normC (x : ℕ) : ℕ := codeFold normStep () x

theorem normC_def (x : ℕ) : normC x = codeFold normStep () x := rfl

theorem hdC_primitive : Primrec hdC :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (0:ℕ))) (Primrec.const 0)
    (node_primitive tag_primitive init_primitive (Primrec.const 0))

theorem atomC_primitive : Primrec atomC :=
  ((Primrec.eq.comp tag_primitive (Primrec.const 1)).and
    (Primrec.eq.comp last_primitive (Primrec.const 0))).decide

set_option maxHeartbeats 1000000 in
theorem normStep_primitive : Primrec₂ normStep := by
  have hx := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have hk := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have cmp := compareNat_primitive.comp (hdC_primitive.comp (last_primitive.comp hx))
    (hdC_primitive.comp hx)
  exact Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp hi (Primrec.const 1)) (Primrec.ite
      (Primrec.eq.comp hk (Primrec.const 1)) (Primrec.ite
        (Primrec.eq.comp cmp (Primrec.const 2)) (Primrec.const 0)
        (Primrec.ite (Primrec.eq.comp (tag_primitive.comp hx) (Primrec.const 1))
          (Primrec.const 1) (Primrec.ite (Primrec.eq.comp
            (atomC_primitive.comp (init_primitive.comp hx)) (Primrec.const true))
            (Primrec.const 0) (Primrec.const 1)))) (Primrec.const 0)) (Primrec.const 0))

theorem normC_primitive : Primrec normC :=
  (codeFold_primitive normStep_primitive).comp (Primrec.const ()) Primrec.id

def headNF : NF → NF
  | .nil => .nil
  | .eps i _ => .eps i .nil
  | .pow e _ => .pow e .nil

theorem hdC_spec (a : NF) : hdC (reprNF a) = reprNF (headNF a) := by
  cases a <;> simp [hdC,headNF]

theorem atomC_spec (a : NF) : atomC (reprNF a) = true ↔ ∃ i, a = .eps i .nil := by
  cases a with
  | nil => simp [atomC,tag]
  | pow e r => simp [atomC]
  | eps i r =>
    cases r <;> simp [atomC]

theorem head_val (a : NF) : (headNF a).val = a.hv := by
  cases a <;> simp [headNF,NF.val,NF.hv]

theorem head_norm {a : NF} (h : a.Norm) : (headNF a).Norm := by
  cases a with
  | nil => exact trivial
  | eps i r => exact ⟨h.1,trivial,by simp [NF.hv]⟩
  | pow e r => exact ⟨h.1,trivial,by simp [NF.hv],h.2.2.2⟩

theorem head_order {a b : NF} (ha : a.Norm) (hb : b.Norm) :
    compareNat (reprNF (headNF a)) (reprNF (headNF b)) ≠ 2 ↔ a.hv ≤ b.hv := by
  rw [compareNat_correct,NF.cmp_spec _ _ (head_norm ha) (head_norm hb),head_val,head_val]
  constructor
  · intro h
    apply le_of_not_gt
    intro lt
    exact h (by rw [NF.compare_of_gt lt]; rfl)
  · intro h
    rcases h.lt_or_eq with lt|e
    · rw [NF.compare_of_lt lt]; decide
    · rw [e, (compare_eq_iff_eq.2 rfl)]; decide

theorem normC_spec : ∀ a : NF, normC (reprNF a) = 1 ↔ a.Norm
  | .nil => by simp [normC,normStep,codeFold_zero,NF.Norm]
  | .eps i r => by
    simp only [repr_eps,normC,codeFold_node,normStep,node_ne_zero,if_false,tag_node,last_node,
      if_true,NF.Norm]
    rw [←normC_def,←normC_def]
    by_cases hi : i.Norm
    · by_cases hr : r.Norm
      · rw [if_pos ((normC_spec i).2 hi),if_pos ((normC_spec r).2 hr)]
        have hn : (.eps i .nil : NF).Norm := ⟨hi,trivial,by simp [NF.hv]⟩
        have hq := head_order hr hn
        rw [hdC_spec r,← repr_eps i r,hdC_spec,headNF] 
        simp only [hi,hr,true_and,ite_eq_right_iff,zero_ne_one,imp_false]
        exact hq
      · rw [if_pos ((normC_spec i).2 hi),if_neg (fun h => hr ((normC_spec r).1 h))]
        simp [hr]
    · rw [if_neg (fun h => hi ((normC_spec i).1 h))]
      simp [hi]
  | .pow e r => by
    simp only [repr_pow,normC,codeFold_node,normStep,node_ne_zero,if_false,tag_node,last_node,init_node,
      show (2:ℕ) ≠ 1 by decide,NF.Norm]
    rw [←normC_def,←normC_def]
    by_cases he : e.Norm
    · by_cases hr : r.Norm
      · rw [if_pos ((normC_spec e).2 he),if_pos ((normC_spec r).2 hr)]
        by_cases hAtom : ∃ i, e = .eps i .nil
        · have ht := (atomC_spec e).2 hAtom
          obtain ⟨i,hi⟩ := hAtom
          rw [ht]
          simp [hi]
        · have ht : atomC (reprNF e) = false := by
            cases h : atomC (reprNF e) with
            | false => rfl
            | true => exact (hAtom ((atomC_spec e).1 h)).elim
          have hn : (.pow e .nil : NF).Norm :=
            ⟨he,trivial,by simp [NF.hv],fun i h => hAtom ⟨i,h⟩⟩
          have hq := head_order hr hn
          rw [hdC_spec r,← repr_pow e r,hdC_spec,headNF,ht]
          have hN : ∀ i, e ≠ .eps i .nil := fun i h => hAtom ⟨i,h⟩
          simp [he,hr,hN]
          exact hq
      · rw [if_pos ((normC_spec e).2 he),if_neg (fun h => hr ((normC_spec r).1 h))]
        simp [hr]
    · rw [if_neg (fun h => he ((normC_spec e).1 h))]
      simp [he]

def asNF : U → NF
  | .nil => .nil
  | .child i r => .eps (asNF i) (asNF r)
  | .unit e r => .pow (asNF e) (asNF r)

def asTree : NF → U
  | .nil => .nil
  | .eps i r => .child (asTree i) (asTree r)
  | .pow e r => .unit (asTree e) (asTree r)

theorem repr_asNF : ∀ u : U, reprNF (asNF u) = encode u
  | .nil => rfl
  | .child i r => by simp [asNF,encode,repr_asNF i,repr_asNF r]
  | .unit e r => by simp [asNF,encode,repr_asNF e,repr_asNF r]

theorem encode_asTree : ∀ a : NF, encode (asTree a) = reprNF a
  | .nil => rfl
  | .eps i r => by simp [asTree,encode,encode_asTree i,encode_asTree r]
  | .pow e r => by simp [asTree,encode,encode_asTree e,encode_asTree r]

def admitted (x : ℕ) : Bool := UnitForestNumericCalls.good x && decide (normC x = 1)

theorem admitted_primitive : Primrec admitted :=
  Primrec.and.comp UnitForestNumericCalls.good_primitive
    (Primrec.eq.comp normC_primitive (Primrec.const 1)).decide

theorem admitted_iff (x : ℕ) : admitted x = true ↔
    ∃ a : NF, a.Norm ∧ reprNF a = x := by
  simp only [admitted,Bool.and_eq_true_iff,decide_eq_true_eq,UnitForestNumericCalls.good_iff]
  constructor
  · rintro ⟨⟨u,rfl⟩,h⟩
    rw [←repr_asNF] at h
    exact ⟨asNF u,(normC_spec _).1 h,repr_asNF u⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨asTree a,encode_asTree a⟩,(normC_spec _).2 ha⟩

theorem evalC_admitted {x : ℕ} (h : UnitForestNumericCalls.good x = true) :
    admitted (evalC x) = true := by
  obtain ⟨u,rfl⟩ := (UnitForestNumericCalls.good_iff x).1 h
  rw [evalC_spec,admitted_iff]
  exact ⟨evalU u,norm_evalU u,rfl⟩

end LogicUnity.CrossRepo.UnitForestNumericNormalization

#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.codeFold_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.addC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.nxtC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.evalJC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.evalC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.evalC_spec
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.normC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.normC_spec
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.admitted_primitive
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.admitted_iff
#print axioms LogicUnity.CrossRepo.UnitForestNumericNormalization.evalC_admitted

