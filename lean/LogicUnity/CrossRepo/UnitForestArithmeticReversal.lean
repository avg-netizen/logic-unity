import LogicUnity.CrossRepo.UnitForestNumericNormalization
import LogicUnity.CrossRepo.UnitForestReifier
import LogicUnity.CrossRepo.UnitForestCofinalBound

namespace LogicUnity.CrossRepo.UnitForestArithmeticReversal

open LogicUnity.TrackA LogicUnity.CrossRepo.UnitForestNF
open UnitForestNumericCalls (encode node tag init last init_lt last_lt tag_node node_ne_zero node_primitive
  tag_primitive init_primitive last_primitive call call_primitive call_correct unitCall
  good good_iff edgeCode edgeCode_spec)
open UnitForestNumericComparator (reprNF reprOrd compareNat compareNat_primitive compareNat_lt_iff)
open UnitForestNumericNormalization (codeFold codeFold_zero codeFold_node codeFold_primitive
  evalC evalC_spec evalC_primitive admitted admitted_iff evalC_admitted
  repr_nil repr_eps repr_pow)
open UnitForestReifier (oneU startEps appendValue appendIndex decode decode_size decode_stable roundTrip)
open UnitForestCofinalBound (cost chooseIndex nextStable nextStable_spec)

abbrev Ctx := List (ℕ × ℕ)
abbrev Both := Ctx × Ctx

def applyCtx (c : Ctx) (b : ℕ) : ℕ :=
  c.foldl (fun p i => node i.1 p i.2) b

theorem applyCtx_primitive : Primrec₂ applyCtx :=
  (Primrec.list_foldl Primrec.fst Primrec.snd
    ((node_primitive (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂)).to₂

abbrev uOne : ℕ := node 1 0 0
abbrev uEps : ℕ := node 2 0 uOne

/-- Bottom-up contexts, with a hole only in the init spine. Both
arithmetic branches consume already compiled contexts of subterms. -/
def contextStep (x : ℕ) (L R : Both) : Both :=
  if x = 0 then ([],[])
  else if tag x = 1 then
    let e := applyCtx L.2 uEps
    ((1,e)::R.1,(2,node 1 uOne e)::R.2)
  else
    ((1,applyCtx L.1 0)::R.1,(2,applyCtx L.1 uOne)::R.2)

def contexts (x : ℕ) : Both :=
  if _h : x = 0 then ([],[])
  else contextStep x (contexts (init x)) (contexts (last x))
termination_by x
decreasing_by
  · exact init_lt _h
  · exact last_lt _h

theorem contextStep_primitive :
    Primrec (fun p : ℕ × Both × Both => contextStep p.1 p.2.1 p.2.2) := by
  have hx : Primrec (fun p : ℕ × Both × Both => p.1) := Primrec.fst
  have l1 := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=Both × Both)))
  have l2 := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=Both × Both)))
  have r1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=ℕ) (β:=Both × Both)))
  have r2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=ℕ) (β:=Both × Both)))
  have e := applyCtx_primitive.comp l2 (Primrec.const uEps)
  exact Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const ([],[]))
    (Primrec.ite (Primrec.eq.comp (tag_primitive.comp hx) (Primrec.const 1))
      (Primrec.pair
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1) e) r1)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 2)
          (node_primitive (Primrec.const 1) (Primrec.const uOne) e)) r2))
      (Primrec.pair
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1)
          (applyCtx_primitive.comp l1 (Primrec.const 0))) r1)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 2)
          (applyCtx_primitive.comp l1 (Primrec.const uOne))) r2)))

theorem contexts_primitive : Primrec contexts := by
  let tab (L : List Both) : Option Both := some
    (contextStep L.length (L.getD (init L.length) ([],[])) (L.getD (last L.length) ([],[])))
  have htab : Primrec tab := Primrec.option_some_iff.2
    (contextStep_primitive.comp (Primrec.pair Primrec.list_length
      (Primrec.pair ((Primrec.list_getD _).comp Primrec.id (init_primitive.comp Primrec.list_length))
        ((Primrec.list_getD _).comp Primrec.id (last_primitive.comp Primrec.list_length)))))
  have h : Primrec₂ fun (_ : Unit) x => contexts x := by
    apply Primrec.nat_strong_rec (fun (_ : Unit) x => contexts x) (htab.comp₂ Primrec₂.right)
    intro _ x
    by_cases hx : x = 0
    · subst x
      rw [contexts]; simp [tab,contextStep]
    unfold tab
    rw [List.length_map,List.length_range]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (init_lt hx),
      List.getElem?_range (last_lt hx),Option.map_some,Option.getD_some]
    conv_rhs => rw [contexts,dif_neg hx]
  exact h.comp (Primrec.const ()) Primrec.id

theorem contexts_node (t i k : ℕ) :
    contexts (node t i k) = contextStep (node t i k) (contexts i) (contexts k) := by
  rw [contexts]; simp

theorem uOne_encode : uOne = encode oneU := rfl
theorem uEps_encode : uEps = encode startEps := rfl

theorem context_correct : ∀ a : NF, ∀ b : U,
    applyCtx (contexts (reprNF a)).1 (encode b) = encode (appendValue a b) ∧
    applyCtx (contexts (reprNF a)).2 (encode b) = encode (appendIndex a b)
  | .nil,b => by simp [repr_nil,contexts,applyCtx,appendValue,appendIndex]
  | .eps i r,b => by
    rw [repr_eps,contexts_node]
    simp only [contextStep,node_ne_zero,if_false,tag_node,if_true,
      applyCtx,List.foldl_cons,appendValue,appendIndex]
    have he := (context_correct i startEps).2
    simp only [applyCtx] at he
    rw [uEps_encode,he]
    exact ⟨(context_correct r (.child b (appendIndex i startEps))).1,
      (context_correct r (.unit b (.child oneU (appendIndex i startEps)))).2⟩
  | .pow e r,b => by
    rw [repr_pow,contexts_node]
    simp only [contextStep,node_ne_zero,if_false,tag_node,show (2:ℕ) ≠ 1 by decide,
      applyCtx,List.foldl_cons,appendValue,appendIndex]
    have he := (context_correct e .nil).1
    have h1 := (context_correct e oneU).1
    simp only [applyCtx,encode] at he
    simp only [applyCtx] at h1
    rw [uOne_encode,he,h1]
    exact ⟨(context_correct r (.child b (appendValue e .nil))).1,
      (context_correct r (.unit b (appendValue e oneU))).2⟩

def reifyC (a : ℕ) : ℕ := applyCtx (contexts a).1 0

theorem reifyC_primitive : Primrec reifyC :=
  applyCtx_primitive.comp (Primrec.fst.comp contexts_primitive) (Primrec.const 0)

theorem reifyC_spec (a : NF) : reifyC (reprNF a) = encode (decode a) :=
  (context_correct a .nil).1

theorem reifyC_roundTrip {x : ℕ} (h : admitted x = true) :
    good (reifyC x) = true ∧ evalC (reifyC x) = x := by
  obtain ⟨a,ha,rfl⟩ := (admitted_iff x).1 h
  rw [reifyC_spec,evalC_spec,roundTrip ha]
  exact ⟨UnitForestNumericCalls.good_encode _,rfl⟩

def costStep (_ : Unit) (z : ℕ × ℕ × ℕ) : ℕ :=
  if z.1 = 0 then 0 else z.2.1 + z.2.2 + (if tag z.1 = 1 then 2 else 1)

def costC (x : ℕ) : ℕ := codeFold costStep () x

theorem costC_primitive : Primrec costC := by
  have hx := Primrec.fst.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ))
  have hi := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have hk := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α:=Unit) (β:=ℕ × ℕ × ℕ)))
  have hc : Primrec₂ costStep := Primrec.ite (Primrec.eq.comp hx (Primrec.const 0))
    (Primrec.const 0) (Primrec.nat_add.comp (Primrec.nat_add.comp hi hk)
      (Primrec.ite (Primrec.eq.comp (tag_primitive.comp hx) (Primrec.const 1))
        (Primrec.const 2) (Primrec.const 1)))
  exact (codeFold_primitive hc).comp (Primrec.const ()) Primrec.id

theorem costC_spec : ∀ a : NF, costC (reprNF a) = cost a
  | .nil => by simp [costC,codeFold_zero,costStep,cost]
  | .eps i r => by
    rw [repr_eps,costC,codeFold_node]
    simp only [costStep,node_ne_zero,if_false,tag_node,if_true,cost]
    rw [←costC,←costC,costC_spec i,costC_spec r]
  | .pow e r => by
    rw [repr_pow,costC,codeFold_node]
    simp only [costStep,node_ne_zero,if_false,tag_node,show (2:ℕ) ≠ 1 by decide,cost]
    rw [←costC,←costC,costC_spec e,costC_spec r]

open Relation

def ULess (v u : U) : Prop := ∃ j, unitCall u j = some v

def ForestLess (q p : ℕ) : Prop := ∃ j, edgeCode p j q = true

def NoteLess (b a : ℕ) : Prop :=
  admitted b = true ∧ admitted a = true ∧ compareNat b a = 1

theorem forestLess_encode {u v : U} (h : ULess v u) : ForestLess (encode v) (encode u) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,(edgeCode_spec ..).2 ⟨u,v,rfl,rfl,hj⟩⟩

instance noteLessDecidable (b a : ℕ) : Decidable (NoteLess b a) := by
  unfold NoteLess
  infer_instance

theorem noteLess_primitive : Primrec (fun x : ℕ × ℕ => decide (NoteLess x.1 x.2)) := by
  unfold NoteLess
  exact ((Primrec.eq.comp (UnitForestNumericNormalization.admitted_primitive.comp Primrec.fst)
      (Primrec.const true)).and
    ((Primrec.eq.comp (UnitForestNumericNormalization.admitted_primitive.comp Primrec.snd)
      (Primrec.const true)).and (Primrec.eq.comp
      (compareNat_primitive.comp Primrec.fst Primrec.snd) (Primrec.const 1)))).decide

theorem unitCall_descent {u v : U} {j : ℕ} (h : unitCall u j = some v) :
    v.t < u.t ∨ (v.t = u.t ∧ v.steps < u.steps) := by
  by_cases hs : u.steps = 0
  · have limitCase (hu : u.Lim) (e : unitCall u j = some (u.E (j+1))) :
        v.t < u.t := by
      have := Option.some.inj (h.symm.trans e)
      exact this.symm ▸ (U.E_facts u hu).1 (j+1)
    cases u with
    | nil => simp [unitCall,U.steps] at h
    | child i k =>
      cases k with
      | nil =>
        obtain ⟨_,eq⟩ : j = 0 ∧ i = v := by simpa [unitCall,U.steps] using h
        subst v
        exact Or.inl (by simp [U.t])
      | child a b => exact Or.inl (limitCase ⟨by simp,hs⟩ (by simp [unitCall,hs]))
      | unit a b => exact Or.inl (limitCase ⟨by simp,hs⟩ (by simp [unitCall,hs]))
    | unit i l =>
      have hn : l ≠ .nil := by rintro rfl; simp [U.steps] at hs
      exact Or.inl (limitCase ⟨hn,(U.steps_unit_of_ne hn).symm.trans hs⟩
        (by simp [unitCall,hs]))
  · obtain ⟨_,eq⟩ : j = 0 ∧ u.M = v := by simpa [unitCall,hs] using h
    subst v
    exact Or.inr ⟨U.t_M u hs,by have := U.steps_M u hs; omega⟩

theorem forest_wf_of_note_wf (wf : WellFounded NoteLess) : WellFounded ForestLess := by
  let f (x : ℕ) := (evalC x,(UnitForestNumericCalls.run 0 x).1)
  have pairWF : WellFounded (Prod.Lex NoteLess ((·<·) : ℕ → ℕ → Prop)) :=
    ⟨fun ⟨a,b⟩ => Prod.lexAccessible (wf.apply a) Nat.lt_wfRel.wf.apply b⟩
  apply (InvImage.wf f pairWF).mono
  intro q p h
  obtain ⟨j,hj⟩ := h
  obtain ⟨u,v,rfl,rfl,run⟩ := (edgeCode_spec p j q).1 hj
  have step := unitCall_descent run
  change Prod.Lex NoteLess (·<·) (f (encode v)) (f (encode u))
  simp only [f,evalC_spec,UnitForestNumericCalls.run_correct]
  rcases step with lt|⟨eq,steps⟩
  · apply Prod.Lex.left _ _
    exact ⟨(admitted_iff _).2 ⟨evalU v,norm_evalU v,rfl⟩,
      (admitted_iff _).2 ⟨evalU u,norm_evalU u,rfl⟩,
      (compareNat_lt_iff (norm_evalU v) (norm_evalU u)).2
        (by simpa only [val_evalU] using lt)⟩
  · have hv : evalU v = evalU u := evalU_eq_iff v u |>.2 eq
    rw [hv]
    exact Prod.Lex.right _ steps

/-- The finite M prefix needed for the cofinal response. -/
theorem stabilize (u : U) : ∀ n, n ≤ u.steps →
    ReflTransGen ULess (U.M^[n] u) u ∧ (U.M^[n] u).t = u.t ∧
      (U.M^[n] u).steps = u.steps - n := by
  intro n
  induction n with
  | zero => intro _; exact ⟨.refl,rfl,by simp⟩
  | succ n ih =>
    intro hn
    obtain ⟨path,ev,s⟩ := ih (Nat.le_of_succ_le hn)
    have ht : (U.M^[n] u).steps ≠ 0 := by rw [s]; omega
    have hcall : ULess (U.M (U.M^[n] u)) (U.M^[n] u) :=
      ⟨0,by simp [unitCall,ht]⟩
    rw [Function.iterate_succ_apply']
    exact ⟨path.head hcall,(U.t_M _ ht).trans ev,by
      have := U.steps_M _ ht
      omega⟩

/-- Deterministically stabilize, then choose the index from the
challenge code, using zero for the successor case. -/
def mC (u : ℕ) : ℕ := (UnitForestNumericCalls.run 0 u).2.1
def stepsC (u : ℕ) : ℕ := (UnitForestNumericCalls.run 0 u).1
def stableC (u : ℕ) : ℕ := mC^[stepsC u] u

theorem stableC_primitive : Primrec stableC := by
  have h : Primrec (fun x : ℕ => UnitForestNumericCalls.run 0 x) :=
    UnitForestNumericCalls.run_primitive.comp (Primrec.const 0) Primrec.id
  exact Primrec.nat_iterate (Primrec.fst.comp h) Primrec.id
    ((Primrec.fst.comp (Primrec.snd.comp h)).comp₂ Primrec₂.right)

theorem stableC_spec (u : U) : stableC (encode u) = encode (U.M^[u.steps] u) := by
  unfold stableC stepsC
  rw [UnitForestNumericCalls.run_correct]
  change (mC^[u.steps]) (encode u) = _
  generalize u.steps = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,mC,
      UnitForestNumericCalls.run_correct]

def indexC (u a : ℕ) : ℕ :=
  if tag u = 1 ∧ last u = 0 then 0 else max 1 (costC a)

def answer (u a : ℕ) : Option ℕ :=
  call (stableC u) (indexC (stableC u) a)

theorem answer_primitive : Primrec₂ answer := by
  have p := stableC_primitive.comp (Primrec.fst (α:=ℕ) (β:=ℕ))
  have t := Primrec.eq.comp (tag_primitive.comp p) (Primrec.const 1)
  have e := Primrec.eq.comp (last_primitive.comp p) (Primrec.const 0)
  exact call_primitive.comp p (Primrec.ite (t.and e) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.const 1) (costC_primitive.comp Primrec.snd)))

theorem stable_answer {u : U} {a : NF} (hs : u.steps = 0) (ha : a.Norm)
    (lt : a.val < u.t) :
    let c := nextStable u a
    unitCall u c.1 = some c.2 ∧ a.val ≤ c.2.t ∧
      indexC (encode u) (reprNF a) = c.1 := by
  have hcmp : NF.cmp a (evalU u) = .lt :=
    (NF.cmp_lt_iff ha (norm_evalU u)).2 (by simpa [val_evalU] using lt)
  obtain ⟨_,hLe⟩ := nextStable_spec u a hs ha hcmp
  have hval : a.val ≤ (nextStable u a).2.t := by
    rw [← val_evalU,← not_lt]
    intro lt
    exact hLe ((NF.cmp_lt_iff (norm_evalU _) ha).2 lt)
  refine ⟨?_,hval,?_⟩
  · cases u with
    | nil => exact (not_lt_zero lt).elim
    | child i k => cases k <;> simp [unitCall,hs,nextStable]
    | unit i l => simp [unitCall,hs,nextStable]
  · cases u with
    | nil => exact (not_lt_zero lt).elim
    | child i k => cases k <;> simp [indexC,encode,nextStable,chooseIndex,costC_spec]
    | unit i l => simp [indexC,encode,nextStable,chooseIndex,costC_spec]

theorem arithmetic_answer {u : U} {a : NF} (ha : a.Norm) (lt : a.val < u.t) :
    ∃ v, answer (encode u) (reprNF a) = some (encode v) ∧
      TransGen ULess v u ∧ a.val ≤ v.t := by
  obtain ⟨path,ev,hs⟩ := stabilize u u.steps le_rfl
  let w := U.M^[u.steps] u
  change ReflTransGen ULess w u at path
  have ht : a.val < w.t := ev.symm ▸ lt
  have hw : w.steps = 0 := by simpa [w] using hs
  let c := nextStable w a
  obtain ⟨run,bd,idx⟩ := stable_answer hw ha ht
  have hv : ULess c.2 w := ⟨c.1,run⟩
  refine ⟨c.2,?_,(TransGen.single hv).trans_left path,bd⟩
  unfold answer
  rw [stableC_spec]
  change call (encode w) (indexC (encode w) (reprNF a)) = some (encode c.2)
  rw [idx,call_correct,run]
  rfl

theorem path_encode {v u : U} (h : TransGen ULess v u) :
    TransGen ForestLess (encode v) (encode u) := by
  induction h with
  | single h => exact .single (forestLess_encode h)
  | tail _ h ih => exact ih.tail (forestLess_encode h)

/-- Entire reverse response in numeric-code terms: the machine takes
one nonempty literal path and no unbounded index search. -/
theorem coded_answer {p a : ℕ} (hp : good p = true) (ha : NoteLess a (evalC p)) :
    ∃ q, answer p a = some q ∧ TransGen ForestLess q p ∧ good q = true ∧
      compareNat (evalC q) a ≠ 1 := by
  obtain ⟨u,rfl⟩ := (good_iff p).1 hp
  obtain ⟨b,hb,rfl⟩ := (admitted_iff a).1 ha.1
  have hh := ha.2.2
  rw [evalC_spec,compareNat_lt_iff hb (norm_evalU u),val_evalU] at hh
  obtain ⟨v,run,path,bd⟩ := arithmetic_answer hb hh
  refine ⟨encode v,run,path_encode path,UnitForestNumericCalls.good_encode v,?_⟩
  intro h
  rw [evalC_spec,compareNat_lt_iff (norm_evalU v) hb,val_evalU] at h
  exact h.not_ge bd

theorem note_wf_of_forest_wf (wf : WellFounded ForestLess) : WellFounded NoteLess := by
  have pull {u : U} (au : Acc (TransGen ULess) u) :
      ∀ a : NF, a.Norm → a.val ≤ u.t → Acc NoteLess (reprNF a) := by
    induction au with
    | intro u _ ih =>
      intro a ha le
      refine Acc.intro _ ?_
      rintro x ⟨adm,_,lt⟩
      obtain ⟨b,hb,rfl⟩ := (admitted_iff x).1 adm
      have lt' := ((compareNat_lt_iff hb ha).1 lt).trans_le le
      obtain ⟨v,_,path,bd⟩ := arithmetic_answer hb lt'
      exact ih v path b hb bd
  have el : WellFounded ULess := (InvImage.wf encode wf).mono fun _ _ h => forestLess_encode h
  refine ⟨fun x => ?_⟩
  by_cases h : admitted x = true
  · obtain ⟨a,ha,rfl⟩ := (admitted_iff x).1 h
    exact pull ((el.transGen).apply (decode a)) a ha (le_of_eq (UnitForestReifier.decode_val a).symm)
  · exact Acc.intro _ (fun _ he => (h he.2.1).elim)

theorem arithmetic_wf_iff : WellFounded ForestLess ↔ WellFounded NoteLess :=
  ⟨note_wf_of_forest_wf,forest_wf_of_note_wf⟩

end LogicUnity.CrossRepo.UnitForestArithmeticReversal

#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.contexts_primitive
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.reifyC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.reifyC_roundTrip
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.costC_primitive
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.costC_spec
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.noteLess_primitive
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.answer_primitive
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.arithmetic_answer
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.arithmetic_wf_iff
#print axioms LogicUnity.CrossRepo.UnitForestArithmeticReversal.coded_answer

