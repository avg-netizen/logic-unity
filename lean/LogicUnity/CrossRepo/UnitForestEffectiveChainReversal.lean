import LogicUnity.CrossRepo.UnitForestArithmeticReversal

namespace LogicUnity.CrossRepo.UnitForestEffectiveChainReversal

open LogicUnity.TrackA LogicUnity.CrossRepo.UnitForestNF
open UnitForestArithmeticReversal
open UnitForestNumericCalls (encode good good_iff edgeCode edgeCode_spec unitCall call_correct)
open UnitForestNumericComparator (reprNF compareNat compareNat_lt_iff)
open UnitForestNumericNormalization (evalC evalC_spec evalC_admitted admitted admitted_iff)

def Desc (R : ℕ → ℕ → Prop) (w : ℕ → ℕ) : Prop := ∀ n, R (w (n+1)) (w n)

theorem note_trans {a b c} (x : NoteLess a b) (y : NoteLess b c) : NoteLess a c := by
  obtain ⟨i,hi,rfl⟩ := (admitted_iff a).1 x.1
  obtain ⟨j,hj,rfl⟩ := (admitted_iff b).1 y.1
  obtain ⟨k,hk,rfl⟩ := (admitted_iff c).1 y.2.1
  exact ⟨x.1,y.2.1,(compareNat_lt_iff hi hk).2
    (((compareNat_lt_iff hi hj).1 x.2.2).trans ((compareNat_lt_iff hj hk).1 y.2.2))⟩

theorem strict_below_ge {a b c} (ab : NoteLess a b)
    (hc : admitted c = true) (cb : compareNat c b ≠ 1) : NoteLess a c := by
  obtain ⟨i,hi,rfl⟩ := (admitted_iff a).1 ab.1
  obtain ⟨j,hj,rfl⟩ := (admitted_iff b).1 ab.2.1
  obtain ⟨k,hk,rfl⟩ := (admitted_iff c).1 hc
  exact ⟨ab.1,hc,(compareNat_lt_iff hi hk).2
    (((compareNat_lt_iff hi hj).1 ab.2.2).trans_le
      (le_of_not_gt (fun h => cb ((compareNat_lt_iff hk hj).2 h))))⟩

theorem edge_numeric {p q : ℕ} (h : ForestLess q p) :
    good p = true ∧ good q = true ∧
      (NoteLess (evalC q) (evalC p) ∨ (evalC q = evalC p ∧ stepsC q < stepsC p)) := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨u,v,rfl,rfl,run⟩ := (edgeCode_spec p j q).1 hj
  have gu := UnitForestNumericCalls.good_encode u
  have gv := UnitForestNumericCalls.good_encode v
  refine ⟨gu,gv,?_⟩
  rcases unitCall_descent run with lt|⟨eq,sz⟩
  · refine .inl ⟨evalC_admitted gv,evalC_admitted gu,?_⟩
    rw [evalC_spec,evalC_spec,compareNat_lt_iff (norm_evalU v) (norm_evalU u),val_evalU,val_evalU]
    exact lt
  · refine .inr ⟨?_,?_⟩
    · rw [evalC_spec,evalC_spec,(evalU_eq_iff _ _).2 eq]
    · simpa [stepsC,UnitForestNumericCalls.run_correct] using sz

theorem transient_run {p : ℕ} (hp : good p=true) (hs : stepsC p ≠ 0) :
    edgeCode p 0 (mC p) = true ∧ good (mC p) = true ∧
      evalC (mC p) = evalC p ∧ stepsC (mC p) + 1 = stepsC p := by
  obtain ⟨u,rfl⟩ := (good_iff p).1 hp
  have h : u.steps ≠ 0 := by simpa [stepsC,UnitForestNumericCalls.run_correct] using hs
  have e : unitCall u 0 = some u.M := by simp [unitCall,h]
  have eq : mC (encode u)=encode u.M := by simp [mC,UnitForestNumericCalls.run_correct]
  rw [eq]
  refine ⟨(edgeCode_spec ..).2 ⟨u,u.M,rfl,rfl,e⟩,
    UnitForestNumericCalls.good_encode _,?_,?_⟩
  · rw [evalC_spec,evalC_spec,(evalU_eq_iff _ _).2 (U.t_M u h)]
  · simp only [stepsC,UnitForestNumericCalls.run_correct]
    have := U.steps_M u h
    omega

theorem ready_answer {p a : ℕ} (hp : good p=true) (hs : stepsC p = 0)
    (ha : NoteLess a (evalC p)) :
    ∃ q, answer p a = some q ∧ edgeCode p (indexC p a) q = true ∧ good q = true ∧
      compareNat (evalC q) a ≠ 1 := by
  obtain ⟨u,rfl⟩ := (good_iff p).1 hp
  obtain ⟨b,hb,rfl⟩ := (admitted_iff a).1 ha.1
  have hz : u.steps=0 := by simpa [stepsC,UnitForestNumericCalls.run_correct] using hs
  have lt := ha.2.2
  rw [evalC_spec,compareNat_lt_iff hb (norm_evalU u),val_evalU] at lt
  obtain ⟨call,bd,ix⟩ := stable_answer hz hb lt
  let c := UnitForestCofinalBound.nextStable u b
  refine ⟨encode c.2,?_,(edgeCode_spec ..).2 ⟨u,c.2,rfl,rfl,ix.symm ▸ call⟩,
    UnitForestNumericCalls.good_encode _,?_⟩
  · have eq : stableC (encode u)=encode u := by simp [stableC_spec,hz]
    unfold answer
    rw [eq,ix]
    unfold c
    rw [call_correct,call]
    rfl
  · intro alt
    rw [evalC_spec,compareNat_lt_iff (norm_evalU c.2) hb,val_evalU] at alt
    exact alt.not_ge bd

/-- The relative primitive recursion consumes one oracle entry each
tick. It can retain the same input index while spending a literal M. -/
def tick (a : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if stepsC s.1 = 0 then ((answer s.1 a).getD 0,s.2+1) else (mC s.1,s.2)

def pullState (a : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (reifyC (a 0),0)
  | n+1 => let s := pullState a n; tick (a (s.2+1)) s

def pull (a : ℕ → ℕ) (n : ℕ) : ℕ := (pullState a n).1

def admissible (a : ℕ → ℕ) (s : ℕ × ℕ) : Prop :=
  good s.1 = true ∧ admitted (a s.2)=true ∧ compareNat (evalC s.1) (a s.2) ≠ 1

theorem tick_correct {a : ℕ → ℕ} (h : Desc NoteLess a) {s : ℕ × ℕ}
    (inv : admissible a s) :
    ForestLess (tick (a (s.2+1)) s).1 s.1 ∧ admissible a (tick (a (s.2+1)) s) := by
  obtain ⟨gp,ga,ge⟩ := inv
  by_cases hs : stepsC s.1 = 0
  · obtain ⟨q,run,edge,gq,bd⟩ := ready_answer gp hs
      (strict_below_ge (h s.2) (evalC_admitted gp) ge)
    simp only [tick,hs,if_true,run,Option.getD_some]
    exact ⟨⟨_,edge⟩,gq,(h s.2).1,bd⟩
  · obtain ⟨e,gq,eq,_⟩ := transient_run gp hs
    simp only [tick,hs,if_false]
    exact ⟨⟨0,e⟩,gq,ga,eq.symm ▸ ge⟩

theorem pull_invariant {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∀ n, admissible a (pullState a n) := by
  intro n
  induction n with
  | zero =>
    have ha := (h 0).2.1
    have ⟨good,ev⟩ := reifyC_roundTrip ha
    refine ⟨good,ha,?_⟩
    change compareNat (evalC (reifyC (a 0))) (a 0) ≠ 1
    obtain ⟨i,hi,eq⟩ := (admitted_iff (a 0)).1 ha
    rw [ev,←eq]
    exact fun h => (lt_irrefl _) ((compareNat_lt_iff hi hi).1 h)
  | succ n ih => exact (tick_correct h ih).2

theorem pull_desc {a : ℕ → ℕ} (h : Desc NoteLess a) : Desc ForestLess (pull a) :=
  fun n => (tick_correct h (pull_invariant h n)).1

theorem steps_primitive : Primrec stepsC :=
  Primrec.fst.comp (UnitForestNumericCalls.run_primitive.comp (Primrec.const 0) Primrec.id)

theorem m_primitive : Primrec mC :=
  Primrec.fst.comp (Primrec.snd.comp (UnitForestNumericCalls.run_primitive.comp (Primrec.const 0) Primrec.id))

theorem tick_primitive : Primrec₂ tick := by
  have p := Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ))
  have k := Primrec.snd.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ))
  exact (Primrec.ite (Primrec.eq.comp (steps_primitive.comp p) (Primrec.const 0))
    (Primrec.pair ((Primrec.option_getD.comp (answer_primitive.comp p Primrec.fst)
      (Primrec.const 0))) (Primrec.succ.comp k))
    (Primrec.pair (m_primitive.comp p) k)).to₂

theorem pull_countdown {a : ℕ → ℕ} (h : Desc NoteLess a) (n : ℕ) :
    ∀ j≤stepsC (pull a n),
      (pullState a (n+j)).2 = (pullState a n).2 ∧
      stepsC (pull a (n+j)) = stepsC (pull a n)-j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    obtain ⟨idx,dec⟩ := ih (by omega)
    have nz : stepsC (pull a (n+j)) ≠ 0 := by omega
    have inv := pull_invariant h (n+j)
    obtain ⟨_,_,_,drop⟩ := transient_run inv.1 nz
    change stepsC (mC (pull a (n+j))) + 1 = stepsC (pull a (n+j)) at drop
    have step : pullState a (n+(j+1)) = (mC (pull a (n+j)),(pullState a (n+j)).2) := by
      change tick (a ((pullState a (n+j)).2+1)) (pullState a (n+j)) = _
      exact if_neg nz
    change (pullState a (n+(j+1))).2 = _ ∧ stepsC (pullState a (n+(j+1))).1 = _
    rw [step,idx]
    change _ = _ ∧ stepsC (mC (pull a (n+j))) = _
    omega

theorem pull_progress {a : ℕ → ℕ} (h : Desc NoteLess a) (n : ℕ) :
    (pullState a (n+stepsC (pull a n)+1)).2 = (pullState a n).2+1 := by
  obtain ⟨idx,zero⟩ := pull_countdown h n (stepsC (pull a n)) le_rfl
  have sz : stepsC (pull a (n+stepsC (pull a n)))=0 := by omega
  change (tick _ (pullState a (n+stepsC (pull a n)))).2 = _
  simp [tick,show stepsC (pullState a (n+stepsC (pull a n))).1 = 0 from sz,idx]

/-- Scan at most fuel many input edges, returning the first endpoint
whose edge strictly dropped the value, or the final scanned position. -/
def seek (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,i => i
  | n+1,i =>
    if compareNat (evalC (a (i+1))) (evalC (a i)) = 1 then i+1 else seek a n (i+1)

theorem seek_bounded (a : ℕ → ℕ) : ∀ fuel i, i ≤ seek a fuel i ∧ seek a fuel i ≤ i+fuel := by
  intro fuel
  induction fuel with
  | zero => simp [seek]
  | succ fuel ih =>
    intro i
    have base := ih (i+1)
    unfold seek
    split <;> omega

theorem seek_strict {a : ℕ → ℕ} (h : Desc ForestLess a) :
    ∀ fuel i, stepsC (a i) < fuel →
      i < seek a fuel i ∧ NoteLess (evalC (a (seek a fuel i))) (evalC (a i)) := by
  intro fuel
  induction fuel with
  | zero => intro i hn; omega
  | succ fuel ih =>
    intro i hf
    obtain ⟨gp,gq,alt⟩ := edge_numeric (h i)
    rcases alt with lt|⟨eq,ds⟩
    · simpa [seek,lt.2.2] using (show i < i+1 ∧ NoteLess (evalC (a (i+1))) (evalC (a i)) from ⟨by omega,lt⟩)
    · have nez : compareNat (evalC (a (i+1))) (evalC (a i)) ≠ 1 := by
        rw [eq]
        obtain ⟨b,hb,rep⟩ := (admitted_iff _).1 (evalC_admitted gp)
        rw [←rep]
        exact fun z => (lt_irrefl _) ((compareNat_lt_iff hb hb).1 z)
      obtain ⟨inc,drop⟩ := ih (i+1) (by omega)
      simp only [seek,nez,if_false]
      exact ⟨by omega,eq ▸ drop⟩

def pushIndex (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => let i := pushIndex a n; seek a (stepsC (a i)+1) i

def push (a : ℕ → ℕ) (n : ℕ) : ℕ := evalC (a (pushIndex a n))

theorem push_desc {a : ℕ → ℕ} (h : Desc ForestLess a) : Desc NoteLess (push a) :=
  fun n => (seek_strict h (stepsC (a (pushIndex a n))+1) (pushIndex a n) (by omega)).2

/-- A chain-level equivalence via explicit recursive functions, not via
accessibility, well-founded recursion or the extraction of a path. -/
theorem effective_chain_iff :
    (∃ a, Desc ForestLess a) ↔ (∃ a, Desc NoteLess a) :=
  ⟨fun ⟨a,h⟩ => ⟨push a,push_desc h⟩,fun ⟨a,h⟩ => ⟨pull a,pull_desc h⟩⟩

/-- The reverse reduction computes the actual raw edge label, so an
RCA-style use need not collect existential witnesses by choice. -/
def pullLabel (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  let s := pullState a n
  if stepsC s.1 = 0 then indexC s.1 (a (s.2+1)) else 0

theorem pull_label_correct {a : ℕ → ℕ} (h : Desc NoteLess a) (n : ℕ) :
    edgeCode (pull a n) (pullLabel a n) (pull a (n+1)) = true := by
  let s := pullState a n
  obtain ⟨gp,_,ge⟩ := pull_invariant h n
  change edgeCode s.1 (if stepsC s.1=0 then indexC s.1 (a (s.2+1)) else 0)
    (tick (a (s.2+1)) s).1 = true
  by_cases hs : stepsC s.1=0
  · obtain ⟨q,run,ec,_,_⟩ := ready_answer gp hs (strict_below_ge (h s.2) (evalC_admitted gp) ge)
    change answer s.1 (a (s.2+1)) = some q at run
    simp only [tick,hs,if_true,run,Option.getD_some]
    exact ec
  · obtain ⟨ec,_,_,_⟩ := transient_run gp hs
    simpa [tick,hs] using ec

theorem index_primitive : Primrec₂ indexC := by
  unfold indexC
  exact (Primrec.ite
    ((Primrec.eq.comp (UnitForestNumericCalls.tag_primitive.comp Primrec.fst) (Primrec.const 1)).and
      (Primrec.eq.comp (UnitForestNumericCalls.last_primitive.comp Primrec.fst) (Primrec.const 0)))
    (Primrec.const 0) (Primrec.nat_max.comp (Primrec.const 1) (costC_primitive.comp Primrec.snd))).to₂

end LogicUnity.CrossRepo.UnitForestEffectiveChainReversal
#print axioms LogicUnity.CrossRepo.UnitForestEffectiveChainReversal.tick_primitive
#print axioms LogicUnity.CrossRepo.UnitForestEffectiveChainReversal.pull_desc
#print axioms LogicUnity.CrossRepo.UnitForestEffectiveChainReversal.pull_progress
#print axioms LogicUnity.CrossRepo.UnitForestEffectiveChainReversal.seek_strict
#print axioms LogicUnity.CrossRepo.UnitForestEffectiveChainReversal.pull_label_correct
#print axioms LogicUnity.CrossRepo.UnitForestEffectiveChainReversal.index_primitive
#print axioms LogicUnity.CrossRepo.UnitForestEffectiveChainReversal.effective_chain_iff
