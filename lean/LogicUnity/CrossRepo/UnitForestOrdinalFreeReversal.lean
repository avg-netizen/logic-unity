import LogicUnity.CrossRepo.UnitForestSyntacticCofinal

namespace LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal

open LogicUnity.TrackA EffectiveSelfIndexedEpsilon EffectiveSelfIndexedEpsilonOrder
open UnitForestCompressedPrimitive (enc enc_inj admissibleC admissibleC_exact admissibleC_primitive
  lessC lessC_exact lessC_primitive normC normC_exact normC_primitive reifC reifC_exact
  reifC_primitive compressed_numeric_roundTrip arithmetic_edge)
open UnitForestSyntacticCofinal (challengeIndex challengeIndex_primitive ready_literal_reply)
open UnitForestArithmeticReversal (stepsC mC)
open UnitForestNumericCalls (encode encode_injective good good_iff good_encode edgeCode edgeCode_spec
  unitCall call call_correct call_primitive)

def Desc (R : ℕ → ℕ → Prop) (a : ℕ → ℕ) : Prop := ∀ n, R (a (n+1)) (a n)

def NoteLess (b a : ℕ) : Prop :=
  admissibleC b ∧ admissibleC a ∧ lessC b a=true

def ForestLess (q p : ℕ) : Prop := ∃ j, edgeCode p j q=true

theorem admitted_norm {p : ℕ} (h : good p=true) : admissibleC (normC p) := by
  obtain ⟨u,rfl⟩ := (good_iff p).1 h
  rw [normC_exact]
  exact (admissibleC_exact _).2 ⟨_,UnitForestSyntacticDescent.norm_valid u,rfl⟩

theorem strict_below_ge {a b c} (ab : NoteLess a b) (hc : admissibleC c)
    (cb : lessC c b=false) : NoteLess a c := by
  obtain ⟨i,hi,rfl⟩ := (admissibleC_exact a).1 ab.1
  obtain ⟨j,hj,rfl⟩ := (admissibleC_exact b).1 ab.2.1
  obtain ⟨k,hk,rfl⟩ := (admissibleC_exact c).1 hc
  have h := ab.2.2
  rw [lessC_exact] at h cb
  have lo := (not_less_iff_le hk hj).1 cb
  exact ⟨ab.1,hc,by rw [lessC_exact]; exact less_of_lt_of_le h lo⟩

theorem no_self_less {a : ℕ} (h : admissibleC a) : lessC a a=false := by
  obtain ⟨a,_,rfl⟩ := (admissibleC_exact a).1 h
  rw [lessC_exact,less_irrefl]

theorem reif_good {a : ℕ} (h : admissibleC a) :
    good (reifC a)=true ∧ normC (reifC a)=a := by
  obtain ⟨c,hc,rfl⟩ := (admissibleC_exact a).1 h
  exact ⟨reifC_exact c ▸ good_encode _,compressed_numeric_roundTrip hc⟩

theorem moving_reply {p : ℕ} (hp : good p=true) (hs : stepsC p≠0) :
    edgeCode p 0 (mC p)=true ∧ good (mC p)=true ∧ normC (mC p)=normC p ∧
      stepsC (mC p)+1=stepsC p := by
  obtain ⟨u,rfl⟩ := (good_iff p).1 hp
  have h : u.steps≠0 := by simpa [stepsC,UnitForestNumericCalls.run_correct] using hs
  have run : unitCall u 0=some u.M := by simp [unitCall,h]
  have eq : mC (encode u)=encode u.M := by simp [mC,UnitForestNumericCalls.run_correct]
  rw [eq]
  refine ⟨(edgeCode_spec ..).2 ⟨u,u.M,rfl,rfl,run⟩,good_encode _,?_,?_⟩
  · rw [normC_exact,normC_exact,UnitForestSyntacticDescent.norm_M]
  · simpa [stepsC,UnitForestNumericCalls.run_correct] using U.steps_M u h

theorem ready_reply {p a : ℕ} (hp : good p=true) (hs : stepsC p=0)
    (h : NoteLess a (normC p)) :
    ∃ q, call p (challengeIndex p a)=some q ∧ edgeCode p (challengeIndex p a) q=true ∧
      good q=true ∧ lessC (normC q) a=false := by
  obtain ⟨u,rfl⟩ := (good_iff p).1 hp
  have st : u.steps=0 := by simpa [stepsC,UnitForestNumericCalls.run_correct] using hs
  obtain ⟨q,ec,g,le⟩ := ready_literal_reply st h.1 h.2.2
  obtain ⟨w,v,k,eq,run⟩ := (edgeCode_spec _ _ _).1 ec
  have uw := encode_injective k
  subst w
  refine ⟨q,?_,ec,g,le⟩
  rw [call_correct,run,←eq]
  rfl

def tick (a : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if stepsC s.1=0 then ((call s.1 (challengeIndex s.1 a)).getD 0,s.2+1)
  else (mC s.1,s.2)

theorem steps_primitive : Primrec stepsC :=
  Primrec.fst.comp (UnitForestNumericCalls.run_primitive.comp (Primrec.const 0) Primrec.id)

theorem m_primitive : Primrec mC :=
  Primrec.fst.comp (Primrec.snd.comp (UnitForestNumericCalls.run_primitive.comp (Primrec.const 0) Primrec.id))

theorem tick_primitive : Primrec₂ tick := by
  have p := Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ))
  have k := Primrec.snd.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ))
  have st := steps_primitive.comp p
  have m := m_primitive.comp p
  exact (Primrec.ite (Primrec.eq.comp st (Primrec.const 0))
    (Primrec.pair (Primrec.option_getD.comp
      (call_primitive.comp p (challengeIndex_primitive.comp p Primrec.fst)) (Primrec.const 0))
      (Primrec.succ.comp k))
    (Primrec.pair m k)).to₂

def label (a : ℕ) (s : ℕ × ℕ) : ℕ :=
  if stepsC s.1=0 then challengeIndex s.1 a else 0

theorem label_primitive : Primrec₂ label := by
  have p := Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ))
  exact (Primrec.ite
    (Primrec.eq.comp (steps_primitive.comp p) (Primrec.const 0))
    (challengeIndex_primitive.comp p Primrec.fst) (Primrec.const 0)).to₂

def pullState (a : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (reifC (a 0),0)
  | n+1 => let s := pullState a n; tick (a (s.2+1)) s

def pull (a : ℕ → ℕ) (n : ℕ) : ℕ := (pullState a n).1
def pullLabel (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  let s := pullState a n
  label (a (s.2+1)) s

def Inv (a : ℕ → ℕ) (s : ℕ × ℕ) : Prop :=
  good s.1=true ∧ admissibleC (a s.2) ∧ lessC (normC s.1) (a s.2)=false

theorem tick_correct {a : ℕ → ℕ} (h : Desc NoteLess a) {s : ℕ × ℕ}
    (inv : Inv a s) :
    let x := a (s.2+1)
    let t := tick x s
    edgeCode s.1 (label x s) t.1=true ∧ Inv a t := by
  obtain ⟨gp,ga,ge⟩ := inv
  by_cases hs : stepsC s.1=0
  · obtain ⟨q,run,edge,gq,bd⟩ := ready_reply gp hs (strict_below_ge (h s.2) (admitted_norm gp) ge)
    simp only [tick,label,hs,if_true,run,Option.getD_some]
    exact ⟨edge,gq,(h s.2).1,bd⟩
  · obtain ⟨e,gq,eq,_⟩ := moving_reply gp hs
    simp only [tick,label,hs,if_false]
    exact ⟨e,gq,ga,eq.symm ▸ ge⟩

theorem pull_invariant {a : ℕ → ℕ} (h : Desc NoteLess a) :
    ∀ n, Inv a (pullState a n) := by
  intro n
  induction n with
  | zero =>
    have ha := (h 0).2.1
    obtain ⟨g,ev⟩ := reif_good ha
    refine ⟨g,ha,?_⟩
    change lessC (normC (reifC (a 0))) (a 0)=false
    rw [ev]
    exact no_self_less ha
  | succ n ih => exact (tick_correct h ih).2

theorem pull_labels {a : ℕ → ℕ} (h : Desc NoteLess a) (n : ℕ) :
    edgeCode (pull a n) (pullLabel a n) (pull a (n+1))=true :=
  (tick_correct h (pull_invariant h n)).1

theorem pull_desc {a : ℕ → ℕ} (h : Desc NoteLess a) : Desc ForestLess (pull a) :=
  fun n => ⟨pullLabel a n,pull_labels h n⟩

def seek (a : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,i => i
  | n+1,i =>
    if lessC (normC (a (i+1))) (normC (a i)) then i+1 else seek a n (i+1)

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
    ∀ fuel i, stepsC (a i)<fuel →
      i < seek a fuel i ∧ NoteLess (normC (a (seek a fuel i))) (normC (a i)) := by
  intro fuel
  induction fuel with
  | zero => intro i hn; omega
  | succ fuel ih =>
    intro i hf
    obtain ⟨j,hj⟩ := h i
    obtain ⟨gp,gq,alt⟩ := arithmetic_edge hj
    rcases alt with lt|⟨eq,ds⟩
    · simp only [seek,lt,if_true]
      exact ⟨by omega,gq,gp,lt⟩
    · have alt : lessC (normC (a (i+1))) (normC (a i))=false := by rw [eq]; exact no_self_less gp
      obtain ⟨inc,drop⟩ := ih (i+1) (by omega)
      simp only [seek,alt,Bool.false_eq_true,if_false]
      exact ⟨by omega,eq ▸ drop⟩

def pushIndex (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => let i := pushIndex a n; seek a (stepsC (a i)+1) i

def push (a : ℕ → ℕ) (n : ℕ) : ℕ := normC (a (pushIndex a n))

theorem push_desc {a : ℕ → ℕ} (h : Desc ForestLess a) : Desc NoteLess (push a) :=
  fun n => (seek_strict h (stepsC (a (pushIndex a n))+1) (pushIndex a n) (by omega)).2

theorem chain_iff :
    (∃ a, Desc ForestLess a) ↔ (∃ a, Desc NoteLess a) :=
  ⟨fun ⟨a,h⟩ => ⟨push a,push_desc h⟩,fun ⟨a,h⟩ => ⟨pull a,pull_desc h⟩⟩

theorem no_chain_iff :
    (¬∃ a, Desc ForestLess a) ↔ (¬∃ a, Desc NoteLess a) :=
  not_congr chain_iff

/-- Arithmetic input edges can carry their witness labels; the
reverse map computes them rather than choosing them. -/
def Labelled (a l : ℕ → ℕ) : Prop := ∀ n, edgeCode (a n) (l n) (a (n+1))=true

theorem labelled_chain_iff :
    (∃ a l, Labelled a l) ↔ (∃ a, Desc NoteLess a) :=
  ⟨fun ⟨a,l,h⟩ => ⟨push a,push_desc (fun n => ⟨l n,h n⟩)⟩,
    fun ⟨a,h⟩ => ⟨pull a,pullLabel a,pull_labels h⟩⟩

theorem no_labelled_chain_iff :
    (¬∃ a l, Labelled a l) ↔ (¬∃ a, Desc NoteLess a) :=
  not_congr labelled_chain_iff

end LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal
#print axioms LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal.tick_primitive
#print axioms LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal.label_primitive
#print axioms LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal.pull_labels
#print axioms LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal.push_desc
#print axioms LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal.no_chain_iff
#print axioms LogicUnity.CrossRepo.UnitForestOrdinalFreeReversal.no_labelled_chain_iff
