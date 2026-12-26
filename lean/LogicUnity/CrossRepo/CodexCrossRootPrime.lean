import LogicUnity.CrossRepo.CodexCrossRootOutside

/-!
# CROSS-ROOT. Only prime limit tapes outside OrdG

A finite test extracts either a nontrivial isolated sum or an isolated
omega-pointer body. On a valid limit tape outside OrdG, failure of both
tests is exactly the prime condition. The naming program can recurse on
the two summands, the body, and all proper descendants by literal calls.
-/

namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawLiteralReach RawPointerWords RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc.Gen RoadCrossRoot.Walk
open RoadCrossRoot.Open
open RoadCrossRoot.Calc (stableOK stableOK_iff isolatedOK isolatedOK_iff reach_rank omega_body)
open RoadCrossRoot.Compose (unLift unLift_lift)
open RoadCrossRoot.Comp (ordG_test)
open RoadCrossRoot.Joint (Prime sum_parts omega_part)
open RoadCrossRoot.Plain.PlainArith (zero_name sum_program omega_program)
open Tail (OrdG)
open Nat.Partrec (Code)
open scoped Ordinal

set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P U Q D : Pat} {c : Code} {x y : O} {m k : ℕ}

def bodyD (P : Pat) : Pat := P.dropLast.drop 2
def hasBody (P : Pat) : Bool :=
  decide (P = omegaPointer (bodyD P) ∧ stableOK (base++bodyD P) = true ∧ isolatedOK (bodyD P) = true)
def rightD (P : Pat) (k : ℕ) : Pat := unLift (k-2) (P.drop k)
def hasSum (P : Pat) (k : ℕ) : Bool :=
  decide ((2 < k ∧ k < P.length) ∧ P = inflate (P.take k) (rightD P k) ∧
    stableOK (P.take k) = true ∧ isolatedOK (rightD P k) = true)
def cut (P : Pat) : Option ℕ := (List.range P.length).find? (hasSum P)

@[rcomp] theorem c_bodyD : Computable bodyD := by unfold bodyD; comp
@[rcomp] theorem c_hasBody : Computable hasBody := by unfold hasBody; comp
@[rcomp] theorem c_rightD : Computable fun p : Pat × ℕ => rightD p.1 p.2 := by unfold rightD; comp
@[rcomp] theorem c_hasSum : Computable fun p : Pat × ℕ => hasSum p.1 p.2 := by unfold hasSum; comp
@[rcomp] theorem c_cut : Computable cut := by unfold cut; comp

theorem body_of (v : Valid P) (b : hasBody P = true) :
    P = omegaPointer (bodyD P) ∧ Valid (base++bodyD P) ∧ Stable (base++bodyD P) ∧
      Isolated (bodyD P) ∧ 0 < (bodyD P).length := by
  obtain ⟨e,h,d⟩ := of_decide_eq_true b
  obtain ⟨u,l⟩ := omega_body (e ▸ v)
  exact ⟨e,u,(stableOK_iff u).mp h,isolatedOK_iff.mp d,l⟩

theorem sum_of (v : Valid P) (q : cut P = some k) :
    P = inflate (P.take k) (rightD P k) ∧ rightD P k ≠ [] ∧ 2 < (P.take k).length ∧
    Valid (P.take k) ∧ Stable (P.take k) ∧ Valid (base++rightD P k) ∧ Isolated (rightD P k) := by
  have h := List.find?_some q
  obtain ⟨⟨a,b⟩,e,s,d⟩ := of_decide_eq_true h
  have u : Valid (P.take k) := by
    refine v.prefix ?_ (List.take_prefix ..)
    have := v.starts.take k
    rwa [List.take_of_length_le (by change 2 ≤ k; omega)] at this
  have w : Valid (base++rightD P k) := deflate_valid u (e ▸ v)
  refine ⟨e,?_,by rw [List.length_take]; omega,u,(stableOK_iff u).mp s,w,isolatedOK_iff.mp d⟩
  intro l
  have := congrArg List.length l
  simp [rightD,unLift] at this
  omega

theorem prime_of (v : Valid P) (a : ¬ OrdG P) (l : Raw.case P = .limit)
    (b : hasBody P = false) (q : cut P = none) : Prime P := by
  refine ⟨v,l,fun h => a (RoadCrossRoot.Joint.of_composite h),?_,?_⟩
  · rintro U D rfl dn two u s _ d
    have lt : U.length < (inflate U D).length := by
      have := List.length_pos_iff.mpr dn
      simp [inflate,Lift,this]
    have t : (inflate U D).take U.length = U := by simp [inflate]
    have r : rightD (inflate U D) U.length = D := by
      rw [rightD,inflate,List.drop_left]; exact unLift_lift _ _
    refine (List.find?_eq_none.mp q) U.length (List.mem_range.mpr lt) ?_
    rw [hasSum,t,r]
    exact decide_eq_true ⟨⟨two,lt⟩,rfl,(stableOK_iff u).mpr s,isolatedOK_iff.mpr d⟩
  · rintro D rfl s d
    have e : bodyD (omegaPointer D) = D := by
      unfold bodyD omegaPointer; rw [List.dropLast_concat]; rfl
    rw [hasBody,e] at b
    exact of_decide_eq_false b ⟨rfl,(stableOK_iff (omega_body v).1).mpr s,isolatedOK_iff.mpr d⟩


/-- Calls followed by any number of further calls. -/
def Below (P Q : Pat) : Prop := ∃ R m, rawStep P m = some R ∧ Reaches R Q

/-- The strengthened induction principle needed to recurse on a proper
descendant as well as on an isolated right summand. -/
theorem sub_induction {C : Pat → Prop}
    (step : ∀ P, Valid P → Ranked P → (∀ Q, Below P Q → C Q) →
      (∀ U D, P = inflate U D → D ≠ [] → 2 < U.length → Valid U → Stable U →
        Valid (base++D) → Isolated D → C U ∧ C (base++D)) → C P)
    (v : Valid P) (r : Ranked P) : C P := by
  let tall := @RoadCrossRoot.Joint.tall
  suffices main : ∀ (a : O) (n : ℕ) (P : Pat) (_ : Valid P) (h : Acc (StepR rawStep) P),
      tall h = a → P.length = n → C P from
    main _ _ P v ((ranked_iff_acc v).mp r) rfl rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
  rintro P v h rfl rfl
  have rk := (ranked_iff_acc v).mpr h
  have down : ∀ Q, Below P Q → C Q := by
    rintro Q ⟨R,m,e,w⟩
    obtain ⟨k,l⟩ := RoadCrossRoot.Joint.tall_child h e w
    exact iha _ l _ Q (RoadCrossRoot.Joint.reach_ranked (w.tail ⟨m,e⟩) v rk).1 k rfl rfl
  refine step P v rk down ?_
  rintro U D rfl dn two vU s vD d
  refine ⟨down U (RoadCrossRoot.Joint.sum_strict dn (RoadCrossRoot.Joint.sum_reach vU s vD d rk)),?_⟩
  have k := (ranked_iff_acc vD).mp (erase_ranked vU s vD d rk)
  rcases (RoadCrossRoot.Joint.tall_right vU s k vD d h).lt_or_eq with l|l
  · exact iha _ l _ _ vD k rfl rfl
  · refine ihn _ ?_ _ vD k l rfl
    simp only [inflate,Lift,List.length_append,List.length_map]
    exact Nat.add_lt_add_right two _

/-- Evaluation of a name-returning program, with the input and output
encoded via the library's Primcodable instances. -/
def runCode (c : Code) (P : Pat) : Part CutAddr :=
  (c.eval (Encodable.encode P)).map fun n => (Encodable.decode n).getD (0,[])

theorem runCode_part : Partrec₂ runCode := by
  have h : Computable fun p : (Code × Pat) × ℕ =>
      (Encodable.decode p.2).getD ((0,[]) : CutAddr) :=
    Computable.option_getD (Computable.decode.comp .snd) (.const _)
  exact (Code.eval_part.comp Computable.fst (Computable.encode.comp Computable.snd)).map h.to₂

theorem runCode_self {F : Code × Pat →. CutAddr} (h : Partrec F) :
    ∃ c, ∀ P i, i ∈ F (c,P) → i ∈ runCode c P := by
  have d : Computable fun p : Code × ℕ => (Encodable.decode p.2).getD ([] : Pat) :=
    Computable.option_getD (Computable.decode.comp .snd) (.const _)
  let f : Code → ℕ →. ℕ := fun c n =>
    (F (c,(Encodable.decode n).getD [])).map Encodable.encode
  have hf : Partrec₂ f :=
    (h.comp (Computable.fst.pair d)).map (Computable.encode.comp Computable.snd).to₂
  obtain ⟨c,e⟩ := Code.fixed_point₂ hf
  refine ⟨c,fun P i hi => ?_⟩
  rw [runCode,e]
  simp only [f,Encodable.encodek,Option.getD_some]
  have t := Part.mem_map (fun n => (Encodable.decode n).getD ((0,[]) : CutAddr))
    (Part.mem_map Encodable.encode hi)
  simpa only [Encodable.encodek,Option.getD_some] using t

/-- A program can call the supplied subroutine on arbitrary proper
descendants of P, including any finite number of its limit entries. -/
def Subroutine (c : Code) (P : Pat) : Prop :=
  ∀ Q y, Below P Q → HasRankRaw Q y → ∃ i ∈ runCode c Q, Nm i y

def PrimeRule : Prop :=
  ∃ F : Code × Pat →. CutAddr, Partrec F ∧ ∀ P x c, Prime P → ¬ OrdG P →
    HasRankRaw P x → x < height εF → Subroutine c P → ∃ i ∈ F (c,P), Nm i x


section

variable (F : Code × Pat →. CutAddr) (add : CutAddr × CutAddr → CutAddr)
    (times : CutAddr → CutAddr) (zero one : CutAddr)

def leftTape (P : Pat) : Pat := P.take ((cut P).getD 0)
def rightTape (P : Pat) : Pat := base ++ rightD P ((cut P).getD 0)
def sumNames (c : Code) (P : Pat) : Part CutAddr :=
  (runCode c (leftTape P)).bind fun i =>
    (runCode c (rightTape P)).map fun j => add (i,j)
def timesName (c : Code) (P : Pat) : Part CutAddr :=
  (runCode c (base ++ bodyD P)).map times
def atLimit (c : Code) (P : Pat) : Part CutAddr :=
  cond (hasBody P) (timesName times c P)
    (cond (cut P).isSome (sumNames add c P) (F (c,P)))
def backOne (P : Pat) (i : CutAddr) : CutAddr :=
  cond (decide (Raw.case P = .successor)) (add (i,one)) i
def atOther (c : Code) (P : Pat) : Part CutAddr :=
  cond (decide (Raw.case P = .zero)) (Part.some zero)
    ((runCode c ((rawStep P 0).getD [])).map (backOne add one P))
def atTape (c : Code) (P : Pat) : Part CutAddr :=
  cond (decide (Raw.case P = .limit)) (atLimit F add times c P) (atOther add zero one c P)

theorem sumNames_part (ca : Computable add) : Partrec₂ (sumNames add) := by
  have l : Computable fun p : Code × Pat => leftTape p.2 := by unfold leftTape; comp
  have r : Computable fun p : (Code × Pat) × CutAddr => rightTape p.1.2 := by unfold rightTape; comp
  refine (runCode_part.comp Computable.fst l).bind ?_
  exact (runCode_part.comp (Computable.fst.comp .fst) r).map
    (ca.comp ((Computable.snd.comp .fst).pair .snd)).to₂

theorem atLimit_part (cf : Partrec F) (ca : Computable add) (ct : Computable times) :
    Partrec₂ (atLimit F add times) := by
  have b : Computable fun p : Code × Pat => base ++ bodyD p.2 := by comp
  have m : Partrec₂ (timesName times) :=
    (runCode_part.comp Computable.fst b).map (ct.comp Computable.snd).to₂
  have z : Computable fun p : Code × Pat => (cut p.2).isSome := by comp
  exact Partrec.cond (c_hasBody.comp .snd) m (Partrec.cond z (sumNames_part add ca) cf)

theorem atOther_part (ca : Computable add) : Partrec₂ (atOther add zero one) := by
  have s : Computable fun p : Code × Pat => (rawStep p.2 0).getD ([] : Pat) := by comp
  have d : Computable fun p : Code × Pat => decide (Raw.case p.2 = .zero) := by comp
  have a : Computable fun p : (Code × Pat) × CutAddr => backOne add one p.1.2 p.2 := by
    unfold backOne
    exact Computable.cond (by comp) (ca.comp (Computable.snd.pair (.const one))) .snd
  exact Partrec.cond d (Computable.const zero) ((runCode_part.comp Computable.fst s).map a.to₂)

theorem atTape_part (cf : Partrec F) (ca : Computable add) (ct : Computable times) :
    Partrec₂ (atTape F add times zero one) := by
  have d : Computable fun p : Code × Pat => decide (Raw.case p.2 = .limit) := by comp
  exact Partrec.cond d (atLimit_part F add times cf ca ct) (atOther_part add zero one ca)

end


/-- Correct naming, with the public height restriction. -/
def CorrectAt (c : Code) (P : Pat) : Prop :=
  ∀ x, HasRankRaw P x → x < height εF → ∃ i ∈ runCode c P, Nm i x

theorem subroutine_of (r : HasRankRaw P x) (l : x < height εF)
    (down : ∀ Q, Below P Q → CorrectAt c Q) : Subroutine c P := by
  rintro Q y w t
  obtain ⟨R,m,e,q⟩ := w
  obtain ⟨z,u,k⟩ := reach_rank (q.tail ⟨m,e⟩) r
  exact down _ ⟨_,_,e,q⟩ y t ((hasRankRaw_unique t k).trans_lt (u.trans_lt l))

section

variable {F : Code × Pat →. CutAddr} {add : CutAddr × CutAddr → CutAddr}
    {times : CutAddr → CutAddr} {zero one : CutAddr}

theorem atOther_ok
    (ha : ∀ i j x y, Nm i x → Nm j y → Nm (add (i,j)) (x+y)) (z : Nm zero 0) (o : Nm one 1)
    (r : HasRankRaw P x) (h : Raw.case P ≠ .limit) (d : Subroutine c P) :
    ∃ i ∈ atOther add zero one c P, Nm i x := by
  cases r with
  | zero e => exact ⟨zero,by simp [atOther,e],z⟩
  | @del P x e t =>
    have q : rawStep P 0 = some P.dropLast := by simp [rawStep,e]
    obtain ⟨i,m,k⟩ := d P.dropLast _ ⟨_,_,q,.refl _⟩ t
    exact ⟨i,by simpa [atOther,e,q,backOne] using Part.mem_map (backOne add one P) m,k⟩
  | @trans P Q x e a t =>
    have q : rawStep P 0 = some Q := by simp [rawStep,e,a]
    obtain ⟨i,m,k⟩ := d Q _ ⟨_,_,q,.refl _⟩ t
    exact ⟨i,by simpa [atOther,e,q,backOne] using Part.mem_map (backOne add one P) m,k⟩
  | @succ P x e t =>
    have q : rawStep P 0 = some P.dropLast := by simp [rawStep,e]
    obtain ⟨i,m,k⟩ := d P.dropLast _ ⟨_,_,q,.refl _⟩ t
    exact ⟨add (i,one),by simpa [atOther,e,q,backOne] using Part.mem_map (backOne add one P) m,
      ha _ _ _ _ k o⟩
  | lim _ _ e _ _ => contradiction

theorem atLimit_ok
    (hf : ∀ P x c, Prime P → ¬ OrdG P → HasRankRaw P x → x < height εF →
      Subroutine c P → ∃ i ∈ F (c,P), Nm i x)
    (ha : ∀ i j x y, Nm i x → Nm j y → Nm (add (i,j)) (x+y))
    (ht : ∀ i x, Nm i x → True → Nm (times i) (x*ω))
    (v : Valid P) (ng : ¬ OrdG P) (e : Raw.case P = .limit)
    (r : HasRankRaw P x) (l : x < height εF) (d : Subroutine c P)
    (sum : ∀ U D, P = inflate U D → D ≠ [] → 2 < U.length → Valid U → Stable U →
       Valid (base++D) → Isolated D → CorrectAt c U ∧ CorrectAt c (base++D)) :
    ∃ i ∈ atLimit F add times c P, Nm i x := by
  unfold atLimit
  cases b : hasBody P with
  | true =>
    obtain ⟨q,w,s,a,p⟩ := body_of v b
    have rr : HasRankRaw (omegaPointer (bodyD P)) x := q ▸ r
    have below : Below P (base++bodyD P) := by
      conv => lhs; rw [q]
      exact RoadCrossRoot.Joint.omega_reach w s a p ⟨_,rr⟩
    obtain ⟨y,t,rfl⟩ := omega_part w s a p rr
    obtain ⟨i,m,k⟩ := d _ _ below t
    exact ⟨times i,Part.mem_map times m,ht _ _ k trivial⟩
  | false =>
    cases q : cut P with
    | none => exact hf _ _ _ (prime_of v ng e b q) ng r l d
    | some k =>
      obtain ⟨eq,dn,u,vu,s,vd,a⟩ := sum_of v q
      obtain ⟨A,B⟩ := sum _ _ eq dn u vu s vd a
      have rr : HasRankRaw (inflate (P.take k) (rightD P k)) x := eq ▸ r
      obtain ⟨y,z,p,t,rfl⟩ := sum_parts vu s vd a rr
      obtain ⟨i,m,di⟩ := A y p (lt_of_le_of_lt le_self_add l)
      obtain ⟨j,n,dj⟩ := B z t (lt_of_le_of_lt le_add_self l)
      refine ⟨add (i,j),?_,ha _ _ _ _ di dj⟩
      change add (i,j) ∈ sumNames add c P
      simp only [sumNames,leftTape,rightTape,q,Option.getD_some]
      exact Part.mem_bind m (Part.mem_map (fun j => add (i,j)) n)
end


/-- A local program on the exceptional prime limits suffices. The code
given to the local program need only work on proper descendants. -/
theorem main_of_prime_rule (h : PrimeRule) : MainQuestion := by
  obtain ⟨F,cf,hf⟩ := h
  obtain ⟨g,cg,hg⟩ := namesG
  obtain ⟨t,ct,dom,ok⟩ := ordG_test
  obtain ⟨add,ca,ha⟩ := sum_program
  obtain ⟨times,cm,hm⟩ := omega_program
  obtain ⟨zero,hz⟩ := zero_name
  obtain ⟨one,ho⟩ := RoadCrossRoot.CtoA.ex_name (one_lt_omega0.trans RoadCrossRoot.CtoA.om_low)
  let part := atTape F add times zero one
  let step : Code × Pat →. CutAddr := fun p =>
    (t p.2).bind fun b => cond b (g p.2) (part p.1 p.2)
  have cs : Partrec step := by
    have cp : Partrec₂ part := atTape_part F add times zero one cf ca cm
    exact (ct.comp Computable.snd).bind (Partrec.cond Computable.snd
      (cg.comp (Computable.snd.comp .fst)) (cp.comp (Computable.fst.comp .fst) (Computable.snd.comp .fst)))
  obtain ⟨c,use⟩ := runCode_self cs
  refine ⟨runCode c,runCode_part.comp (.const _) .id,fun P x _ v r l => ?_⟩
  suffices a : CorrectAt c P from a _ r l
  refine sub_induction ?_ v ⟨_,r⟩
  intro P v rk down sum x r l
  obtain ⟨b,m⟩ := Part.dom_iff_mem.mp (dom P v rk)
  cases b with
  | true =>
    obtain ⟨i,u,a⟩ := hg P x ((ok P _ m).mp rfl) v r l
    exact ⟨i,use _ _ (Part.mem_bind m u),a⟩
  | false =>
    have ng : ¬ OrdG P := fun k => Bool.false_ne_true ((ok P _ m).mpr k)
    have d := subroutine_of r l down
    suffices a : ∃ i ∈ part c P, Nm i x from by
      obtain ⟨i,u,k⟩ := a
      exact ⟨i,use _ _ (Part.mem_bind m u),k⟩
    by_cases e : Raw.case P = .limit
    · simpa only [part,atTape,decide_eq_true e,cond_true] using atLimit_ok hf ha hm v ng e r l d sum
    · simpa only [part,atTape,decide_eq_false e,cond_false] using atOther_ok ha hz ho r e d

theorem main_iff_prime_rule : MainQuestion ↔ PrimeRule := by
  refine ⟨?_,main_of_prime_rule⟩
  rintro ⟨f,c,h⟩
  exact ⟨fun p => f p.2,c.comp Computable.snd,fun P x _ k _ r l _ => h P x trivial k.valid r l⟩

/-- The earlier one-entry step, restricted to prime tapes outside OrdG. -/
def PrimeStep (at' : Pat → ℕ) : Prop :=
  ∃ F : Pat × CutAddr →. CutAddr, Partrec F ∧ ∀ P Q x y i, Prime P → ¬ OrdG P →
    HasRankRaw P x → x < height εF →
    rawStep P (at' P) = some Q → HasRankRaw Q y → Nm i y → ∃ j ∈ F (P,i), Nm j x

theorem main_iff_prime_step {at' : Pat → ℕ} (ca : Computable at') :
    MainQuestion ↔ PrimeStep at' := by
  constructor
  · rintro ⟨f,c,h⟩
    exact ⟨fun p => f p.1,c.comp Computable.fst,fun P Q x y i k _ r l _ _ _ => h P x trivial k.valid r l⟩
  rintro ⟨F,c,s⟩
  let child : Pat → Pat := fun P => (rawStep P (at' P)).getD []
  have cc : Computable child :=
    Computable.option_getD (RoadCrossRoot.Comp.c_rawStep.comp (Computable.id.pair ca)) (.const _)
  refine main_of_prime_rule ⟨fun p => (runCode p.1 (child p.2)).bind fun i => F (p.2,i),?_,?_⟩
  · exact (runCode_part.comp Computable.fst (cc.comp .snd)).bind
      (c.comp ((Computable.snd.comp .fst).pair .snd)).to₂
  intro P x a k ng r l d
  have e : rawStep P (at' P) = some (child P) :=
    (RoadCrossRoot.CallsOnly.has_call r (by simp [k.limit])).2 k.limit _
  obtain ⟨y,q⟩ := ranked_on_call ⟨_,e⟩ ⟨_,r⟩
  obtain ⟨i,m,n⟩ := d _ _ ⟨_,_,e,.refl _⟩ q
  obtain ⟨j,u,v⟩ := s _ _ _ _ _ k ng r l e q n
  exact ⟨j,Part.mem_bind m u,v⟩

theorem main_iff_prime_names :
    RoadCrossRoot.Open.MainQuestion ↔ Names (fun P => Prime P ∧ ¬ OrdG P) := by
  refine ⟨fun h => h.mono fun _ _ => trivial,?_⟩
  rintro ⟨f,c,h⟩
  exact main_of_prime_rule ⟨fun p => f p.2,c.comp Computable.snd,
    fun P x _ k a r l _ => h P x ⟨k,a⟩ k.valid r l⟩

end LogicUnity.CrossRepo.CodexCrossRoot

