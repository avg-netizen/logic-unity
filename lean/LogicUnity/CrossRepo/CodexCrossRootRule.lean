import LogicUnity.CrossRepo.CodexCrossRootFlat

/-!
# CROSS-ROOT. A local rule with access to every earlier tape

The recursive program is allowed to ask for a name of any valid tape of
smaller rank. Equal rank is also allowed if the height of equal-rank
calls decreases, or stays the same with a shorter input.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

open Tail (OrdG)
open RoadCrossRoot.Plain.PlainArith (zero_name omega_program)
open RoadCrossRoot.Joint (omega_part sum_parts)

/-- The subroutine must return a name on every valid, ranked earlier tape. -/
def Earlier (c : Code) (P : Pat) (x : O) : Prop :=
  ∀ Q y, Valid Q → HasRankRaw Q y → Before P x Q y → ∃ i ∈ runCode c Q, Nm i y

theorem Earlier.down (d : Earlier c P x) (v : Valid P) (r : HasRankRaw P x) :
    Subroutine c P := by
  intro Q y h t
  have j := before_below r h t
  obtain ⟨W,m,e,w⟩ := h
  exact d Q y (RoadCrossRoot.Joint.reach_ranked (w.tail ⟨m,e⟩) v ⟨_,r⟩).1 t j

def RuleOn (K : Pat → Prop) : Prop :=
  ∃ f : Code × Pat →. CutAddr, Partrec f ∧ ∀ P x c, K P → Valid P →
    HasRankRaw P x → x < height εF → Earlier c P x → ∃ i ∈ f (c,P), Nm i x

variable {G K : Pat → Prop}

theorem rule_mono (g : RuleOn G) (sub : ∀ P, K P → G P) : RuleOn K := by
  obtain ⟨f,c,h⟩ := g
  exact ⟨f,c,fun P x k p => h P x k (sub P p)⟩

theorem rule_names (g : Names G) : RuleOn G := by
  obtain ⟨f,c,h⟩ := g
  exact ⟨fun p => f p.2,c.comp Computable.snd,fun P x _ k v r l _ => h P x k v r l⟩

theorem rule_remove {test : Pat → Bool} (t : Computable test)
    (iff : ∀ P, test P = true ↔ G P) (h : RuleOn G) :
    RuleOn K ↔ RuleOn (fun P => K P ∧ ¬ G P) := by
  refine ⟨fun z => rule_mono z (fun _ k => k.1),?_⟩
  obtain ⟨f,c,s⟩ := h
  rintro ⟨g,d,o⟩
  refine ⟨fun p => cond (test p.2) (f p) (g p),Partrec.cond (t.comp .snd) c d,?_⟩
  intro P x a k v r l u
  cases e : test P with
  | true => simpa only [e,cond_true] using s P x a ((iff P).mp e) v r l u
  | false =>
    have m : ¬ G P := fun w => Bool.false_ne_true (e.symm.trans ((iff P).mpr w))
    simpa only [e,cond_false] using o P x a ⟨k,m⟩ v r l u

abbrev PrimeG (P : Pat) := Prime P ∧ ¬ OrdG P

theorem before_right (eq : P = inflate U D) (two : 2 < U.length)
    (u : Valid U) (s : Stable U) (v : Valid (base++D)) (d : Isolated D)
    (a : HasRankRaw U x) (b : HasRankRaw (base++D) y) :
    Before P (x+y) (base++D) y := by
  subst P
  refine before_order le_add_self (flat_sum u s a v d b) ?_
  simp only [inflate,Lift,List.length_append,List.length_map]
  exact Nat.add_lt_add_right two _

theorem atLimit_earlier {F : Code × Pat →. CutAddr} {add : CutAddr × CutAddr → CutAddr}
    {times : CutAddr → CutAddr}
    (hf : ∀ P x c, PrimeG P → Valid P → HasRankRaw P x → x < height εF →
      Earlier c P x → ∃ i ∈ F (c,P), Nm i x)
    (ha : ∀ i j x y, Nm i x → Nm j y → Nm (add (i,j)) (x+y))
    (ht : ∀ i x, Nm i x → True → Nm (times i) (x*ω))
    (v : Valid P) (ng : ¬ OrdG P) (e : Raw.case P = .limit)
    (r : HasRankRaw P x) (l : x < height εF) (u : Earlier c P x) :
    ∃ i ∈ atLimit F add times c P, Nm i x := by
  have d := u.down v r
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
    | none => exact hf _ _ _ ⟨prime_of v ng e b q,ng⟩ v r l u
    | some k =>
      obtain ⟨eq,dn,two,vu,s,vd,a⟩ := sum_of v q
      have rr : HasRankRaw (inflate (P.take k) (rightD P k)) x := eq ▸ r
      obtain ⟨y,z,p,t,rfl⟩ := sum_parts vu s vd a rr
      have below : Below P (P.take k) := by
        conv => lhs; rw [eq]
        exact RoadCrossRoot.Joint.sum_strict dn (RoadCrossRoot.Joint.sum_reach vu s vd a ⟨_,rr⟩)
      obtain ⟨i,m,di⟩ := d _ _ below p
      obtain ⟨j,n,dj⟩ := u _ _ vd t (before_right eq two vu s vd a p t)
      refine ⟨add (i,j),?_,ha _ _ _ _ di dj⟩
      change add (i,j) ∈ sumNames add c P
      simp only [sumNames,leftTape,rightTape,q,Option.getD_some]
      exact Part.mem_bind m (Part.mem_map (fun j => add (i,j)) n)

theorem main_iff_prime_earlier : MainQuestion ↔ RuleOn PrimeG := by
  refine ⟨fun h => rule_names (h.mono fun _ _ => trivial),?_⟩
  rintro ⟨F,cf,hf⟩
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
  suffices a : x < height εF → ∃ i ∈ runCode c P, Nm i x from a l
  refine before_induction (C:=fun P x => x < height εF → ∃ i ∈ runCode c P, Nm i x) ?_ v r
  intro P x v r ih l
  obtain ⟨b,m⟩ := Part.dom_iff_mem.mp (dom P v ⟨_,r⟩)
  cases b with
  | true =>
    obtain ⟨i,u,a⟩ := hg P x ((ok P _ m).mp rfl) v r l
    exact ⟨i,use _ _ (Part.mem_bind m u),a⟩
  | false =>
    have ng : ¬ OrdG P := fun k => Bool.false_ne_true ((ok P _ m).mpr k)
    have d : Earlier c P x := fun Q y w t k => ih Q y w t k (k.le.trans_lt l)
    suffices a : ∃ i ∈ part c P, Nm i x from by
      obtain ⟨i,u,k⟩ := a
      exact ⟨i,use _ _ (Part.mem_bind m u),k⟩
    by_cases e : Raw.case P = .limit
    · simpa only [part,atTape,decide_eq_true e,cond_true] using atLimit_earlier hf ha hm v ng e r l d
    · simpa only [part,atTape,decide_eq_false e,cond_false] using atOther_ok ha hz ho r e (d.down v r)

theorem main_iff_earlier : MainQuestion ↔ RuleOn Residual := by
  have t := rule_remove (K:=PrimeG) treeTest_comp (fun _ => treeTest_iff) (rule_names names_tree)
  exact main_iff_prime_earlier.trans (t.trans
    ⟨fun h => rule_mono h fun _ k => ⟨⟨k.1,k.2.1⟩,k.2.2⟩,
     fun h => rule_mono h fun _ k => ⟨k.1.1,k.1.2,k.2⟩⟩)

end LogicUnity.CrossRepo.CodexCrossRoot

