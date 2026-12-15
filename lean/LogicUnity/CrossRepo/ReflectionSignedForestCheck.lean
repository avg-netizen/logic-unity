import LogicUnity.CrossRepo.ReflectionTwoScaleTransfer

/-! A proof-carrying check of a proposed forest against arbitrary
finite signed rows. Search or parsing is a separate concern. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestCheck

open Ordinal Order TwoScaleCore TwoScaleExact
open LeastFiniteCoords TwoScaleAllocator TwoScaleInitial TwoScaleTransfer
open ExactTerminalCover (Pair)
abbrev O := Ordinal.{0}

structure Literal (n : ℕ) where
  pins : List (Fin n)
  step : ℕ
  sign : Bool
  deriving DecidableEq, Repr

def endp {n : ℕ} (lit : Literal n) : Option (Pair n) := do
  let a ← lit.pins.head?
  let c ← lit.pins.getLast?
  pure (a,c)

def positives {n : ℕ} (ls : List (Literal n)) : List (Pair n) :=
  ls.filterMap (fun lit => if lit.sign then endp lit else none)

def hit (B : Pack) (p : Pair B.pts.length) : Bool := decide ((B.pts.get p.1,B.pts.get p.2)∈B.pairs)

theorem hit_iff (B : Pack) (p : Pair B.pts.length) : hit B p=true ↔ p∈req B := by
  simp only [hit,decide_eq_true_eq]
  rfl

def truth (B : Pack) (lit : Literal B.pts.length) : Bool :=
  decide (lit.pins.Pairwise (· < ·) ∧ lit.pins.length=lit.step+1 ∧ 2 ≤ lit.step) &&
    match endp lit with
    | none => false
    | some p => hit B p

theorem endp_iff {n : ℕ} (lit : Literal n) (a c : Fin n) :
    endp lit=some (a,c) ↔ lit.pins.head?=some a ∧ lit.pins.getLast?=some c := by
  unfold endp
  cases lit.pins.head? <;> cases lit.pins.getLast? <;> simp

theorem truth_iff (B : Pack) (lit : Literal B.pts.length) :
    truth B lit=true ↔ LeastSignedSupport.Forced (req B) lit.pins lit.step := by
  cases e : endp lit with
  | none =>
    constructor
    · simp [truth,e]
    · rintro ⟨_,_,_,a,c,ha,hc,_⟩
      have h := (endp_iff lit a c).mpr ⟨ha,hc⟩
      simp [e] at h
  | some p =>
    rcases p with ⟨a,c⟩
    have h := (endp_iff lit a c).mp e
    simp only [truth,e,Bool.and_eq_true,decide_eq_true_eq,hit_iff,LeastSignedSupport.Forced]
    constructor
    · rintro ⟨⟨inc,len,step⟩,e⟩
      exact ⟨inc,len,step,a,c,h.1,h.2,e⟩
    · rintro ⟨inc,len,step,u,v,hu,hv,m⟩
      have au : a=u := Option.some.inj (h.1.symm.trans hu)
      have cv : c=v := Option.some.inj (h.2.symm.trans hv)
      exact ⟨⟨inc,len,step⟩,au.symm ▸ cv.symm ▸ m⟩

def active : Flat → Bool
  | .free => false
  | .pair _ => true

def goodBlock : Block → Bool
  | .flat _ => true
  | .long body => body.any active

theorem goodBlock_iff (b : Block) : goodBlock b=true ↔ GoodBlock b := by
  cases b with
  | flat a => simp [goodBlock,GoodBlock]
  | long body =>
    simp only [goodBlock,List.any_eq_true,GoodBlock]
    constructor
    · rintro ⟨a,am,aa⟩
      cases a with
      | free => cases aa
      | pair n => exact ⟨n,am⟩
    · rintro ⟨n,nm⟩
      exact ⟨.pair n,nm,rfl⟩

def matchPairs (B : Pack) (ls : List (Literal B.pts.length)) : Bool :=
  let range := List.finRange B.pts.length
  range.all fun a => range.all fun c => hit B (a,c) == decide ((a,c)∈positives ls)

theorem matchPairs_iff (B : Pack) (ls : List (Literal B.pts.length)) :
    matchPairs B ls=true ↔ ∀ a c, (a,c)∈req B ↔ (a,c)∈positives ls := by
  simp only [matchPairs,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq]
  exact ⟨fun h a c => by rw [←hit_iff,h a c,decide_eq_true_eq],
    fun h a c => by
      have e := (hit_iff B (a,c)).trans (h a c)
      cases b : hit B (a,c) <;> simp_all⟩

def check (plan : List Block) (ls : List (Literal (start plan).pts.length)) : Bool :=
  (plan.all goodBlock && matchPairs (start plan) ls) &&
    ls.all (fun lit => truth (start plan) lit == lit.sign)

def Satisfies {n : ℕ} (points : Fin n → O) (ls : List (Literal n)) : Prop :=
  ∀ lit∈ls, Fact (lit.pins.map points) lit.step ↔ lit.sign=true

theorem check_parts {plan : List Block} {ls : List (Literal (start plan).pts.length)}
    (ok : check plan ls=true) :
    Good plan ∧ (∀ a c, (a,c)∈req (start plan) ↔ (a,c)∈positives ls) ∧
      Satisfies (actual (start_valid plan)).points ls := by
  have h : ((plan.all goodBlock=true ∧ matchPairs (start plan) ls=true) ∧
      ∀ lit∈ls, truth (start plan) lit=lit.sign) := by
    simpa only [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] using ok
  refine ⟨fun b bm => (goodBlock_iff b).mp (List.all_eq_true.mp h.1.1 b bm),
    (matchPairs_iff _ _).mp h.1.2,?_⟩
  intro lit lm
  change Fact (lit.pins.map (fun i => ordinal ((start plan).pts.get i))) lit.step ↔ lit.sign=true
  rw [start_signed,←truth_iff,h.2 lit lm]

theorem positives_preserved {n : ℕ} {ls : List (Literal n)} (C : LeastSignedSupport.Chart n)
    (satisfies : Satisfies C.points ls) {a c : Fin n} (mark : (a,c)∈positives ls) :
    Ends (C.points a) (C.points c) := by
  obtain ⟨lit,lm,ep⟩ := List.mem_filterMap.mp mark
  by_cases sign : lit.sign=true
  · simp only [sign,if_true] at ep
    obtain ⟨ha,hc⟩ := (endp_iff lit a c).mp ep
    have start : (lit.pins.map C.points).head?=some (C.points a) := by
      rw [List.head?_map,ha]; rfl
    have last : (lit.pins.map C.points).getLast?=some (C.points c) := by
      rw [List.getLast?_map,hc]; rfl
    obtain ⟨_,_,_,b,bh,h⟩ := (exact_two_scale _ (C.cap c) _ _ last).mp ((satisfies lit lm).mpr sign)
    exact (Option.some.inj (bh.symm.trans start)) ▸ h
  · simp [sign] at ep

theorem check_least {plan : List Block} {ls : List (Literal (start plan).pts.length)}
    (ok : check plan ls=true) (C : LeastSignedSupport.Chart (start plan).pts.length)
    (satisfies : Satisfies C.points ls) :
    ∀ i, (actual (start_valid plan)).points i ≤ C.points i := by
  classical
  let B := start plan
  have props := start_valid plan
  have idxInj : Function.Injective B.pts.get := by
    have inc := (actual props).inc
    intro i j e
    exact inc.injective (congrArg ordinal e)
  let f (x : Coord) : O :=
    if h : ∃ i, B.pts.get i=x then C.points (Classical.choose h) else 0
  have fPt (i : Fin B.pts.length) : f (B.pts.get i)=C.points i := by
    have ex : ∃ j, B.pts.get j=B.pts.get i := ⟨i,rfl⟩
    unfold f
    rw [dif_pos ex,idxInj (Classical.choose_spec ex)]
  have sorted : Increasing f B := by
    unfold Increasing
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    have il : i < B.pts.length := by simpa using hi
    have jl : j < B.pts.length := by simpa using hj
    change (B.pts.map f)[i] < (B.pts.map f)[j]
    rw [List.getElem_map,List.getElem_map]
    exact (fPt ⟨i,il⟩).symm ▸ (fPt ⟨j,jl⟩).symm ▸ C.inc (show (⟨i,il⟩ : Fin B.pts.length) < ⟨j,jl⟩ from ij)
  obtain ⟨good,matchReq,_⟩ := check_parts ok
  have kept : Keeps f B := by
    intro p pm
    obtain ⟨hm,rm,_⟩ := props.marks p pm
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp hm
    obtain ⟨c,hc⟩ := List.mem_iff_get.mp rm
    have wanted : (a,c)∈positives ls := (matchReq a c).mp (by
      change (B.pts.get a,B.pts.get c)∈B.pairs
      rwa [ha,hc])
    rw [←ha,←hc,fPt,fPt]
    exact positives_preserved C satisfies wanted
  have min := start_le_of_footprint good sorted kept
  intro i
  have bound := (List.forall₂_iff_get.mp min).2 i.val i.prop (by simp [i.prop])
  change ordinal (B.pts.get i) ≤ (B.pts.map f)[i.val] at bound
  rw [List.getElem_map] at bound
  exact (fPt i) ▸ bound

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestCheck

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestCheck.check_parts
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestCheck.check_least
