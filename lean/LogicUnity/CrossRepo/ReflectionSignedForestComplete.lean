import LogicUnity.CrossRepo.ReflectionForestParseProof
import LogicUnity.CrossRepo.ReflectionTwoScaleNativeAge

/-! Complete parsing and rejection for the signed two-scale finite
language. Everything is bounded to the checked canonical region. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestComplete
open Ordinal Order TwoScaleCore TwoScaleExact TwoScaleNativeAge
open TwoScaleAllocator TwoScaleInitial TwoScaleTransfer
open ForestFootprint ForestParseProof SignedForestCheck SignedForestSolver
abbrev O := Ordinal.{0}

def raw {n : ℕ} (ls : List (Literal n)) : RawPairs :=
  (positives ls).map (fun p => (p.1.val,p.2.val))

theorem has_middle {n : ℕ} {ls : List (Literal n)} (C : LeastSignedSupport.Chart n)
    (yes : Satisfies C.points ls) {a c : Fin n} (mark : (a,c)∈positives ls) :
    ∃ i : Fin n, a < i ∧ i < c := by
  obtain ⟨lit,lm,ep⟩ := List.mem_filterMap.mp mark
  by_cases sign : lit.sign=true
  · simp only [sign,if_true] at ep
    obtain ⟨ha,hc⟩ := (endp_iff lit a c).mp ep
    have last : (lit.pins.map C.points).getLast?=some (C.points c) := by
      rw [List.getLast?_map,hc]; rfl
    obtain ⟨inc,len,step,_,_,_⟩ := (exact_two_scale _ (C.cap c) _ _ last).mp ((yes lit lm).mpr sign)
    have sorted : lit.pins.Pairwise (· < ·) := (List.pairwise_map.mp inc).imp C.inc.lt_iff_lt.mp
    have sz : 3 ≤ lit.pins.length := by simp only [List.length_map] at len; omega
    have ea : lit.pins[0]?=some a := by rwa [←List.head?_eq_getElem?]
    have ec : lit.pins[lit.pins.length-1]?=some c := by rwa [←List.getLast?_eq_getElem?]
    have h1 : lit.pins[0]'(by omega)=a := (List.getElem?_eq_some_iff.mp ea).2
    have h2 : lit.pins[lit.pins.length-1]'(by omega)=c := (List.getElem?_eq_some_iff.mp ec).2
    refine ⟨lit.pins[1]'(by omega),?_,?_⟩
    · rw [←h1]
      exact List.pairwise_iff_getElem.mp sorted 0 1 (by omega) (by omega) (by omega)
    · rw [←h2]
      exact List.pairwise_iff_getElem.mp sorted 1 (lit.pins.length-1) (by omega) (by omega) (by omega)
  · simp [sign] at ep

theorem raw_wf {n : ℕ} {ls : List (Literal n)} (C : LeastSignedSupport.Chart n)
    (yes : Satisfies C.points ls) : Wf (raw ls) 0 n := by
  refine ⟨?_,?_,?_⟩
  · intro p pm
    obtain ⟨⟨a,c⟩,mark,rfl⟩ := List.mem_map.mp pm
    obtain ⟨i,ai,ic⟩ := has_middle C yes mark
    exact ⟨Nat.zero_le _,Nat.lt_of_le_of_lt ai ic,c.prop⟩
  · intro p pm q qm
    obtain ⟨⟨a,c⟩,mark,rfl⟩ := List.mem_map.mp pm
    obtain ⟨⟨b,d⟩,mark',rfl⟩ := List.mem_map.mp qm
    rcases all_laminar (positives_preserved C yes mark) (positives_preserved C yes mark') with
        ⟨ea,ec⟩|lt|lt|⟨lt,hi⟩|⟨lt,hi⟩
    · exact Or.inl (Prod.ext (congrArg Fin.val (C.inc.injective ea)) (congrArg Fin.val (C.inc.injective ec)))
    · exact Or.inr (Or.inl (C.inc.lt_iff_lt.mp lt))
    · exact Or.inr (Or.inr (Or.inl (C.inc.lt_iff_lt.mp lt)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C.inc.lt_iff_lt.mp lt,C.inc.lt_iff_lt.mp hi⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨C.inc.lt_iff_lt.mp lt,C.inc.lt_iff_lt.mp hi⟩)))
  · intro p pm q qm r rm h1 h2
    obtain ⟨⟨a,f⟩,mark,rfl⟩ := List.mem_map.mp pm
    obtain ⟨⟨b,e⟩,mark',rfl⟩ := List.mem_map.mp qm
    obtain ⟨⟨c,d⟩,mark'',rfl⟩ := List.mem_map.mp rm
    exact no_three_actual (positives_preserved C yes mark) (positives_preserved C yes mark')
      (positives_preserved C yes mark'') (C.inc h1.1) (C.inc h2.1) (C.inc h2.2) (C.inc h1.2)

theorem check_of_real {plan : List Block} {ls : List (Literal (start plan).pts.length)}
    (good : Good plan) (matchReq : ∀ a c, (a,c)∈req (start plan) ↔ (a,c)∈positives ls)
    (C : LeastSignedSupport.Chart (start plan).pts.length)
    (yes : Satisfies C.points ls) : check plan ls=true := by
  unfold check
  rw [Bool.and_eq_true]
  refine ⟨?_,?_⟩
  · rw [Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr (fun b bm => (goodBlock_iff b).mpr (good b bm)),
      (matchPairs_iff _ _).mpr matchReq⟩
  · apply List.all_eq_true.mpr
    intro lit lm
    apply beq_iff_eq.mpr
    cases sign : lit.sign with
    | false =>
      cases test : truth (start plan) lit with
      | false => rfl
      | true =>
        have forced := (truth_iff _ _).mp test
        have f := LeastSignedSupport.forced_is_true C
          (fun a c h => positives_preserved C yes ((matchReq a c).mp h)) forced
        have impossible := (yes lit lm).mp f
        simp [sign] at impossible
    | true =>
      apply (truth_iff _ _).mpr
      have f := (yes lit lm).mpr sign
      cases h : lit.pins.getLast? with
      | none =>
        have last : (lit.pins.map C.points).getLast?=none := by simp [List.getLast?_map,h]
        have hx : lit.pins=[] := List.getLast?_eq_none_iff.mp h
        simp [hx,Fact] at f
      | some c =>
        have last : (lit.pins.map C.points).getLast?=some (C.points c) := by rw [List.getLast?_map,h]; rfl
        obtain ⟨inc,len,step,a,head,_⟩ := (exact_two_scale _ (C.cap c) _ _ last).mp f
        rw [List.head?_map] at head
        obtain ⟨b,hb,_⟩ := Option.map_eq_some_iff.mp head
        have ep := (endp_iff lit b c).mpr ⟨hb,h⟩
        have pm : (b,c)∈positives ls := List.mem_filterMap.mpr ⟨lit,lm,by simp [sign,ep]⟩
        exact ⟨(List.pairwise_map.mp inc).imp C.inc.lt_iff_lt.mp,by simpa using len,step,b,c,hb,h,(matchReq _ _).mpr pm⟩

theorem raw_resize {n m : ℕ} (ls : List (Literal n)) (e : n=m) :
    raw (ls.map (resize e))=raw ls := by
  subst m
  rw [show resize (rfl : n=n)=id from funext resize_refl,List.map_id]

theorem footprints_match {plan : List Block}
    (ls : List (Literal (start plan).pts.length))
    (fp : ∀ p, p∈(shape plan).links ↔ p∈raw ls) :
    ∀ a c, (a,c)∈req (start plan) ↔ (a,c)∈positives ls := by
  intro a c
  change ((start plan).pts.get a,(start plan).pts.get c)∈(start plan).pairs ↔ (a,c)∈positives ls
  rw [matches_indices (start_matches plan) (fun x y h =>
    (actual (start_valid plan)).inc.injective (congrArg LeastFiniteCoords.ordinal h)),fp]
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,m,e⟩ := List.mem_map.mp h
    have ia : i=a := Fin.ext (congrArg Prod.fst e)
    have jc : j=c := Fin.ext (congrArg Prod.snd e)
    rwa [←ia,←jc]
  · exact fun h => List.mem_map.mpr ⟨(a,c),h,rfl⟩

theorem solve_some_of_real {n : ℕ} {ls : List (Literal n)}
    (C : LeastSignedSupport.Chart n) (yes : Satisfies C.points ls) :
    ∃ s, solve ls=some s := by
  let plan := parse ls
  have valid := raw_wf C yes
  have spec := blocks_exact n n (raw ls) 0 (by omega) valid
  change Over (shape plan) (raw ls) 0 n ∧ Good plan at spec
  let B := start plan
  have width : n=B.pts.length := by
    rw [(start_matches plan).length,spec.1.1,Nat.sub_zero]
  let ls' := ls.map (resize width)
  let C' : LeastSignedSupport.Chart B.pts.length :=
    ⟨C.points ∘ Fin.cast width.symm,fun _ _ lt => C.inc lt,fun i => C.cap (Fin.cast width.symm i)⟩
  have yes' : Satisfies C'.points ls' := by
    intro lit lm
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp lm
    have mm := yes x xm
    change Fact ((x.pins.map (Fin.cast width)).map (C.points ∘ Fin.cast width.symm)) x.step ↔ x.sign=true
    rwa [List.map_map,show (C.points ∘ Fin.cast width.symm) ∘ Fin.cast width=C.points by
      funext i; simp [Function.comp_def]]
  have fp : ∀ p, p∈(shape plan).links ↔ p∈raw ls' := by
    intro p
    rw [raw_resize]
    have h := spec.1.2 p
    simpa [shift] using h
  have ok := check_of_real spec.2 (footprints_match ls' fp) C' yes'
  refine ⟨⟨plan,width⟩,?_⟩
  change (if e : n=(start plan).pts.length then
    if check plan (ls.map (resize e)) then some (⟨plan,e⟩ : Solution n) else none else none)=some ⟨plan,width⟩
  rw [dif_pos width,if_pos ok]

noncomputable def Solution.chart {n : ℕ} (s : Solution n) : LeastSignedSupport.Chart n :=
  ⟨s.points,fun _ _ lt => (actual (start_valid s.plan)).inc lt,fun i => (actual (start_valid s.plan)).cap (Fin.cast s.width i)⟩

/-- Failure is now a genuine impossibility certificate for the
entire checked canonical two-scale fragment. -/
theorem solve_none_iff {n : ℕ} (ls : List (Literal n)) :
    solve ls=none ↔ ¬ ∃ C : LeastSignedSupport.Chart n, Satisfies C.points ls := by
  constructor
  · intro none ⟨C,yes⟩
    obtain ⟨s,eq⟩ := solve_some_of_real C yes
    rw [none] at eq
    cases eq
  · intro no
    cases eq : solve ls with
    | none => rfl
    | some s =>
      exact (no ⟨Solution.chart s,(solve_sound_and_least eq).1⟩).elim

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestComplete

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestComplete.solve_some_of_real
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SignedForestComplete.solve_none_iff
