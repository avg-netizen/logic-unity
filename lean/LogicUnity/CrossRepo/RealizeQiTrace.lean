import LogicUnity.CrossRepo.RealizeQiSource

/-!
# Code for inherited names and words through literal Qi steps

Each point is the critical point of a code. Thus applying b to a named
point is itself a syntactic operation, using the same application node
as transport of a row word. The compiler runs entirely before evaluation.
-/

namespace LogicUnity.CrossRepo.RealizeQiTrace

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open LaverFBridge AppRibbonCopy AppMixedSuffix AppPartialCopy AppSemanticCompletion
open ReflectionCompletion RealizeQiSource

abbrev Deck := (ℕ → Code) × List Code

def source (P : Pat) : Deck := (orbitWord, program P)

def copy (P : Pat) (D : Deck) : Deck := copyData Code.app Code.app P D.1 D.2

def fill (D : Deck) (i : ℕ) (T : Row) : Deck := compData Code.app D.1 D.2 i T

def requests (P : Pat) (k : ℕ) :=
  let r := P.getD k ([],0)
  inserted P (gapLo r) (gapHi r)

def complete (P : Pat) (D : Deck) (k : ℕ) := fill D (k+1) (requests P k)

def schedule (P : Pat) :=
  (List.range P.length).reverse.filter (fun k => suitable (P.getD k ([],0)).1)

def finish : List ℕ → Pat → Deck → Deck
  | [], _, D => D
  | k :: ks, P, D => finish ks (fullcomp P (k+1)) (complete P D k)

def transient (P : Pat) (D : Deck) : Deck :=
  match copied P with
  | none => D
  | some Q => finish (schedule Q) Q (copy P D)

def truncate (D : Deck) : Deck := (D.1,D.2.dropLast)

def push (a : Code) (D : Deck) : Deck :=
  (Code.app a ∘ D.1,D.2.map (Code.app a))

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
variable (C : ComposeLaws E) (j : E.A)

def pin (c : Code) := E.crit (eval C j c)
def interpret (D : Deck) : (ℕ → α) × List E.A :=
  (pin C j ∘ D.1, D.2.map (eval C j))

@[simp] theorem pin_app (a b : Code) : pin C j (.app a b) = E.act (eval C j a) (pin C j b) :=
  E.crit_app _ _

theorem source_eq (P : Pat) : (interpret C j (source P)).1 = kappa E j := by
  funext i
  change E.crit (eval C j (orbitWord i)) = _
  rw [eval_orbit,crit_uWord]

theorem copy_eq (P : Pat) (D : Deck) :
    interpret C j (copy P D) =
      copyData E.app E.act P (interpret C j D).1 (interpret C j D).2 := by
  cases h : P.getLast? with
  | none => simp only [copy,interpret,copyData,h]
  | some r =>
    cases t : D.2.getLast? with
    | none => simp only [copy,interpret,copyData,h,List.getLast?_map,t,Option.map_none]
    | some a =>
      simp only [copy,interpret,copyData,h,List.getLast?_map,t,Option.map_some,List.map_append,
        ←List.map_take,←List.map_drop,List.map_map]
      apply Prod.ext
      · funext i
        simp only [Function.comp_apply]
        split <;> simp only [pin_app]
      · rfl

theorem fill_eq (D : Deck) (i : ℕ) (T : Row) :
    interpret C j (fill D i T) = compData E.act (interpret C j D).1 (interpret C j D).2 i T := by
  simp only [fill,interpret,compData,List.getElem?_map]
  by_cases e : (T.insertionSort (·≤·)).length = 0
  · simp only [if_pos e]
  · simp only [if_neg e]
    cases h : D.2[i-1]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some,List.map_append,List.map_replicate,List.map_drop,List.map_take]
      apply Prod.ext
      · funext y
        simp only [Function.comp_apply,compPts]
        split
        · rfl
        split
        · have e : ((T.insertionSort (·≤·)).map (pin C j ∘ D.1)).map (E.act (eval C j a)) =
              (((T.insertionSort (·≤·)).map D.1).map (Code.app a)).map (pin C j) := by
            simp only [List.map_map,Function.comp_def,pin_app]
          rw [e,List.getD_map]
        · rfl
      · rfl

structure Realized (P : Pat) (D : Deck) : Prop where
  valid : Valid P
  mono : StrictMono (interpret C j D).1
  rows : Rows E (interpret C j D).1 P (interpret C j D).2

theorem initial {P : Pat} (v : Valid P) : Realized C j P (source P) := by
  refine ⟨v,?_,?_⟩
  · rw [source_eq]
    exact kappa_strictMono _ _
  · rw [source_eq]
    exact all_rows C j v

variable {C j} {P Q : Pat} {D : Deck}

theorem Realized.length (h : Realized C j P D) : D.2.length = P.length := by
  have e := h.rows.length_eq
  simpa only [interpret,List.length_map] using e.symm

theorem Realized.last (h : Realized C j P D) : ∃ a, D.2.getLast? = some a := by
  cases e : D.2.getLast? with
  | some a => exact ⟨a,rfl⟩
  | none =>
    have l := h.length
    rw [List.getLast?_eq_none_iff.mp e,List.length_nil] at l
    have := h.valid.base_len
    omega

theorem Realized.copied (h : Realized C j P D) (run : Raw.copied P = some Q) :
    Realized C j Q (copy P D) ∧
      (interpret C j (copy P D)).1 (Q.length+1) = (interpret C j D).1 (P.length+1) ∧
      (∀ i ≤ P.length, (interpret C j (copy P D)).1 i = (interpret C j D).1 i) := by
  obtain ⟨a,ha⟩ := h.last
  have e : (interpret C j D).2.getLast? = some (eval C j a) := by
    simp only [interpret,List.getLast?_map,ha,Option.map_some]
  have g := realize_copied_exact h.valid h.rows h.mono e run
  rw [←copy_eq] at g
  obtain ⟨p,c,m,v,r,_,_,tp,hc,ct,_,lo⟩ := g
  exact ⟨⟨v,m,r⟩,ct.symm.trans (hc.trans tp),lo⟩

theorem Realized.fill (h : Realized C j P D)
    {i : ℕ} (pos : 0 < i) (inP : i≤P.length)
    {r : Row×ℕ} (er : P[i-1]'(by omega)=r) (suit : suitable r.1=true)
    (T : Row) (ord : Increasing (T.insertionSort (·≤·)))
    (bin : ∀ x∈T.insertionSort (·≤·), gapLo r<x ∧ x<gapHi r) :
    Realized C j (comp P i T) (fill D i T) ∧
      (interpret C j (fill D i T)).1 ((comp P i T).length+1) = (interpret C j D).1 (P.length+1) ∧
      (∀ k ≤ i, (interpret C j (fill D i T)).1 k = (interpret C j D).1 k) := by
  have e := realize_comp_exact h.valid h.rows h.mono pos inP er suit T ord bin
  rw [←fill_eq] at e
  obtain ⟨m,v,r,_,t,l⟩ := e
  exact ⟨⟨v,m,r⟩,t,l⟩

theorem Realized.complete (h : Realized C j P D) {k : ℕ}
    (idx : k < P.length) (suit : suitable P[k].1 = true) :
    Realized C j (fullcomp P (k+1)) (complete P D k) ∧
      (interpret C j (complete P D k)).1 ((fullcomp P (k+1)).length+1) =
        (interpret C j D).1 (P.length+1) ∧
      (∀ i ≤ k+1, (interpret C j (complete P D k)).1 i = (interpret C j D).1 i) := by
  have row := h.valid.rows k idx
  have bound : gapHi P[k] ≤ P.length := by have := (gap_bounds row suit).2.1; omega
  have sort := inserted_sort h.valid (lo:=gapLo P[k]) bound
  have eq : fullcomp P (k+1) = comp P (k+1) (requests P k) := by
    rw [fullcomp,requests,List.getD_eq_getElem _ _ idx,Nat.add_sub_cancel,List.getElem?_eq_getElem idx]
    rfl
  rw [eq,RealizeQiTrace.complete,requests,List.getD_eq_getElem _ _ idx]
  exact h.fill (i:=k+1) (by omega) (by omega) (r:=P[k]) (by simp) suit _ sort.1 sort.2

theorem Realized.finish (ks : List ℕ) :
    ∀ {P D}, Realized C j P D → ks.Pairwise (· > ·) →
      (∀ k ∈ ks, ∃ h : k < P.length, suitable P[k].1 = true) →
      let Q := ks.foldl (fun X k => fullcomp X (k+1)) P
      let F := finish ks P D
      Realized C j Q F ∧ (interpret C j F).1 (Q.length+1) = (interpret C j D).1 (P.length+1) ∧
        ∀ i ≤ 2, (interpret C j F).1 i = (interpret C j D).1 i := by
  induction ks with
  | nil => exact fun h _ _ => ⟨h,rfl,fun _ _ => rfl⟩
  | cons k ks ih =>
    intro P D h order items
    obtain ⟨hk,s⟩ := items k (by simp)
    obtain ⟨g,t,l⟩ := h.complete hk s
    obtain ⟨_,keep,len⟩ := fullcomp_post h.valid hk s
    have next : ∀ i ∈ ks, ∃ hi : i < (fullcomp P (k+1)).length,
        suitable (fullcomp P (k+1))[i].1 = true := by
      intro i hi
      obtain ⟨ip,sp⟩ := items i (by simp [hi])
      have lt := (List.pairwise_cons.mp order).1 i hi
      have eq := keep.getElem (i:=i) (by rw [List.length_take]; omega)
      rw [List.getElem_take] at eq
      exact ⟨ip.trans_le len,(congrArg (fun r : Row × ℕ => suitable r.1) eq.symm).trans sp⟩
    obtain ⟨f,t',l'⟩ := ih g (List.pairwise_cons.mp order).2 next
    have b := suitable_after_base h.valid hk s
    exact ⟨f,t'.trans t,fun i hi => (l' i hi).trans (l i (by omega))⟩

theorem Realized.transient (h : Realized C j P D) (run : M P = some Q) :
    Realized C j Q (transient P D) ∧
    (interpret C j (transient P D)).1 (Q.length+1) = (interpret C j D).1 (P.length+1) ∧
    ∀ i ≤ 2, (interpret C j (transient P D)).1 i = (interpret C j D).1 i := by
  unfold M at run
  obtain ⟨R,e,rfl⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨g,t,l⟩ := h.copied e
  have order : (schedule R).Pairwise (· > ·) :=
    List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse
  have items : ∀ k ∈ schedule R, ∃ h : k < R.length, suitable R[k].1 = true := by
    intro k hk
    obtain ⟨m,s⟩ := List.mem_filter.mp hk
    have idx := List.mem_range.mp (List.mem_reverse.mp m)
    exact ⟨idx,by simpa only [List.getD_eq_getElem _ _ idx] using s⟩
  have endResult := Realized.finish (C:=C) (j:=j) _ g order items
  rw [RealizeQiTrace.transient,e]
  exact ⟨endResult.1,endResult.2.1.trans t,fun i hi =>
    (endResult.2.2 i hi).trans (l i (hi.trans h.valid.base_len))⟩

theorem Realized.truncate (h : Realized C j P D) (len : 2 < P.length) :
    Realized C j P.dropLast (truncate D) := by
  refine ⟨h.valid.dropLast len,h.mono,?_⟩
  have e := take_rows h.rows (Nat.sub_le P.length 1)
  rw [List.dropLast_eq_take]
  simpa only [RealizeQiTrace.truncate,interpret,List.dropLast_eq_take,List.map_take,List.length_map,h.length] using e

theorem Realized.push (h : Realized C j P D) (a : Code) : Realized C j P (push a D) := by
  have pins : (interpret C j (RealizeQiTrace.push a D)).1 = E.act (eval C j a) ∘ (interpret C j D).1 :=
    funext fun _ => E.crit_app _ _
  refine ⟨h.valid,?_,?_⟩
  · rw [pins]
    exact (E.act_strictMono _).comp h.mono
  · rw [pins]
    have r := h.rows
    have aux {P : Pat} {θ : ℕ → α} {ws : List E.A} (r : Rows E θ P ws) :
        Rows E (E.act (eval C j a) ∘ θ) P (ws.map (E.app (eval C j a))) := by
      induction r with
      | nil => exact .nil
      | cons u _ ih =>
        exact .cons (by simpa only [List.map_map] using rowActs_app E u (eval C j a)) ih
    simpa only [interpret,RealizeQiTrace.push,List.map_map,Function.comp_def,eval] using aux r

end LogicUnity.CrossRepo.RealizeQiTrace

#print axioms LogicUnity.CrossRepo.RealizeQiTrace.copy_eq
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.fill_eq
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.copied
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.complete
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.transient
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.truncate
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.push
