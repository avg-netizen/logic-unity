import LogicUnity.CrossRepo.Wilken2021W49UnitsBases

namespace LogicUnity.CrossRepo.Wilken2021W64UnitPrefixStability
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases

noncomputable section

theorem scan_filter_prefix (l : O) (i : ℕ) (s : Option Segment) (a b : List O) :
    (scan l i s (a++b)).filter (fun m => decide (m.1< i+a.length)) = scan l i s a := by
  induction a generalizing i s with
  | nil =>
    simp only [List.nil_append,List.length_nil,Nat.add_zero]
    have none : ∀ m∈scan l i s b, ¬m.1< i := fun m h => (scan_bounds _ _ _ _ m h).1.not_gt
    change (scan l i s b).filter _ = []
    apply List.filter_eq_nil_iff.2
    intro m hm
    simpa using none m hm
  | cons x xL ih =>
    have threshold : i+(x::xL).length=i+1+xL.length := by simp only [List.length_cons]; omega
    have yes : i< i+1+xL.length := by omega
    cases s with
    | none =>
      simp only [List.cons_append,scan,threshold]
      split
      · simp only [List.filter_cons,yes,decide_true,if_true,ih]
      · exact ih _ _
    | some last =>
      simp only [List.cons_append,scan,threshold]
      split
      · simp only [List.filter_cons,yes,decide_true,if_true,ih]
      · exact ih _ _

private theorem tEnd_eq_zero : tEnd (0:O)=0 := by
  have no : ¬ ∃ p : O×O, IsLastSplit p.1 p.2 0 := by
    rintro ⟨⟨a,b⟩,eq,_,hn,_⟩
    have h : b ≤ 0 := by rw [eq]; exact le_add_self
    exact hn (le_antisymm h zero_le)
  rw [tEnd,lastSplit,dif_neg no]

private theorem assoc_head (a : List O) : headVal (a.map tEnd)=tEnd (headVal a) := by
  cases a with
  | nil => exact tEnd_eq_zero.symm
  | cons a as => rfl

theorem signature_through_row (p : Grid) (a : List O) (t : Grid) :
    (signature (p++a::t)).filter (fun m => decide (m.1≤ p.length+1)) =
    signature (p++[a]) := by
  let H := fun r : Grid => r.map (fun row => tEnd (headVal row))
  have HH (r : Grid) : (assoc r).map headVal=H r := by
    simp only [assoc,List.map_map,H]
    exact List.map_congr_left fun row _ => assoc_head row
  have L : (initialSegment (p++a::t)).1 = (initialSegment (p++[a])).1 := by
    cases p <;> rfl
  have len : (H (p++[a])).length=p.length+1 := by simp [H]
  have app : H (p++a::t)=H (p++[a])++H t := by simp [H]
  unfold signature
  rw [L,HH,HH,app]
  have e : (fun m : Mark => decide (m.1≤ p.length+1)) =
      fun m : Mark => decide (m.1<1+(H (p++[a])).length) := by
    funext m
    rw [len]
    by_cases q : m.1 ≤ p.length+1
    · have r : m.1 < 1+(p.length+1) := by omega
      simp [q,r]
    · have r : ¬ m.1 < 1+(p.length+1) := by omega
      simp [q,r]
  rw [e,scan_filter_prefix]

theorem signature_head_stable (p : Grid) {a b : List O} (h : headVal a=headVal b) :
    signature (p++[a])=signature (p++[b]) := by
  have L : (initialSegment (p++[a])).1=(initialSegment (p++[b])).1 := by
    change (upsilonSeg (firstVal (p++[a]))).1=(upsilonSeg (firstVal (p++[b]))).1
    cases p with
    | nil => exact congrArg (fun x => (upsilonSeg x).1) h
    | cons => rfl
  unfold signature
  rw [L]
  simp only [assoc,List.map_append,List.map_cons,List.map_nil,assoc_head,h]

private theorem head_stable (p : Grid) {a b : List O} {t u : Grid}
    (h : headVal a=headVal b) :
    (initialSegment (p++a::t)).1=(initialSegment (p++b::u)).1 := by
  change (upsilonSeg (firstVal (p++a::t))).1=(upsilonSeg (firstVal (p++b::u))).1
  cases p with
  | nil => exact congrArg (fun x => (upsilonSeg x).1) h
  | cons => rfl

theorem fallback_head_stable (p : Grid) {a b : List O} (h : headVal a=headVal b)
    (t u : Grid) : fallback (p++a::t) (p.length+1)=fallback (p++b::u) (p.length+1) := by
  unfold fallback
  rw [signature_through_row,signature_through_row,signature_head_stable p h,head_stable p h]

private theorem earlier_eq (p : Grid) (a : List O) (t : Grid) {j : ℕ} (h : j< p.length) :
    (p++a::t)[j]?=p[j]? := List.getElem?_append_left h

private theorem endpoint_here (p : Grid) (a : List O) (t : Grid) :
    endpoint (p++a::t) (p.length+1) 1=tEnd (headVal a) := by
  unfold endpoint nth entryAt
  simp only [Nat.add_sub_cancel,Nat.sub_self]
  rw [List.getElem?_append_right (le_refl p.length)]
  cases a <;> simp [headVal]

private theorem earlier_endpoint_eq (p : Grid) (a b : List O) (t u : Grid)
    {i j : ℕ} (h : i< p.length) :
    endpoint (p++a::t) (i+1) j = endpoint (p++b::u) (i+1) j := by
  unfold endpoint nth entryAt
  simp only [Nat.add_sub_cancel,earlier_eq p a t h,earlier_eq p b u h]

theorem eligible_head_stable (p : Grid) {a b : List O} (h : headVal a=headVal b)
    (t u : Grid) (q : Pos) :
    Eligible (p++a::t) (p.length+1) q ↔ Eligible (p++b::u) (p.length+1) q := by
  have A : ∀ x y : List O, headVal x=headVal y → ∀ s v : Grid,
      Eligible (p++x::s) (p.length+1) q → Eligible (p++y::v) (p.length+1) q := by
    rintro x y e s v ⟨row,hr,hq,hc,he⟩
    have ql : q.1< p.length := by omega
    rw [earlier_eq p x s ql] at hr
    refine ⟨row,by rwa [earlier_eq p y v ql],hq,hc,?_⟩
    rwa [← earlier_endpoint_eq p x y s v ql,endpoint_here,← e,← endpoint_here p x s]
  exact ⟨A a b h t u,A b a h.symm u t⟩

theorem candidates_head_stable (p : Grid) {a b : List O} (h : headVal a=headVal b)
    (t u : Grid) : candidates (p++a::t) (p.length+1)=candidates (p++b::u) (p.length+1) := by
  ext e
  have Z (r : Grid) : toLex (ofLex e)∈candidates r (p.length+1) ↔
      Eligible r (p.length+1) (ofLex e) := candidate_exact
  change toLex (ofLex e) ∈ candidates (p++a::t) (p.length+1) ↔
    toLex (ofLex e) ∈ candidates (p++b::u) (p.length+1)
  rw [Z,Z]
  exact eligible_head_stable p h t u _

theorem unit_head_stable (p : Grid) {a b : List O} (h : headVal a=headVal b)
    (t u : Grid) : unit (p++a::t) (p.length+1)=unit (p++b::u) (p.length+1) := by
  have sets := candidates_head_stable p h t u
  by_cases H : (candidates (p++a::t) (p.length+1)).Nonempty
  · have H' : (candidates (p++b::u) (p.length+1)).Nonempty := sets ▸ H
    obtain ⟨q,qe,qmax,qa,qv⟩ := unit_max H
    obtain ⟨r,re,rmax,ra,rv⟩ := unit_max H'
    have qr : q=r := toLex.injective (le_antisymm
      (rmax _ ((eligible_head_stable p h t u _).1 qe))
      (qmax _ ((eligible_head_stable p h t u _).2 re)))
    subst r
    have j : q.1< p.length := by obtain ⟨_,_,a,_,_⟩ := qe; omega
    cases l : unit (p++a::t) (p.length+1) with
    | mk x xv =>
      cases rr : unit (p++b::u) (p.length+1) with
      | mk y yv =>
        rw [l] at qa qv
        rw [rr] at ra rv
        have e : x=y := qa.trans ra.symm
        have f : xv=yv := (qv.trans (earlier_endpoint_eq p a b t u j)).trans rv.symm
        cases e
        cases f
        rfl
  · have H' : ¬ (candidates (p++b::u) (p.length+1)).Nonempty := sets ▸ H
    rw [unit_virtual H,unit_virtual H',fallback_head_stable p h]

end
end LogicUnity.CrossRepo.Wilken2021W64UnitPrefixStability

open LogicUnity.CrossRepo.Wilken2021W64UnitPrefixStability
#print axioms scan_filter_prefix
#print axioms signature_through_row
#print axioms signature_head_stable
#print axioms fallback_head_stable
#print axioms eligible_head_stable
#print axioms candidates_head_stable
#print axioms unit_head_stable
