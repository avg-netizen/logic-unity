import LogicUnity.CrossRepo.Wilken2021W120RealizeFilteredScope

namespace LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
noncomputable section

theorem scan_min_some (l : O) (z : O) (a : List O) (i : ℕ) (s : Segment)
    (S : segLE (upsilonSeg z) s) (H : ∀ x∈a,segLE (upsilonSeg z) (upsilonSeg x)) :
    ((scan l i (some s) (a++[z])).getLast?.map Prod.snd=some (upsilonSeg z)) ∨
      ((scan l i (some s) (a++[z])).getLast?=none ∧ s=upsilonSeg z) := by
  induction a generalizing i s with
  | nil =>
    by_cases K : segLT (upsilonSeg z) s
    · left
      simp [scan,K]
    · right
      have E := toLex.injective (le_antisymm (le_of_not_gt K) S)
      simp [scan,E,segLT]
  | cons x a ih =>
    have XS := H x (by simp)
    have HT : ∀ y∈a,segLE (upsilonSeg z) (upsilonSeg y) := fun y hy => H y (List.mem_cons_of_mem _ hy)
    rcases ih (i+1) (upsilonSeg x) XS HT with R | ⟨R,E⟩
    · left
      rw [List.cons_append,scan]
      split
      · rw [show (i,upsilonSeg x)::scan l (i+1) (some (upsilonSeg x)) (a++[z]) =
          [(i,upsilonSeg x)]++scan l (i+1) (some (upsilonSeg x)) (a++[z]) by rfl,List.getLast?_append]
        cases V : (scan l (i+1) (some (upsilonSeg x)) (a++[z])).getLast? with
        | none => simp [V] at R
        | some v => simpa [V] using R
      · exact R
    · by_cases K : segLT (upsilonSeg x) s
      · left
        rw [List.cons_append,scan,if_pos K,show (i,upsilonSeg x)::scan l (i+1) (some (upsilonSeg x)) (a++[z]) =
          [(i,upsilonSeg x)]++scan l (i+1) (some (upsilonSeg x)) (a++[z]) by rfl,List.getLast?_append,R]
        simpa using E
      · right
        rw [List.cons_append,scan,if_neg K,R]
        exact ⟨rfl,(toLex.injective (le_antisymm (le_of_not_gt K) (E.symm ▸ S))).trans E⟩

theorem scan_min_none (l z : O) (a : List O) (i : ℕ) (L : z < upsilon l)
    (H : ∀ x∈a,segLE (upsilonSeg z) (upsilonSeg x)) :
    (scan l i none (a++[z])).getLast?.map Prod.snd=some (upsilonSeg z) := by
  induction a generalizing i with
  | nil => simp [scan,L]
  | cons x a ih =>
    rw [List.cons_append,scan]
    have HT : ∀ y∈a,segLE (upsilonSeg z) (upsilonSeg y) := fun y hy => H y (List.mem_cons_of_mem _ hy)
    split
    · rw [show (i,upsilonSeg x)::scan l (i+1) (some (upsilonSeg x)) (a++[z]) =
        [(i,upsilonSeg x)]++scan l (i+1) (some (upsilonSeg x)) (a++[z]) by rfl,List.getLast?_append]
      rcases scan_min_some l z a (i+1) (upsilonSeg x) (H x (by simp)) HT with E | ⟨E,R⟩
      · cases V : (scan l (i+1) (some (upsilonSeg x)) (a++[z])).getLast? with
        | none => simp [V] at E
        | some k => simpa [V] using E
      · rw [E]; simpa using R
    · exact ih (i+1) HT

theorem scan_none_above (l : O) (a : List O) (i : ℕ) (H : ∀ x∈a,upsilon l ≤ x) :
    scan l i none a=[] := by
  induction a generalizing i with
  | nil => rfl
  | cons x a ih =>
    rw [scan,if_neg (H x (by simp)).not_gt]
    exact ih (i+1) (fun y hy => H y (List.mem_cons_of_mem _ hy))

theorem max_root (i : O) : max (upsilon i) 1=1+upsilon i := by
  by_cases z : i=0
  · simp [z,upsilon_zero]
  · have e := upsilon_eps _ z
    have h : (1:O) < ω^(upsilon i) := e.symm ▸ one_lt_of_eps e
    rw [max_eq_left (one_lt_of_eps e).le]
    exact (e ▸ add_omega0_opow h).symm

private theorem find_mark {xs : List Mark} (P : xs.Pairwise (fun a b => a.1 < b.1))
    {m : Mark} (M : m∈xs) : xs.find? (fun a=>a.1 == m.1)=some m := by
  induction xs with
  | nil => simp at M
  | cons a xs ih =>
    rcases List.mem_cons.1 M with rfl | h
    · simp
    · have ne := ((List.pairwise_cons.1 P).1 _ h).ne
      simp [ne,ih (List.pairwise_cons.1 P).2 h]

theorem exact_fallback (g : Grid) (N : g ≠ []) (x : O)
    (H : ∀ a∈(assoc g).map headVal,tEnd x ≤ a) :
    let r := g++[[x]]
    let l := (initialSegment g).1
    let z := tEnd x
    if z < upsilon l then
      (fallback r r.length).value=floorBase z ∧
        virtualRefs r (fallback r r.length).address.1=segPrefix (upsilonSeg z).1 (upsilonSeg z).2
    else
      fallback r r.length=⟨(1,0),max (upsilon l) 1⟩ ∧
        virtualRefs r (fallback r r.length).address.1=[] := by
  let r := g++[[x]]
  let l := (initialSegment g).1
  let z := tEnd x
  let a := (assoc g).map headVal
  have SIG : signature r=scan l 1 none (a++[z]) := by
    simp [signature,r,l,a,z,assoc,initial_append N,headVal]
  have F : (signature r).filter (fun b=>decide (b.1 ≤ r.length))=signature r :=
    List.filter_eq_self.2 (fun m h => decide_eq_true (signature_in_domain r h).2)
  dsimp only
  by_cases L : z < upsilon l
  · rw [if_pos L]
    have M := scan_min_none l z a 1 L (fun b hb => upsilonSeg_mono (H b hb))
    rw [← SIG] at M
    cases E : (signature r).getLast? with
    | none => simp [E] at M
    | some m =>
      have eq : m.2=upsilonSeg z := by simpa [E] using M
      unfold fallback
      rw [F,E]
      constructor
      · change 1+upsilon (m.2.1+(m.2.2:O))=floorBase z
        rw [← max_root,eq]
        rfl
      · change virtualRefs r m.1=_
        rw [virtualRefs,find_mark (signature_strict r) (List.mem_of_getLast? E)]
        change segPrefix m.2.1 m.2.2=segPrefix (upsilonSeg z).1 (upsilonSeg z).2
        rw [eq]
  · rw [if_neg L]
    have M : signature r=[] := by
      rw [SIG]
      exact scan_none_above l _ 1 (fun b hb => (le_of_not_gt L).trans
        ((List.mem_append.1 hb).elim (H b) (fun h => (List.mem_singleton.1 h).symm.le)))
    have B : fallback r r.length=⟨(1,0),max (upsilon l) 1⟩ := by
      have I : initialSegment r=initialSegment g := initial_append N [[x]]
      rw [fallback,M]
      simp [I,l,max_root]
    refine ⟨B,?_⟩
    change virtualRefs r (fallback r r.length).address.1=[]
    rw [virtualRefs,M]
    rfl
end
end LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
#print axioms scan_min_some
#print axioms scan_min_none
#print axioms exact_fallback
