import LogicUnity.Lanes.AstraA8.WideCompletion
import LogicUnity.CrossRepo.RawRelativeClosure

/-! An exact projection of the excess-width rows of a literal call.
Completion changes names and inserts faces, but neither creates nor erases
any excess-width row of the ordinary copy. -/
namespace LogicUnity.Lanes.AstraA8.Wide.Excess
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawCallOrder RawTransientClosure RawMacroLeaves RawRelativeClosure
open LogicUnity.Lanes.AstraA9
variable {P Q C D : Pat} {r : R} {i k : ℕ}

def mark (r : R) : Option (ℕ×ℕ) :=
  if 2*r.2+1<r.1.length then some (r.1.length,r.2) else none

def trace (P : Pat) : List (ℕ×ℕ) := P.filterMap mark

@[simp] theorem trace_append (P Q : Pat) : trace (P++Q)=trace P++trace Q := by
  simp [trace]

@[simp] theorem trace_map (P : Pat) (f : ℕ→ℕ) : trace (P.map (mapRow f))=trace P := by
  simp [trace,List.filterMap_map,mark,mapRow]

theorem trace_empty (h : ∀ r∈P, r.1.length≤2*r.2+1) : trace P=[] := by
  induction P with
  | nil => rfl
  | cons r P ih =>
    have e : mark r=none := if_neg (not_lt.mpr (h r (by simp)))
    have a := ih (fun t mt=>h t (List.mem_cons_of_mem _ mt))
    simp only [trace,List.filterMap_cons,e]
    exact a

theorem face_trace (row : RowAt i r) (s : suitable r.1=true) (T : Row) :
    trace (compBlock r i T)=[] := by
  apply trace_empty
  intro t mt
  have size := (suitable_size row s).1
  rw [faces] at mt
  rcases List.mem_append.mp mt with a|b
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp a
    have h := List.mem_range.mp hj
    simp only [List.length_append,List.length_take,List.length_dropLast,List.length_drop,
      List.length_range']
    omega
  · simp only [List.mem_singleton] at b
    subst t
    simp only [List.length_append,List.length_take,List.length_dropLast,List.length_drop,
      List.length_range']
    omega

theorem trace_put (row : RowAt i r) (s : suitable r.1=true) (T : Row) :
    trace (put r i T D)=trace D := by
  simp [put,face_trace row s]

theorem trace_expand (v : Valid C) (h : k≤C.length) (D : Pat) :
    trace (expand C k D)=trace (C.take k)++trace D := by
  induction k generalizing D with
  | zero => rfl
  | succ k ih =>
    have idx : k<C.length := h
    rw [expand,List.getD_eq_getElem _ _ idx,List.take_succ_eq_append_getElem idx,trace_append]
    by_cases su : suitable C[k].1=true
    · have t := v.rows k idx
      have none : trace [C[k]]=[] :=
        trace_empty (by intro r m; simp only [List.mem_singleton] at m; subst r; exact (suitable_size t su).1.le)
      rw [if_pos su,ih idx.le _,trace_put t su,none,List.append_nil]
    · rw [if_neg su,ih idx.le _]
      change trace (C.take k) ++ trace ([C[k]]++D) = _
      rw [trace_append,List.append_assoc]

@[simp] theorem trace_finish (v : Valid C) : trace (finish C)=trace C := by
  rw [finish,trace_expand v le_rfl,List.take_length]
  simp [trace]

theorem trace_M (v : Valid (P++[r])) (sz : 2≤P.length) (e : M (P++[r])=some Q) :
    trace Q=trace P++trace (spanRows P r) := by
  obtain ⟨p,s,rfl⟩ := (M_iff v sz).mp e
  have cp := (copy_iff v sz).mpr ⟨p,s,rfl⟩
  rw [trace_finish (copied_valid v cp),image,trace_append,trace_map]

def repeatTrace (T : List (ℕ×ℕ)) : ℕ → List (ℕ×ℕ)
  | 0 => []
  | n+1 => repeatTrace T n ++ T

theorem trace_copies (a : ℕ) (B : Pat) (n : ℕ) :
    trace (copies a B n)=repeatTrace (trace B) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [RawTransientClosure.copies,repeatTrace,trace_append,trace_map,ih]

theorem trace_limit (v : Valid P) (lim : Raw.case P=.limit) (e : rawStep P i=some Q) :
    ∃ Y a, P=Y++[nodeRow a (Y.length+1)] ∧ trace P=trace Y ∧
      trace Q=trace (Y.take (a-1))++repeatTrace (trace (Y.drop (a-1))) (2^(i+1)) := by
  obtain ⟨Y,a,rfl,lo,hi⟩ := limit_node v lim
  have eq := node_step v lo hi i
  rw [e] at eq
  obtain rfl := Option.some.inj eq
  refine ⟨Y,a,rfl,?_,by rw [trace_append,trace_copies]⟩
  have b : a≠0 := by omega
  simp [trace,nodeRow,b,mark]

#print axioms trace_append
#print axioms trace_map
#print axioms trace_empty
#print axioms face_trace
#print axioms trace_put
#print axioms trace_expand
#print axioms trace_finish
#print axioms trace_M
#print axioms trace_copies
#print axioms trace_limit

/-- No descendant can invent a new excess-width shape, even when
completion produces unboundedly wide balanced faces. -/
theorem trace_subset (sub : P ⊆ Q) : trace P ⊆ trace Q := by
  intro a h
  obtain ⟨t,m,e⟩ := List.mem_filterMap.mp h
  exact List.mem_filterMap.mpr ⟨t,sub m,e⟩

theorem repeat_subset (T : List (ℕ×ℕ)) (n : ℕ) : repeatTrace T n ⊆ T := by
  induction n with
  | zero => intro x h; exact (List.not_mem_nil h).elim
  | succ n ih =>
    intro x h
    exact (List.mem_append.mp h).elim (fun a=>ih a) id

theorem trace_step (v : Valid P) (e : StepR rawStep Q P) : trace Q ⊆ trace P := by
  obtain ⟨j,h⟩ := e
  cases cs : Raw.case P with
  | zero => exact (step_zero cs h).elim
  | del =>
    rw [step_del cs h]
    exact trace_subset (List.dropLast_prefix P).subset
  | successor =>
    rw [step_succ cs h]
    exact trace_subset (List.dropLast_prefix P).subset
  | limit =>
    obtain ⟨Y,a,_,old,new⟩ := trace_limit v cs h
    rw [old,new]
    intro x mx
    rcases List.mem_append.mp mx with m|m
    · exact trace_subset (List.take_prefix ..).subset m
    · exact trace_subset (fun _ hp=>List.mem_of_mem_drop hp) (repeat_subset _ _ m)
  | M =>
    obtain nil|⟨Z,t,rfl⟩ := nil_or_last P
    · have n := v.base_len; rw [nil] at n; simp at n
    have ns := case_nonzero_size v (by rw [cs]; decide)
    have sz : 2≤Z.length := by simp at ns;omega
    have mm : M (Z++[t])=some Q := by
      by_cases e0 : j=0
      · simpa [rawStep,cs,e0] using h
      simp [rawStep,cs,e0] at h
    rw [trace_M v sz mm,trace_append]
    intro x mx
    rcases List.mem_append.mp mx with m|m
    · exact List.mem_append_left _ m
    · exact List.mem_append_left _ (trace_subset (fun _ z=>List.mem_of_mem_drop (List.mem_of_mem_take z)) m)

theorem trace_under (vp : Valid P) (u : Under P Q) :
    Valid Q ∧ trace Q ⊆ trace P := by
  induction u with
  | self => exact ⟨vp,fun _ h=>h⟩
  | pre _ sub b ih =>
    exact ⟨ih.1.prefix b sub,fun _ m=>ih.2 (trace_subset sub.subset m)⟩
  | step _ go ih =>
    exact ⟨(by obtain ⟨_,e⟩ := go; exact raw_call_valid ih.1 e),fun _ m=>ih.2 (trace_step ih.1 go m)⟩

#print axioms trace_subset
#print axioms repeat_subset
#print axioms trace_step
#print axioms trace_under

end LogicUnity.Lanes.AstraA8.Wide.Excess

