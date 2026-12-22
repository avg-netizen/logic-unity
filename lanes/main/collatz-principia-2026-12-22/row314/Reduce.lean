import Combined

/-! A total finite reduction on comparison indices. No reachability
oracle enters the computation. At most three comparisons are returned. -/
namespace Row314

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def locate (f : F) (n : ℕ) := (n - f.b)/f.s

theorem locate_eq (f : F) (t : ℕ) :
    f.atN (locate f (f.atN t)) = f.atN t := by
  unfold locate F.atN
  by_cases z : f.s=0
  · simp [z]
  · rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero z)]

def seek (n : ℕ) : List Link → Option ℕ
  | [] => none
  | r::rs => if r.hi.atN (locate r.hi n) = n then
      some (r.lo.atN (locate r.hi n)) else seek n rs

theorem seek_none {n : ℕ} {rs : List Link} (h : seek n rs=none) :
    ¬ ∃ r ∈ rs, ∃ t, r.hi.atN t=n := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [seek] at h
    split at h
    · contradiction
    · rename_i no
      rintro ⟨f,hf,t,rfl⟩
      rcases List.mem_cons.mp hf with rfl|mem
      · exact no (locate_eq _ _)
      · exact ih h ⟨_,mem,t,rfl⟩

theorem seek_some {P : ℕ → Prop} (inv : Inv P) {n k : ℕ} {rs : List Link}
    (good : rs.all Link.good) (h : seek n rs=some k) :
    k<n ∧ (Test P n ↔ Test P k) := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at good
    rw [seek] at h
    split at h
    · rename_i he
      injection h with e
      obtain ⟨lt,_,v⟩ := Link.sound good.1 (locate r.hi n)
      have u := v P inv
      rw [he,e] at lt u
      exact ⟨lt,u⟩
    · exact ih good.2 h

def strip : List ℕ → List ℕ
  | [] => []
  | n::ns => if T^[24] (X n) = T^[24] (Y n) then strip ns else n::strip ns

def holds (P : ℕ → Prop) : List ℕ → Prop
  | [] => True
  | n::ns => Test P n ↔ holds P ns

theorem strip_spec {P : ℕ → Prop} (inv : Inv P) (xs : List ℕ) :
    (holds P xs ↔ holds P (strip xs)) ∧
    (strip xs).length ≤ xs.length ∧
    ∀ k ∈ strip xs, k ∈ xs ∧ ¬Quick k := by
  induction xs with
  | nil => simp [strip]
  | cons n ns ih =>
    obtain ⟨e,l,u⟩ := ih
    rw [strip]
    split
    · rename_i h
      have cost : Test P n := equal inv ⟨24,24,h⟩
      refine ⟨by simp [holds,cost,e],by simp;omega,?_⟩
      intro k m
      exact ⟨List.mem_cons_of_mem _ (u _ m).1,(u _ m).2⟩
    · rename_i miss
      refine ⟨by simp [holds,e],by simpa,?_⟩
      intro k m
      rcases List.mem_cons.mp m with rfl|inr
      · exact ⟨List.mem_cons_self,miss⟩
      · exact ⟨List.mem_cons_of_mem _ (u _ inr).1,(u _ inr).2⟩

def finish (n : ℕ) : List ℕ :=
  if 2^68 ∣ X n+1 then
    let t := locate base68 n
    [first68.atN t,mid68.atN t,last68.atN t]
  else [n]

theorem finish_spec {P : ℕ → Prop} (inv : Inv P) {n : ℕ} (h : ¬ Covered n) :
    (Test P n ↔ holds P (finish n)) ∧ (finish n).length ≤ 3 ∧
    ∀ k ∈ finish n, Outside68 k ∧ ¬Covered k ∧ k ≤ A n := by
  rw [finish]
  split
  · rename_i late
    obtain ⟨t,rfl⟩ := (hard68 n).mp late
    have loc : locate base68 (base68.atN t) = t := by
      unfold locate F.atN
      rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide +kernel : 0<base68.s)]
    rw [loc]
    obtain ⟨o,p,q⟩ := escape68 t
    obtain ⟨a,b,c⟩ := clear t
    refine ⟨by simp [holds, signed68 inv t],by simp,?_⟩
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl
    · exact ⟨o,a,by simp only [A,base68,first68,F.atN]; omega⟩
    · exact ⟨p,b,by simp only [A,base68,mid68,F.atN]; omega⟩
    · exact ⟨q,c,by simp only [A,base68,last68,F.atN]; omega⟩
  · rename_i ok
    refine ⟨by simp [holds],by simp,?_⟩
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact ⟨ok,h,by unfold A; omega⟩

def reduceWith (table : List Link) (n : ℕ) : List ℕ :=
  match seek n table with
  | none => strip (finish n)
  | some k => if k < n then reduceWith table k else []
termination_by n

abbrev reduce := reduceWith book

theorem reduction {P : ℕ → Prop} (inv : Inv P) (n : ℕ) :
    (Test P n ↔ holds P (reduce n)) ∧ (reduce n).length ≤ 3 ∧
    ∀ k ∈ reduce n, Required k ∧ k ≤ 86526+3359232*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold reduce
    rw [reduceWith]
    split
    · rename_i no
      obtain ⟨e,l,f⟩ := finish_spec inv (seek_none no)
      obtain ⟨g,m,s⟩ := strip_spec inv (finish n)
      refine ⟨e.trans g,m.trans l,?_⟩
      intro k h
      obtain ⟨mem,slow⟩ := s k h
      obtain ⟨o,off,bound⟩ := f k mem
      exact ⟨⟨o,off,slow⟩,bound⟩
    · rename_i k hit
      obtain ⟨lt,e⟩ := seek_some inv book_ok hit
      rw [if_pos lt]
      obtain ⟨g,l,s⟩ := ih _ lt
      refine ⟨e.trans g,l,?_⟩
      intro j mem
      obtain ⟨ok,bound⟩ := s _ mem
      exact ⟨ok,by omega⟩

#print axioms reduction
end Row314
