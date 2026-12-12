import LogicUnity.CrossRepo.RawValidExpansion

/-! Completion follows genuinely earlier rows on valid patterns.
The intermediate names therefore lie strictly in the intended gap;
the sort in the raw implementation cannot create duplicates. -/
namespace LogicUnity.CrossRepo.RawBLPWellFormed

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy

def predecessor (P : Pat) (x : ℕ) : ℕ :=
  fromEnd (P.getD (x-1) ([],0)).1 3

theorem predecessor_lt {P : Pat} (v : Valid P) {x : ℕ} (pos : 0<x) (bound : x≤P.length) :
    predecessor P x<x := by
  have h : x-1<P.length := by omega
  unfold predecessor
  rw [List.getD_eq_getElem _ _ h]
  have row := v.rows (x-1) h
  have size := row.nontrivial
  have earlier := fromEnd_strict row.increasing (by decide : (0:ℕ)<2) (by decide : (2:ℕ)<3) size
  rw [row.own] at earlier
  omega

theorem chain_desc {P : Pat} (v : Valid P) (lo : ℕ) :
    ∀ f x,x≤P.length→
      List.Pairwise (· > ·) (chainXs P lo f x) ∧ ∀ y∈chainXs P lo f x,y≤x
  | 0,x,_ => by simp [chainXs]
  | f+1,x,h => by
    by_cases b : lo<x
    · have less := predecessor_lt v (by omega) h
      obtain ⟨ord,bound⟩ := chain_desc v lo f (predecessor P x) (by omega)
      change List.Pairwise (· > ·) (if lo<x then x::chainXs P lo f (predecessor P x) else [x]) ∧
        ∀ y∈(if lo<x then x::chainXs P lo f (predecessor P x) else [x]),y≤x
      rw [if_pos b]
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy=>(bound y hy).trans_lt less,ord⟩,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|tail
      · exact le_rfl
      · exact (bound y tail).trans less.le
    · simp [chainXs,b]

theorem chain_no_low {P : Pat} (lo : ℕ) :
    ∀ f x,∀ y∈(chainXs P lo f x).dropLast,lo<y
  | 0,x => by simp [chainXs]
  | f+1,x => by
    by_cases b : lo<x
    · change ∀ y∈(if lo<x then x::chainXs P lo f (predecessor P x) else [x]).dropLast,lo<y
      rw [if_pos b]
      cases e : chainXs P lo f (predecessor P x) with
      | nil => simp
      | cons w W =>
        rw [show x::w::W=[x]++(w::W) from rfl,List.dropLast_append_of_ne_nil (List.cons_ne_nil w W)]
        intro y hy
        rcases List.mem_append.mp hy with first|later
        · obtain rfl := List.mem_singleton.mp first
          exact b
        · have tail := chain_no_low (P:=P) lo f (predecessor P x)
          rw [e] at tail
          exact tail y later
    · simp [chainXs,b]

theorem chain_nonempty (P : Pat) (lo f x : ℕ) : chainXs P lo f x≠[] := by
  cases f with
  | zero => simp [chainXs]
  | succ f => by_cases h : lo<x <;> simp [chainXs,h]

theorem chain_stops {P : Pat} (v : Valid P) (lo : ℕ) :
    ∀ f x,x≤P.length→x≤f→(chainXs P lo f x).getLastD 0≤lo
  | 0,x,_,len => by simp [chainXs,show x=0 by omega]
  | f+1,x,bound,len => by
    by_cases b : lo<x
    · change (if lo<x then x::chainXs P lo f (predecessor P x) else [x]).getLastD 0≤lo
      rw [if_pos b]
      have dec := predecessor_lt v (by omega) bound
      have h := chain_stops v lo f (predecessor P x) (by omega) (by omega)
      have ne := chain_nonempty P lo f (predecessor P x)
      cases e : chainXs P lo f (predecessor P x) with
      | nil => contradiction
      | cons y ys =>
        rw [e] at h
        exact h
    · rw [chainXs,if_neg b]
      exact Nat.le_of_not_gt b

def inserted (P : Pat) (low high : ℕ) : List ℕ :=
  ((chainXs P low high high).drop 1).dropLast

theorem inserted_desc {P : Pat} (v : Valid P) {lo hi : ℕ} (bound : hi≤P.length) :
    List.Pairwise (· > ·) (inserted P lo hi) ∧ ∀ x∈inserted P lo hi,lo<x ∧ x<hi := by
  have h := chain_desc v lo hi hi bound
  refine ⟨h.1.drop.sublist (List.dropLast_sublist _),?_⟩
  intro y hy
  have a : y∈(chainXs P lo hi hi).dropLast := by
    have lm : (((chainXs P lo hi hi).drop 1).dropLast).Sublist (chainXs P lo hi hi).dropLast := by
      rw [List.dropLast_drop_eq_drop_dropLast]
      exact List.drop_sublist ..
    exact lm.subset hy
  refine ⟨chain_no_low lo hi hi y a,?_⟩
  have m : y∈(chainXs P lo hi hi).drop 1 := (List.dropLast_sublist _).subset hy
  cases hi with
  | zero => simp [chainXs] at m
  | succ hi =>
    by_cases b : lo<hi+1
    · rw [chainXs,if_pos b] at m h
      exact (List.pairwise_cons.mp h.1).1 y m
    · simp [chainXs,b] at m

theorem inserted_sort {P : Pat} (v : Valid P) {lo hi : ℕ} (bound : hi≤P.length) :
    let T := (inserted P lo hi).insertionSort (·≤·)
    Increasing T ∧ ∀ x∈T,lo<x ∧ x<hi := by
  let C := inserted P lo hi
  let T := C.insertionSort (·≤·)
  have src := inserted_desc v (lo:=lo) bound
  have perm : T.Perm C := List.perm_insertionSort ..
  have weak : List.Pairwise (·≤·) T := List.pairwise_insertionSort ..
  have nd : T.Nodup := perm.nodup_iff.mpr src.1.nodup
  refine ⟨?_,fun x hx=>src.2 x (perm.mem_iff.mp hx)⟩
  change List.Pairwise (·≠·) T at nd
  apply List.pairwise_iff_getElem.mpr
  intro i j a b lt
  exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp weak _ _ a b lt)
    (List.pairwise_iff_getElem.mp nd _ _ a b lt)

end LogicUnity.CrossRepo.RawBLPWellFormed
