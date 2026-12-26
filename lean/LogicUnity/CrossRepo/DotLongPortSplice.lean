import LogicUnity.CrossRepo.DotLongPortBlockParent
import LogicUnity.CrossRepo.RawCompletionNormal

namespace LogicUnity.CrossRepo.DotLongPortExposure
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawCompletionLocality

def RightClean (P : Pat) : Prop :=
  ∀ v,0<v→v≤P.length→RightGapClean P v

theorem later_right_preimage {r : Row×ℕ} {i u x v : ℕ}
    (hx : x∈(laterRow i u r).1.dropLast)
    (hv : RightName (laterRow i u r) v) :
    ∃ a b, a∈r.1.dropLast ∧ RightName r b ∧ bump i u a=x ∧ bump i u b=v := by
  simp only [laterRow,←List.map_dropLast,List.mem_map] at hx
  simp only [RightName,laterRow,←List.map_drop,←List.map_dropLast,List.mem_map] at hv
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hv
  exact ⟨a,b,ha,hb,ea,eb⟩

theorem bump_reflect {i u a b : ℕ} (h : bump i u a < bump i u b) : a<b :=
  (bump_increasing i u).lt_iff_lt.mp h

theorem splice_old_right_clean {P : Pat} (vp : Valid P) {i : ℕ}
    (idx : i<P.length) (suit : suitable P[i].1=true) {S : Row}
    (live : S≠[]) (ord : Increasing S)
    (fits : ∀ z∈S,gapLo P[i]<z ∧ z<gapHi P[i])
    (hS : ∀ z∈S,z∈inserted P (gapLo P[i]) (gapHi P[i]))
    {v : ℕ} (pos : 0<v) (bound : v≤P.length) (clean : RightGapClean P v) :
    RightGapClean (splice P i P[i] S) (bump (i+1) S.length v) := by
  let Q := splice P i P[i] S
  let f := bump (i+1) S.length
  have pa : predecessor Q (f v)=f (predecessor P v) := by
    simpa only [Q,f,bump_eq] using
      predecessor_splice vp idx suit live ord fits v pos bound
  intro x low hi seen
  change predecessor Q (f v)<x at low
  change x<f v at hi
  rw [pa] at low
  obtain ⟨r,hr,hx,hv⟩ := seen
  change RightName r (f v) at hv
  change r∈(P.take i++compBlock P[i] (i+1) S)++(P.drop (i+1)).map (laterRow (i+1) S.length) at hr
  rcases List.mem_append.mp hr with pre|later
  · rcases List.mem_append.mp pre with old|block
    · have hvA := right_active hv
      obtain ⟨j,hj,e⟩ := List.getElem_of_mem old
      rw [List.getElem_take] at e
      have jP : j<P.length := by simp only [List.length_take] at hj; omega
      have ji : j< i := by simp only [List.length_take] at hj; omega
      rw [←e] at hvA
      have vb := row_bound (vp.rows j jP) hvA
      change f v≤j+1 at vb
      have vle : v≤ i+1 := by
        by_contra! h
        have e : f v=v+S.length := if_pos (by omega)
        omega
      have id : f v=v := if_neg (by omega)
      have ip : f (predecessor P v)=predecessor P v := if_neg (by
        have := predecessor_lt vp pos bound; omega)
      rw [id] at hv hi
      rw [ip] at low
      exact clean x low hi ⟨r,(List.take_sublist ..).subset old,hx,hv⟩
    · have hvA := right_active hv
      obtain ⟨j,hj,e⟩ := List.getElem_of_mem block
      have rb := comp_block_at (vp.rows i idx) suit ord fits j hj
      rw [e] at rb
      have vb := row_bound rb hvA
      change f v≤ i+1+j at vb
      rw [comp_block_length] at hj
      have vle : v≤ i+1 := by
        by_contra! h
        have e : f v=v+S.length := if_pos (by omega)
        omega
      have id : f v=v := if_neg (by omega)
      have ip : f (predecessor P v)=predecessor P v := if_neg (by
        have := predecessor_lt vp pos bound; omega)
      rw [id] at hv hi
      rw [ip] at low
      obtain ⟨y,xy,yv,hseen⟩ := block_right_exposure vp (vp.rows i idx)
        (List.getElem_mem idx) (by omega) suit hS block hx hv low hi vle
      exact clean y (low.trans_le xy) yv hseen
  · obtain ⟨a,ha,e⟩ := List.mem_map.mp later
    rw [←e] at hx hv
    obtain ⟨y,z,hy,hz,ey,ez⟩ := later_right_preimage hx hv
    change f z=f v at ez
    have eq : z=v := (bump_increasing (i+1) S.length).injective ez
    subst z
    change f y=x at ey
    rw [←ey] at low hi
    exact clean y (bump_reflect low) (bump_reflect hi)
      ⟨a,(List.drop_sublist ..).subset ha,hy,hz⟩

theorem splice_inserted_parent {P : Pat} {i : ℕ} (idx : i<P.length)
    (vp : Valid P) (suit : suitable P[i].1=true) {S : Row}
    {v : ℕ} (lo : i+1<v) (hi : v≤ i+1+S.length) :
    predecessor (splice P i P[i] S) v=v-1 := by
  let k := v-(i+1)
  have kb : k<S.length+1 := by dsimp [k]; omega
  have kp : 0<k := by dsimp [k]; omega
  have kv : i+k=v-1 := by dsimp [k]; omega
  unfold predecessor
  rw [←kv,get_splice_body idx _ _ kb]
  have h : k<(compBlock P[i] (i+1) S).length := by rw [comp_block_length]; exact kb
  rw [List.getD_eq_getElem _ _ h,block_parent (vp.rows i idx) suit S k h,if_neg kp.ne']
  omega

theorem rightClean_splice {P : Pat} (vp : Valid P) {i : ℕ} (idx : i<P.length)
    (suit : suitable P[i].1=true) {S : Row}
    (live : S≠[]) (ord : Increasing S)
    (fits : ∀ z∈S,gapLo P[i]<z ∧ z<gapHi P[i])
    (hS : ∀ z∈S,z∈inserted P (gapLo P[i]) (gapHi P[i]))
    (clean : RightClean P) : RightClean (splice P i P[i] S) := by
  have len : (splice P i P[i] S).length=P.length+S.length := by
    simp only [splice,List.length_append,List.length_map,List.length_take,List.length_drop,comp_block_length]
    omega
  intro v pos bound
  by_cases before : v≤ i+1
  · have id : bump (i+1) S.length v=v := if_neg (by omega)
    rw [←id]
    exact splice_old_right_clean vp idx suit live ord fits hS pos (by omega) (clean v pos (by omega))
  · by_cases inside : v≤ i+1+S.length
    · intro x low hi _
      rw [splice_inserted_parent idx vp suit (by omega) inside] at low
      omega
    · let b := v-S.length
      have bp : 0<b := by dsimp [b]; omega
      have bb : b≤P.length := by dsimp [b]; omega
      have id : bump (i+1) S.length b=v := by
        unfold bump
        rw [if_pos (by dsimp [b]; omega)]
        dsimp [b]
        omega
      rw [←id]
      exact splice_old_right_clean vp idx suit live ord fits hS bp bb (clean b bp bb)

theorem rightClean_fullcomp {P : Pat} (vp : Valid P) {i : ℕ} (idx : i<P.length)
    (suit : suitable P[i].1=true) (clean : RightClean P) :
    RightClean (fullcomp P (i+1)) := by
  let A := inserted P (gapLo P[i]) (gapHi P[i])
  let S := A.insertionSort (·≤·)
  have form : fullcomp P (i+1)=comp P (i+1) A := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem idx]
    rfl
  by_cases z : A=[]
  · rw [form,z]
    simpa [comp] using clean
  · rw [form,splice_relation i (List.getElem?_eq_getElem idx) z]
    have fit : gapHi P[i]≤P.length := (gap_bounds (vp.rows i idx) suit).2.1.le.trans (by omega)
    have facts := inserted_sort vp (lo:=gapLo P[i]) fit
    have perm : S.Perm A := List.perm_insertionSort ..
    have sn : S≠[] := by intro e; have ll := perm.length_eq; rw [e] at ll; exact z (List.length_eq_zero_iff.mp ll.symm)
    exact rightClean_splice vp idx suit sn facts.1 facts.2 (fun x hx=>perm.mem_iff.mp hx) clean

#print axioms splice_old_right_clean
#print axioms splice_inserted_parent
#print axioms rightClean_fullcomp
end LogicUnity.CrossRepo.DotLongPortExposure
