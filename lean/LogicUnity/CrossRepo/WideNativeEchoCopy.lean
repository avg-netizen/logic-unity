import LogicUnity.CrossRepo.WideNativeEchoSource

/-! The short echo reuses its completed region. Its
read is checked entry by entry against the original
source rows and the two newly promoted rows. -/
namespace LogicUnity.CrossRepo.WideNativeEchoCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransfer WideNativeTransferComplete
open LogicUnity.CrossRepo.WideNativeTransferReplay WideNativeEchoSource WideCompletionWord
open LogicUnity.CrossRepo.WideXDrain WideArchive

def echoRename (a n x : ℕ) : ℕ :=
  if x<a+1 then x else if x=a+1 then echoLo a n else echoHi a n+x-echoLo a n

theorem drop_word_bound {n : ℕ} (positive : 0<n) :
    ∀ r∈(repeatWord n).dropLast,∀ x∈r.1,x≤4+3*n := by
  intro r hr x hx
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  subst n
  rw [repeatWord_succ,List.dropLast_concat] at hr
  simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with old|rfl|rfl
  · exact (repeatWord_bound k r old x hx).trans (by omega)
  · simp [nodeRow] at hx; omega
  · simp at hx; omega

theorem map_dropLast {α β : Type} (f : α→β) (s : List α) :
    (s.map f).dropLast=s.dropLast.map f := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x _ => simp

theorem bumped_drop {u v a n : ℕ} :
    (bumped u v a n).dropLast=
      (((repeatWord n).dropLast.map (mapRow (nativeAt u v a))).map (mapRow (relocate v a n))).map
        (mapRow (bump (a+3+3*n))) := by
  simp only [bumped,rest,map_dropLast]

theorem bumped_drop_names {u v a n : ℕ} (uv : u<v) (va : v+1<a) (positive : 0<n) :
    ∀ r∈(bumped u v a n).dropLast,∀ z∈r.1,
      z≤echoHi a n ∧ (z<a+1 ∨ z=a+1 ∨ echoLo a n≤z) := by
  intro r hr z hz
  rw [bumped_drop] at hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  obtain ⟨r,original,rfl⟩ := List.mem_map.mp ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  have bd := drop_word_bound positive _ original w hw
  unfold bump relocate nativeAt echoLo echoHi
  split_ifs <;> omega

theorem echo_names {u v : ℕ} (F : XFrame u v 0) {n : ℕ} (positive : 0<n) :
    ∀ r∈echoSource F n,∀ z∈r.1,
      z≤echoHi F.owner n ∧ (z<F.owner+1 ∨ z=F.owner+1 ∨ echoLo F.owner n≤z) := by
  intro r hr z hz
  have uv := F.head_order
  have va := F.owner_lo
  simp only [echoSource,List.mem_append,List.mem_singleton] at hr
  rcases hr with (rfl|promoted)|word
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    simp [nodeRow] at hx
    unfold nativeAt echoLo echoHi
    split_ifs <;> omega
  · simp only [promotedTransfer,List.mem_cons,List.not_mem_nil,or_false] at promoted
    rcases promoted with rfl|rfl
    all_goals simp at hz; unfold echoLo echoHi; omega
  · exact bumped_drop_names uv va positive r word z hz

theorem echo_entry {a n x : ℕ} (upper : x≤echoHi a n)
    (defined : x<a+1 ∨ x=a+1 ∨ echoLo a n≤x) :
    apEntry (echoRequest a n).1 1 x=some (echoRename a n x) := by
  rcases defined with h|rfl|h
  · simp [echoRequest,echoRename,apEntry,fromEnd,not_lt.mpr upper,h]
  · simp [echoRequest,echoRename,apEntry,fromEnd,echoLo,echoHi,
      show ¬a+4+6*n<a+1 by omega,show a+1<a+2+3*n by omega]
  · have lo : ¬x<a+1 := by unfold echoLo at h; omega
    have ne : x≠a+1 := by unfold echoLo at h; omega
    simp [echoRequest,echoRename,apEntry,fromEnd,not_lt.mpr upper,lo,ne,not_lt.mpr h]

def echoImage {u v : ℕ} (F : XFrame u v 0) (n : ℕ) : Pat :=
  (echoSource F n).map (mapRow (echoRename F.owner n))

theorem echo_copied {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    copied (corrected F n)=some ((corrected F n).dropLast++echoImage F n) := by
  let U := F.older++front u v F.owner n
  have shaped := echo_shape F form positive
  have prefixLen : U.length+1=echoLo F.owner n := by
    have t := F.owner_at
    simp [U,front,repeatWord_length,echoLo]
    omega
  have low : U.length+1=fromEnd (echoRequest F.owner n).1 (1+2) := prefixLen
  have count : (echoSource F n).length=
      fromEnd (echoRequest F.owner n).1 (1+1)-fromEnd (echoRequest F.owner n).1 (1+2) :=
    echo_count F positive
  have large : U.length+(echoSource F n).length+([] : Pat).length≠1 := by
    have g := F.owner_lo
    unfold echoLo at prefixLen
    omega
  have looked : optMap (fun r : Row×ℕ=>(ap r.1 (echoRequest F.owner n).1 1).map (fun s=>(s,r.2)))
      (echoSource F n)=some (echoImage F n) := by
    apply optMap_eq_map
    intro r hr
    have opts (x : ℕ) (hx : x∈r.1) := echo_names F positive r hr x hx
    have e : ap r.1 (echoRequest F.owner n).1 1=some (r.1.map (echoRename F.owner n)) := by
      unfold ap
      rw [if_neg (by simp [echoRequest,fromEnd,echoLo])]
      exact optMap_eq_map (fun x hx=>echo_entry (opts x hx).1 (opts x hx).2)
    rw [e]
    rfl
  have h : copied (U++echoSource F n++[echoRequest F.owner n])=some (U++echoSource F n++echoImage F n) := by
    change copied (U++echoSource F n++[((echoRequest F.owner n).1,1)])=_
    simpa only [List.append_nil] using copied_block (mid:=[]) (by simp [echoRequest]) low count large looked
  rw [shaped,h,List.dropLast_concat]

end LogicUnity.CrossRepo.WideNativeEchoCopy

#print axioms LogicUnity.CrossRepo.WideNativeEchoCopy.echo_copied
