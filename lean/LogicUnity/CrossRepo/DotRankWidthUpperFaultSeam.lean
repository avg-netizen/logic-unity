import LogicUnity.CrossRepo.RawAffineProjection
import LogicUnity.CrossRepo.RawPointerWords

namespace LogicUnity.CrossRepo.DotRankWidthUpperFaultSeam

open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawAffineProjection
open RawPointerWords RawNodeProjection RawCallOrder
open LogicUnity.Lanes.AstraA2

private theorem block_low {a : ℕ} {B : Word} {p : ℕ} (H : p<a) :
    ∀ k, p∈blocks a B k → p∈B := by
  intro k
  induction k with
  | zero => simp [blocks]
  | succ k IH =>
    intro P
    rcases List.mem_append.mp P with P|P
    · exact IH P
    · obtain ⟨q,Q,E⟩ := List.mem_map.mp P
      have F : q<a := by
        unfold sh at E
        split at E <;> omega
      have G : q=p := by
        simpa [sh,F] using E
      exact G ▸ Q

/-- A pure pointer call cannot introduce a new address below the pointer
which governs its replication. Prefix selection preserves this property. -/
theorem step_low {w z : Word} {a p m : ℕ}
    (E : w.getLast?=some a) (L : p<a) (S : step w m=some z) :
    p∈z → p∈w := by
  cases a with
  | zero => omega
  | succ a =>
    simp only [step,E,Option.some.injEq] at S
    rw [←S]
    intro M
    rcases List.mem_append.mp M with M|M
    · exact (List.dropLast_sublist _).subset ((List.take_sublist ..).subset M)
    · exact (List.dropLast_sublist _).subset ((List.drop_sublist ..).subset (block_low L _ M))

theorem decode_prefix {P Q : Pat} (K : P<+:Q) : decode P<+:decode Q := by
  obtain ⟨D,E⟩ := K
  by_cases L : 2≤P.length
  · rw [←E,decode,decode,List.drop_append_of_le_length L,List.map_append]
    exact List.prefix_append ..
  · have Z : P.drop 2=[] := List.drop_eq_nil_of_le (by omega)
    simp [decode,Z]

theorem shadow_low_preserved {P Q : Pat} (V : Valid P) (W : Valid Q)
    {a p : ℕ} (E : (decode (shadow P)).getLast?=some a) (L : p<a)
    (H : shadowFits P Q=true) : p∈decode (shadow Q) → p∈decode (shadow P) := by
  obtain ⟨R,⟨m,M⟩,K,_⟩ := (shadowFits_iff V W.base_len).mp H
  let w := decode (shadow P)
  have A : encode w=shadow P := encode_decode (shadow_valid V) (shadow_pure V)
  have OK : Allowed w := encode_valid_iff.mp (A.symm ▸ shadow_valid V)
  rw [←A,word_move OK] at M
  obtain ⟨z,Z,J⟩ := Option.map_eq_some_iff.mp M
  have AZ := word_move_valid OK Z
  have D : decode R=z := by rw [←J,decode_encode AZ]
  intro U
  have T := (decode_prefix K).subset U
  rw [D] at T
  exact step_low E L Z T

/-- For an actual moving call, a new low pointer in the shadow is a
certified failed shadow test. This charges a relocation below the cut,
not the number of extra columns. -/
theorem new_low_fault {P Q : Pat} (V : Valid P)
    (C : case P=.M) (M : LogicUnity.TrackA.Raw.M P=some Q)
    {a p : ℕ} (E : (decode (shadow P)).getLast?=some a) (L : p<a)
    (NEW : p∈decode (shadow Q)) (OLD : p∉decode (shadow P)) : case P=.M ∧ ∃ Q, LogicUnity.TrackA.Raw.M P=some Q ∧ shadowFits P Q=false := by
  refine ⟨C,Q,M,?_⟩
  cases H : shadowFits P Q
  · rfl
  · exact (OLD (shadow_low_preserved V (M_valid V M) E L H NEW)).elim

private theorem wide_shadow {r : Row×ℕ} (W : 6<r.1.length) (H : 3≤cutLo r) :
    shadowAddress r=cutLo r := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd r.1 3 ∧ r=nodeRow (fromEnd r.1 3) (fromEnd r.1 2) at T
    have E : (nodeRow (fromEnd r.1 3) (fromEnd r.1 2)).1.length ≤ 6 := by
      unfold nodeRow
      split <;> simp
    exact False.elim ((not_le_of_gt W) (T.2.symm ▸ E))
  · rfl

private theorem core_width {r : Row×ℕ} (L : r.1.length=2*r.2+1) (T : Row) :
    (completedCore r T).length=2*r.2+T.length := by
  simp [completedCore,L,Nat.min_eq_left (by omega : r.2≤2*r.2+1)]
  omega

private theorem core_entry {r : Row×ℕ} (L : r.1.length=2*r.2+1) {T : Row}
    {j : ℕ} (J : j<T.length) (Z : Row) :
    (completedCore r T++Z).getD (r.2+j) 0=T[j] := by
  have B : r.2+j<(completedCore r T).length := by rw [core_width L];omega
  rw [List.getD_append _ _ _ _ B]
  unfold completedCore
  rw [List.append_assoc]
  have K : (r.1.take r.2).length=r.2 := List.length_take_of_le (by omega)
  rw [List.getD_append_right _ _ _ _ (by rw [K];omega),K,Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ J,List.getD_eq_getElem _ _ J]

/-- Every request of size at least three is exposed as a shadow pointer
in its completed row family; the face used is wide enough that no special
forest-node case can hide that pointer. -/
theorem request_shadow {r : Row×ℕ} {i : ℕ} (U : RowAt i r) (S : suitable r.1=true)
    {T : Row} {j : ℕ} (J : j<T.length) (A : 3≤T[j]) :
    ∃ t∈compBlock r i T, 6<t.1.length ∧ shadowAddress t=T[j] := by
  obtain ⟨L,B⟩ := suitable_size U S
  by_cases N : j+1<T.length
  · let k := j+1
    let D := T.take (k+1)
    let R : Row×ℕ := (completedCore r D++List.range' (i+1) (k+1),r.2+k+1)
    have DL : D.length=k+1 := List.length_take_of_le (by omega)
    have DJ : j<D.length := by omega
    have RL : R.1.length=2*r.2+2*(k+1) := by
      dsimp [R]
      rw [List.length_append,core_width L,DL,List.length_range']
      omega
    have W : 6<R.1.length := by dsimp [k] at RL;omega
    have C : cutLo R=T[j] := by
      unfold cutLo fromEnd
      change R.1.getD (R.1.length-(R.2+2)) 0=_
      rw [RL,show R.2=r.2+k+1 by rfl,
        show 2*r.2+2*(k+1)-(r.2+k+1+2)=r.2+j by dsimp [k];omega]
      exact (core_entry L DJ _).trans (List.getElem_take (h:=DJ))
    have M : R∈compBlock r i T := by
      unfold compBlock
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨k,List.mem_range.mpr N,rfl⟩
    exact ⟨R,M,W,(wide_shadow W (C.symm ▸ A)).trans C⟩
  · let R : Row×ℕ := (completedCore r T++List.range' (i+1) (T.length+1),r.2+T.length)
    have RL : R.1.length=2*r.2+2*T.length+1 := by
      dsimp [R]
      rw [List.length_append,core_width L,List.length_range']
      omega
    have W : 6<R.1.length := by omega
    have C : cutLo R=T[j] := by
      unfold cutLo fromEnd
      change R.1.getD (R.1.length-(R.2+2)) 0=_
      rw [RL,show R.2=r.2+T.length by rfl,
        show 2*r.2+2*T.length+1-(r.2+T.length+2)=r.2+j by omega]
      exact core_entry L J _
    have M : R∈compBlock r i T :=
      List.mem_append_right _ (List.mem_singleton_self _)
    exact ⟨R,M,W,(wide_shadow W (C.symm ▸ A)).trans C⟩

theorem shadow_word_mem {Q : Pat} (V : Valid Q) {t : Row×ℕ}
    (T : t∈Q) (H : 3≤shadowAddress t) :
    shadowAddress t∈decode (shadow Q) := by
  obtain ⟨i,I,rfl⟩ := List.mem_iff_getElem.mp T
  have A : 2 ≤ i := by
    by_contra! J
    have K : i<base.length := by simpa [base] using J
    have E := V.starts.getElem K
    have H1 : 3≤shadowAddress base[i] := E.symm ▸ H
    have F : i=0 ∨ i=1 := by omega
    rcases F with rfl|rfl
    · exact (by decide : ¬ 3≤shadowAddress ([0,1,2],1)) H1
    · exact (by decide : ¬ 3≤shadowAddress ([0,1,2,3],1)) H1
  have O := (V.rows i I).own
  have R : shadowRow Q[i]=nodeRow (shadowAddress Q[i]) (i+1) := by
    unfold shadowRow
    rw [O,if_neg (by omega)]
  have W : (shadow Q)[i]'(by simpa [shadow] using I)=shadowRow Q[i] := List.getElem_map ..
  have D : i-2+2=i := by omega
  unfold decode
  apply List.mem_map.mpr
  refine ⟨shadowRow Q[i],?_,?_⟩
  · have K : i-2<((shadow Q).drop 2).length := by simp [shadow];omega
    have E : ((shadow Q).drop 2)[i-2]=shadowRow Q[i] := by
      rw [List.getElem_drop]
      simpa only [Nat.add_comm 2 (i-2),D] using W
    exact E ▸ List.getElem_mem K
  · rw [R,pointer_node (.inr H)]

/-- A completion that has recorded a new old-address request beneath
the governing pointer forces a genuinely failed shadow test. It is
enough that the face survives in the actual child; no claim about a
discarded intermediate splice is made. -/
theorem request_forces_fault {P Q : Pat} (V : Valid P)
    (C : case P=.M) (M : LogicUnity.TrackA.Raw.M P=some Q)
    {a : ℕ} (E : (decode (shadow P)).getLast?=some a)
    {r : Row×ℕ} {i : ℕ} (U : RowAt i r) (S : suitable r.1=true)
    {T : Row} (K : compBlock r i T ⊆ Q)
    {j : ℕ} (J : j<T.length) (H : 3≤T[j]) (L : T[j]<a)
    (OLD : T[j]∉decode (shadow P)) : case P=.M ∧ ∃ Q, LogicUnity.TrackA.Raw.M P=some Q ∧ shadowFits P Q=false := by
  obtain ⟨t,T0,_,F⟩ := request_shadow U S J H
  have P0 := shadow_word_mem (M_valid V M) (K T0) (F.symm ▸ H)
  exact new_low_fault V C M E L (F ▸ P0) OLD

def low (a : ℕ) (w : Word) : Word := w.filter (·<a)

private theorem low_shift (a d : ℕ) (B : Word) :
    low a (B.map (sh a d))=low a B := by
  induction B with
  | nil => rfl
  | cons x B IH =>
    unfold low at IH ⊢
    by_cases H : x<a
    · simp [sh,H,IH]
    · have H' : ¬x+d<a := by omega
      simp [sh,H,H',IH]

private theorem low_append (a : ℕ) (A B : Word) : low a (A++B)=low a A++low a B := by
  simp [low,List.filter_append]

def repeatWord (B : Word) : ℕ → Word
  | 0 => []
  | n+1 => repeatWord B n++B

theorem low_blocks (a : ℕ) (B : Word) (k : ℕ) :
    low a (blocks a B k)=repeatWord (low a B) k := by
  induction k with
  | zero => rfl
  | succ k IH => rw [blocks,repeatWord,low_append,low_shift,IH]

theorem low_prefix {a : ℕ} {P Q : Word} (H : P<+:Q) : low a P<+:low a Q := by
  obtain ⟨D,E⟩ := H
  rw [←E,low_append]
  exact List.prefix_append ..

/-- The full ordered low-pointer word survives a successful shadow test
as a prefix of the old initial part followed by repetitions of the
old low-pointer suffix. A set of low names loses genuine information. -/
theorem shadow_low_periodic {P Q : Pat} (V : Valid P) (W : Valid Q)
    {a : ℕ} (A : 0<a) (E : (decode (shadow P)).getLast?=some a)
    (H : shadowFits P Q=true) :
    let w := (decode (shadow P)).dropLast
    ∃ m, low a (decode (shadow Q)) <+:
      low a (w.take (a-3)) ++ repeatWord (low a (w.drop (a-3))) (2^(m+1)) := by
  obtain ⟨R,⟨m,M⟩,K,_⟩ := (shadowFits_iff V W.base_len).mp H
  let w := decode (shadow P)
  have F : encode w=shadow P := encode_decode (shadow_valid V) (shadow_pure V)
  have OK : Allowed w := encode_valid_iff.mp (F.symm ▸ shadow_valid V)
  rw [←F,word_move OK] at M
  obtain ⟨z,Z,J⟩ := Option.map_eq_some_iff.mp M
  have D : decode R=z := by rw [←J,decode_encode (word_move_valid OK Z)]
  have Ew : w.getLast?=some a := E
  have Eq : z=w.dropLast.take (a-3)++blocks a (w.dropLast.drop (a-3)) (2^(m+1)) := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    simpa [step,Ew] using Z.symm
  refine ⟨m,?_⟩
  have G := low_prefix (a:=a) (decode_prefix K)
  rw [D,Eq,low_append,low_blocks] at G
  exact G

#print axioms shadow_low_periodic
#print axioms request_forces_fault
#print axioms request_shadow
#print axioms shadow_low_preserved
#print axioms new_low_fault

end LogicUnity.CrossRepo.DotRankWidthUpperFaultSeam
