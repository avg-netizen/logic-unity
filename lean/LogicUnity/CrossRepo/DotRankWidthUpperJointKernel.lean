import LogicUnity.CrossRepo.RankLinkedBounds

namespace LogicUnity.CrossRepo.DotRankWidthUpperJointKernel

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product
open RankLinked Order
open OpusRankWidthMove (Wide WideOp wide_large)
open RoadRankA
open LogicUnity.Lanes.AstraA2 BOGainMultiplication

noncomputable section
abbrev O := Ordinal.{0}
abbrev Spec := (ℕ→Pat) × (O→O)

def Good (L : List Spec) := ∀ k∈L, Kernel k.1 k.2
def Fits (n : ℕ) (L : List Spec) := ∀ k∈L, Wide n k.1

def body : List Spec → ℕ → Pat
  | [], _ => []
  | k::L, j => k.1 j ++ body L (j+(k.1 j).length)

def climb : List Spec → O → O
  | [], z => z
  | k::L, z => climb L (nextOf k.2 z)

theorem next_le {F : O→O} (N : IsNormal F) : Monotone (nextOf F) := by
  intro x y H
  exact (next_spec N x).2 ⟨H.trans_lt (next_spec N y).1.1,(next_spec N y).1.2⟩

theorem climb_mono {L : List Spec} (G : Good L) : Monotone (climb L) := by
  induction L with
  | nil => exact monotone_id
  | cons k L IH =>
    have K := G k (by simp)
    exact (IH (fun t T=>G t (by simp [T]))).comp (next_le K.normal)

theorem climb_ge {L : List Spec} (G : Good L) (z : O) : z≤climb L z := by
  induction L generalizing z with
  | nil => exact le_rfl
  | cons k L IH =>
    exact ((next_spec (G k (by simp)).normal z).1.1).le.trans
      (IH (fun t T=>G t (by simp [T])) _)

theorem climb_strict {L : List Spec} (G : Good L) (H : L≠[]) (z : O) :
    z<climb L z := by
  cases L with
  | nil => contradiction
  | cons k L =>
    exact ((next_spec (G k (by simp)).normal z).1.1).trans_le
      (climb_ge (fun t T=>G t (by simp [T])) _)

theorem body_shift {L : List Spec} (G : Good L) {j c : ℕ}
    (J : 4<j) (C : 4<c) (LJ : c≤j) (d : ℕ) :
    liftAt c d (body L j)=body L (j+d) := by
  induction L generalizing j with
  | nil => rfl
  | cons k L IH =>
    have K := G k (by simp)
    have H := K.toSegment.shift j J c C LJ d
    have E : (k.1 (j+d)).length=(k.1 j).length := by
      rw [←H,lift_len]
    simp only [body,lift_append,H,E]
    rw [IH (fun t T=>G t (by simp [T])) (by omega) (by omega)]
    congr 2 <;> omega

theorem body_segment {L : List Spec} (G : Good L) (H : L≠[]) :
    Segment (body L) := by
  refine ⟨?_,fun j J c C LJ d=>body_shift G J C LJ d⟩
  intro j J
  cases L with
  | nil => contradiction
  | cons k L =>
    obtain ⟨R,E⟩ := (G k (by simp)).toSegment.head j J
    exact ⟨R++body L (j+(k.1 j).length),by simp [body,E]⟩

theorem body_width {L : List Spec} {n : ℕ} (W : Fits n L) :
    Wide n (body L) := by
  induction L with
  | nil => intro j r M; simp [body] at M
  | cons k L IH =>
    intro j r M
    rcases List.mem_append.mp M with A|B
    · exact W k (by simp) _ _ A
    · exact IH (fun t T=>W t (by simp [T])) _ _ B

theorem climb_tape {L : List Spec} (G : Good L) {U : Pat} {z : O}
    (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (U++body L (slot U)) (climb L z) ∧ ω^(climb L z)=climb L z := by
  induction L generalizing U z with
  | nil => simpa [body,climb] using And.intro B E
  | cons k L IH =>
    have K := G k (by simp)
    have R := K.step B E P
    obtain ⟨a,A⟩ := (next_spec K.normal z).1.2
    have EE : ω^(nextOf k.2 z)=nextOf k.2 z := by
      rw [←A]
      exact K.eps a
    have Q : 0<(U++k.1 (slot U)).length := by simp;omega
    simpa only [body,climb,List.append_assoc,slot_add] using
      IH (fun t T=>G t (by simp [T])) R EE Q

theorem repeat_tape {L : List Spec} (G : Good L) (H : L≠[]) {U : Pat} {z : O}
    (B : Tape U z) (E : ω^z=z) (P : 0<U.length) (n : ℕ) :
    Tape (sequence U (body L (slot U)) n) ((climb L)^[n] z) ∧
      ω^((climb L)^[n] z)=(climb L)^[n] z := by
  induction n with
  | zero => simpa [sequence_zero] using And.intro B E
  | succ n IH =>
    rw [(body_segment G H).repeat_step P,Function.iterate_succ_apply']
    exact climb_tape G IH.1 IH.2 (by simp only [Product.sequence,List.length_append];omega)

/-- Every kernel in the finite cycle contributes an actual range value
between the starting rank and the end of this cycle. -/
theorem climb_visits {L : List Spec} (G : Good L) {k : Spec} (K : k∈L)
    (z : O) : ∃ x, z<x ∧ x≤climb L z ∧ x∈Set.range k.2 := by
  induction L generalizing z with
  | nil => simp at K
  | cons t L IH =>
    have T := G t (by simp)
    have S := next_spec T.normal z
    have goodTail : Good L := fun p P=>G p (by simp [P])
    rcases List.mem_cons.mp K with eq|mem
    · subst k
      exact ⟨_,S.1.1,climb_ge goodTail _,S.1.2⟩
    · obtain ⟨x,A,B,C⟩ := IH goodTail mem (nextOf t.2 z)
      exact ⟨x,S.1.1.trans A,B,C⟩

def JointLimit (L : List Spec) (e : O) : Prop :=
  ∀ k∈L, ∀ x<e, ∃ y, x<y ∧ y<e ∧ y∈Set.range k.2

theorem sequence_inc {L : List Spec} (G : Good L) (H : L≠[]) (z : O) :
    StrictMono (fun n : ℕ => (climb L)^[n] z) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact climb_strict G H _

theorem joint_limit {L : List Spec} (G : Good L) (H : L≠[]) (z : O) :
    JointLimit L (⨆ n : ℕ,(climb L)^[n] z) := by
  let b := fun n : ℕ=>(climb L)^[n] z
  have I := sequence_inc G H z
  intro k K x X
  obtain ⟨n,N⟩ := Ordinal.lt_iSup_iff.mp X
  obtain ⟨y,A,B,C⟩ := climb_visits G K (b n)
  have D : climb L (b n)=b (n+1) := (Function.iterate_succ_apply' ..).symm
  rw [D] at B
  exact ⟨y,N.trans A,B.trans_lt ((I (Nat.lt_succ_self (n+1))).trans_le
    (Ordinal.le_iSup b (n+2))),C⟩

theorem climb_below_joint {L : List Spec} (G : Good L) {c z : O}
    (J : JointLimit L c) (Z : z<c) : climb L z<c := by
  induction L generalizing z with
  | nil => exact Z
  | cons k L IH =>
    obtain ⟨x,X,Y,R⟩ := J k (by simp) z Z
    have Q := ((next_spec (G k (by simp)).normal z).2 ⟨X,R⟩).trans_lt Y
    exact IH (fun t T=>G t (by simp [T])) (fun t T=>J t (by simp [T])) Q

theorem joint_least {L : List Spec} (G : Good L) (H : L≠[]) (z : O) :
    IsLeast {c | z<c ∧ JointLimit L c} (⨆ n : ℕ,(climb L)^[n] z) := by
  constructor
  · refine ⟨?_,joint_limit G H z⟩
    exact (climb_strict G H z).trans_le (by simpa using
      (Ordinal.le_iSup (fun n : ℕ=>(climb L)^[n] z) 1))
  · intro c J
    apply Ordinal.iSup_le
    intro n
    induction n with
    | zero => exact J.1.le
    | succ n IH =>
      have B : ∀ m : ℕ,(climb L)^[m] z<c := by
        intro m
        induction m with
        | zero => exact J.1
        | succ m I => rw [Function.iterate_succ_apply']; exact climb_below_joint G J.2 I
      exact (B (n+1)).le

/-- Actual literal closed block attains the least joint limit point
of every finite nonempty family of supported normal ranges. -/
theorem joint_tape {L : List Spec} (G : Good L) (H : L≠[]) {U : Pat} {z : O}
    (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (closeAt U (body L (slot U))) (⨆ n : ℕ,(climb L)^[n] z) := by
  have R := (climb_tape G B E P).1
  rw [←dyadic_subseq (sequence_inc G H z).monotone]
  exact Tape.close R ((body_segment G H).pos (slot_gt P))
    (fun m=>(repeat_tape G H B E P (2^(m+1))).1)

theorem joint_width {L : List Spec} {U : Pat} {n : ℕ}
    (N : 6≤n) (W : Width n U) (F : Fits n L) :
    Width n (closeAt U (body L (slot U))) := by
  intro r M
  simp only [closeAt,List.mem_append,List.mem_singleton] at M
  rcases M with (A|B)|rfl
  · exact W _ A
  · exact body_width F _ _ B
  · exact (RoadRankB.node_len _ _).trans N

def JointClub (L : List Spec) : Set O := {e | 0<e ∧ JointLimit L e}

theorem joint_unbounded {L : List Spec} (G : Good L) (H : L≠[]) :
    ¬ BddAbove (JointClub L) := by
  rintro ⟨z,Z⟩
  have A := (joint_least G H z).1
  exact A.1.not_ge (Z ⟨(zero_le : 0≤z).trans_lt A.1,A.2⟩)

theorem joint_closed {L : List Spec} {s : Set O} (S : s⊆JointClub L)
    (N : s.Nonempty) (B : BddAbove s) : sSup s∈JointClub L := by
  obtain ⟨a,A⟩ := N
  refine ⟨(S A).1.trans_le (le_csSup B A),?_⟩
  intro k K x X
  obtain ⟨b,B0,Lt⟩ := exists_lt_of_lt_csSup ⟨a,A⟩ X
  obtain ⟨y,Y1,Y2,Y3⟩ := (S B0).2 k K x Lt
  exact ⟨y,Y1,Y2.trans_le (le_csSup B B0),Y3⟩

def jointEnum (L : List Spec) : O→O := enumOrd (JointClub L)

theorem joint_normal {L : List Spec} (G : Good L) (H : L≠[]) :
    IsNormal (jointEnum L) :=
  isNormal_enumOrd (fun _ S N B=>joint_closed S N B) (joint_unbounded G H)

theorem joint_range {L : List Spec} (G : Good L) (H : L≠[]) :
    Set.range (jointEnum L)=JointClub L := range_enumOrd (joint_unbounded G H)

/-- Every nonzero simultaneous range limit is in each individual
normal range, and in particular is an epsilon ordinal. -/
theorem range_at_joint {L : List Spec} (G : Good L) {e : O}
    (P : 0<e) (J : JointLimit L e) {k : Spec} (K : k∈L) :
    e∈Set.range k.2 := by
  let s : Set O := {x | k.2 x<e}
  have N : s.Nonempty := by
    obtain ⟨y,_,Y,a,A⟩ := J k K 0 P
    exact ⟨a,by change k.2 a<e; rwa [A]⟩
  have B : BddAbove s := ⟨e,fun x X=>((G k K).normal.strictMono.le_apply.trans
    (show k.2 x<e from X).le)⟩
  have M : k.2 (sSup s)=e := by
    rw [(G k K).normal.map_sSup N B]
    apply le_antisymm
    · apply csSup_le'
      rintro _ ⟨x,X,rfl⟩
      exact (show k.2 x<e from X).le
    · by_contra! H
      obtain ⟨y,Y,Y2,a,rfl⟩ := J k K _ H
      exact Y.not_ge (le_csSup (show BddAbove (k.2 '' s) from
        ⟨e,by rintro _ ⟨x,X,rfl⟩;exact (show k.2 x<e from X).le⟩) ⟨a,Y2,rfl⟩)
  exact ⟨_,M⟩

theorem joint_eps {L : List Spec} (G : Good L) (H : L≠[]) :
    EpsilonRange (jointEnum L) := by
  intro x
  have M : jointEnum L x∈JointClub L := by
    rw [←joint_range G H]
    exact ⟨x,rfl⟩
  obtain ⟨k,K⟩ : ∃ k,k∈L := by
    cases L with
    | nil => contradiction
    | cons k L => exact ⟨k,by simp⟩
  obtain ⟨a,A⟩ := range_at_joint G M.1 M.2 K
  rw [←A]
  exact (G k K).eps a

def closedBody (L : List Spec) (j : ℕ) : Pat :=
  body L j++[nodeRow j (j+(body L j).length)]

theorem closed_segment {L : List Spec} (G : Good L) (H : L≠[]) :
    Segment (closedBody L) := by
  refine ⟨?_,?_⟩
  · intro j J
    obtain ⟨R,E⟩ := (body_segment G H).head j J
    exact ⟨R++[nodeRow j (j+(body L j).length)],by simp [closedBody,E]⟩
  · intro j J c C CJ d
    have V := body_shift G J C CJ d
    have E : (body L (j+d)).length=(body L j).length := by rw [←V,lift_len]
    simp only [closedBody,lift_append,V,E,List.map_singleton]
    rw [lift_row (by omega : 3≤c) (by omega : 3≤j) (by omega : c≤j+(body L j).length)]
    simp only [sh,if_neg (show ¬j<c by omega)]
    rw [show j+(body L j).length+d=j+d+(body L j).length by omega]

theorem closed_width {L : List Spec} {n : ℕ} (N : 6≤n) (F : Fits n L) :
    Wide n (closedBody L) := by
  intro j r M
  rcases List.mem_append.mp M with A|A
  · exact body_width F _ _ A
  · obtain rfl := List.mem_singleton.mp A
    exact (RoadRankB.node_len _ _).trans N

theorem joint_next {L : List Spec} (G : Good L) (H : L≠[]) (z : O) :
    nextOf (jointEnum L) z=⨆ n : ℕ,(climb L)^[n] z := by
  have A := next_spec (joint_normal G H) z
  have B := joint_least G H z
  rw [joint_range G H] at A
  exact le_antisymm (A.2 ⟨B.1.1,(zero_le : 0≤z).trans_lt B.1.1,B.1.2⟩)
    (B.2 ⟨A.1.1,A.1.2.2⟩)

/-- Closure of the fully linked kernel calculus under arbitrary finite
nonempty heterogeneous joint range-limit formation, preserving width. -/
theorem joint_kernel {L : List Spec} (G : Good L) (H : L≠[]) :
    Kernel (closedBody L) (jointEnum L) := by
  refine ⟨closed_segment G H,joint_normal G H,joint_eps G H,?_⟩
  intro U z B E P
  rw [joint_next G H]
  simpa only [closedBody,closeAt,slot_add,List.append_assoc] using joint_tape G H B E P

def raiseSpec (k : Spec) : Spec := (large.op k.1,large.on k.2)

theorem raised_good {L : List Spec} (G : Good L) : Good (L.map raiseSpec) := by
  intro t T
  obtain ⟨k,K,rfl⟩ := List.mem_map.mp T
  exact large_works.jumps (G k K)

theorem raised_width {L : List Spec} {n : ℕ} (N : 6≤n) (W : Fits n L) :
    Fits n (L.map raiseSpec) := by
  intro t T
  obtain ⟨k,K,rfl⟩ := List.mem_map.mp T
  intro j r M
  rcases List.mem_append.mp M with A|B
  · exact W k K _ _ A
  · exact wide_large N _ _ _ B

/-- Every finite library of width-n supported normal kernels has
cofinally many COMMON fixed points that are actual ranked linked
width-n tapes, not just abstract ordinal closure points. -/
theorem joint_fixed_cofinal {L : List Spec} {n : ℕ} (N : 6≤n)
    (G : Good L) (W : Fits n L) {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧ ∀ k∈L,k.2 e=e := by
  obtain ⟨z,M,Q,E⟩ := below_eps N U
  by_cases H : L=[]
  · exact ⟨z,M,Q,E,by simp [H]⟩
  let R := L.map raiseSpec
  have HR : R≠[] := by simpa [R] using H
  have GR := raised_good G
  obtain ⟨V,B,WV⟩ := M
  have P := B.nonempty_eps E
  let e := ⨆ i : ℕ,(climb R)^[i] z
  have A : z<e ∧ JointLimit R e := (joint_least GR HR z).1
  have J : e∈JointClub R := ⟨(zero_le : 0≤z).trans_lt A.1,A.2⟩
  have PE : ω^e=e := by
    have X : e∈Set.range (jointEnum R) := (joint_range GR HR).symm ▸ J
    obtain ⟨x,EX⟩ := X
    exact EX ▸ joint_eps GR HR x
  refine ⟨e,⟨_,joint_tape GR HR B E P,joint_width N WV (raised_width N W)⟩,
    Q.trans A.1,PE,?_⟩
  intro k K
  have KK : raiseSpec k∈R := List.mem_map_of_mem K
  obtain ⟨x,X⟩ := range_at_joint GR J.1 J.2 KK
  rw [←X]
  exact large_works.fixes (G k K) x

#print axioms joint_fixed_cofinal

#print axioms range_at_joint
#print axioms joint_kernel
#print axioms closed_width

#print axioms joint_least
#print axioms joint_tape
#print axioms joint_width

end
end LogicUnity.CrossRepo.DotRankWidthUpperJointKernel
