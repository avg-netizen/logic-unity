import LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex

namespace LogicUnity.CrossRepo.DotRankWidthUpperMetaLimit

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.Lanes.AstraA2
open RankLinked RoadRankA Order
open OpusRankWidthMove (Wide WideOp itr)
open DotRankWidthUpperSelfIndex
open DotRankWidthUpperJointKernel (next_le)

noncomputable section

def wrappers (j q l : ℕ) : Pat :=
  [readAt j q (q+l),nodeRow j (q+l+1)]

def metaFn (Φ : TailOp) (G : O→O) (n : ℕ) : O→O :=
  ((selfOp^[n]) Φ).on G

def metaOn (Φ : TailOp) (G : O→O) : O→O :=
  derivFamily (metaFn Φ G)

theorem meta_works_fin {Φ : TailOp} (S : Works Φ) (n : ℕ) :
    Works ((selfOp^[n]) Φ) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [Function.iterate_succ_apply']; exact self_works IH

theorem meta_width_fin {Φ : TailOp} {n : ℕ} (N : 6≤n) (W : WideOp n Φ) (k : ℕ) :
    WideOp n ((selfOp^[k]) Φ) := by
  induction k with
  | zero => exact W
  | succ k IH => rw [Function.iterate_succ_apply']; exact self_op_width N IH

theorem meta_len (Φ : TailOp) (n : ℕ) :
    ((selfOp^[n]) Φ).len=Φ.len+2*n := by
  induction n with
  | zero => simp
  | succ n IH => rw [Function.iterate_succ_apply']; simp [selfOp,IH];omega

theorem meta_rows_step (Φ : TailOp) (n j q : ℕ) :
    ((selfOp^[n+1]) Φ).rows j q =
      ((selfOp^[n]) Φ).rows j q ++ wrappers j q (Φ.len+2*n) := by
  rw [Function.iterate_succ_apply']
  simp only [selfOp,wrappers,meta_len]

theorem wrappers_lift {j q l : ℕ} (J : 4<j) (Q : j<q) (L : 0<l) (d : ℕ) :
    liftAt (q+l) d (wrappers j q l) = wrappers j q (l+d) := by
  simp [wrappers,liftAt,mapRow,readAt,nodeRow,sh,show 3<q+l by omega,
    show 4<q+l by omega,show j<q+l by omega,show q<q+l by omega,
    show 0<q+l by omega,show 1<q+l by omega,show 2<q+l by omega,
    show j≠0 by omega,show ¬q+l<q+l by omega,
    show ¬q+l+1<q+l by omega,show ¬q+l+1+1<q+l by omega]
  omega

/-- The two extra feedback rows of selfOp can be literally repeated
while leaving both old anchors intact. Each repetition changes the
whole tail transformation, rather than its scalar index. -/
theorem meta_sequence {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) {U : Pat} (P : 0<U.length) (n : ℕ) :
    sequence (U++Φ.op T (slot U))
      (wrappers (slot U) (slot U+(T (slot U)).length) Φ.len) n =
      U++((selfOp^[n]) Φ).op T (slot U) := by
  induction n with
  | zero => simp [sequence_zero]
  | succ n IH =>
    have J := slot_gt P
    have Q : slot U<slot U+(T (slot U)).length := Nat.lt_add_of_pos_right (K.toSegment.pos J)
    rw [sequence_step,IH]
    have V : slot (U++Φ.op T (slot U))=slot U+(T (slot U)).length+Φ.len := by
      simp only [slot_add,TailOp.op,List.length_append,S.size];omega
    rw [V,show (wrappers (slot U) (slot U+(T (slot U)).length) Φ.len).length=2 by rfl,
      wrappers_lift J Q S.pos]
    simp only [TailOp.op,meta_rows_step,List.append_assoc]

theorem meta_normal_fin {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) (n : ℕ) : IsNormal (metaFn Φ G n) :=
  ((meta_works_fin S n).jumps K).normal

theorem meta_step_fixed {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) (n : ℕ) {x : O} (X : x∈Set.range (metaFn Φ G (n+1))) :
    metaFn Φ G n x=x := by
  change x∈Set.range (((selfOp^[n+1]) Φ).on G) at X
  rw [Function.iterate_succ_apply'] at X
  change x∈Set.range (selfEnum ((selfOp^[n]) Φ) G) at X
  rw [self_range (meta_works_fin S n) K] at X
  simpa [metaFn,OpusRankWidthMove.itr_zero] using
    (mem_itr (meta_works_fin S n) K X.1.ne').mp X.2 0 X.1 1

theorem meta_range_anti {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) {n m : ℕ} (L : n≤m) {x : O} (X : x∈Set.range (metaFn Φ G m)) :
    x∈Set.range (metaFn Φ G n) := by
  induction m,L using Nat.le_induction with
  | base => exact X
  | succ m _ IH => exact IH ⟨x,meta_step_fixed S K m X⟩

theorem meta_fixed {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) {n m : ℕ} (L : n<m) {x : O} (X : x∈Set.range (metaFn Φ G m)) :
    metaFn Φ G n x=x :=
  meta_step_fixed S K n (meta_range_anti S K (Nat.succ_le_of_lt L) X)

theorem meta_next_mono {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) (z : O) : Monotone fun n=>nextOf (metaFn Φ G n) z := by
  intro n m L
  have X := (next_spec (meta_normal_fin S K m) z).1
  exact (next_spec (meta_normal_fin S K n) z).2 ⟨X.1,meta_range_anti S K L X.2⟩

theorem meta_next {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) (z : O) :
    nextOf (metaOn Φ G) z=⨆ n,nextOf (metaFn Φ G n) z := by
  let f := fun n=>metaFn Φ G n
  have N (n : ℕ) := meta_normal_fin S K n
  have A := next_spec (isNormal_derivFamily (metaFn Φ G)) z
  refine le_antisymm ?_ ?_
  · apply A.2
    refine ⟨(next_spec (N 0) z).1.1.trans_le (Ordinal.le_iSup _ 0),?_⟩
    apply (mem_range_derivFamily N).mpr
    intro i
    refine le_antisymm ?_ (N i).strictMono.le_apply
    rw [(N i).map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    let m := max n (i+1)
    have B := (next_spec (N m) z).1.2
    have C := meta_fixed S K (show i<m by dsimp [m];omega) B
    exact ((N i).monotone (meta_next_mono S K z (show n≤m by dsimp [m];omega))).trans
      (C.le.trans (Ordinal.le_iSup _ m))
  · apply Ordinal.iSup_le
    intro n
    exact (next_spec (N n) z).2 ⟨A.1.1,_,(mem_range_derivFamily N).mp A.1.2 n⟩

/-- The whole sequence of finite feedback transformations, not just
their indices, is closed by a single actual limit row. -/
theorem meta_tape {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) {U : Pat} {z : O} (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (closeAt (U++Φ.op T (slot U))
      (wrappers (slot U) (slot U+(T (slot U)).length) Φ.len))
      (nextOf (metaOn Φ G) z) := by
  have A (n : ℕ) :
      Tape (sequence (U++Φ.op T (slot U))
        (wrappers (slot U) (slot U+(T (slot U)).length) Φ.len) n)
        (nextOf (metaFn Φ G n) z) := by
    rw [meta_sequence S K P]
    exact ((meta_works_fin S n).jumps K).step B E P
  rw [meta_next S K,←dyadic_subseq (meta_next_mono S K z)]
  exact Tape.close (by simpa only [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] using A 1)
    (by simp [wrappers]) (fun m=>A (2^(m+1)))

/-- One tail change standing for the simultaneous fixed-point
enumerator of ALL finite feedback transforms of Phi. -/
def metaOp (Φ : TailOp) : TailOp :=
  ⟨fun j q=>Φ.rows j q++wrappers j q Φ.len++[nodeRow (q+Φ.len) (q+Φ.len+2)],
    Φ.len+3,metaOn Φ⟩

theorem meta_op_eq {Φ : TailOp} (S : Works Φ) (T : ℕ→Pat) (U : Pat) :
    U++(metaOp Φ).op T (slot U)=closeAt (U++Φ.op T (slot U))
      (wrappers (slot U) (slot U+(T (slot U)).length) Φ.len) := by
  simp only [metaOp,TailOp.op,closeAt,slot_add,List.length_append,S.size,
    List.append_assoc,wrappers,List.length_cons,List.length_nil]
  simp only [Nat.add_assoc]

theorem meta_width {Φ : TailOp} {n : ℕ} (N : 6≤n) (W : WideOp n Φ) :
    WideOp n (metaOp Φ) := by
  intro j q r M
  simp only [metaOp,List.mem_append,List.mem_singleton,wrappers,List.mem_cons,List.not_mem_nil,or_false] at M
  rcases M with (M|rfl|rfl)|rfl
  · exact W _ _ _ M
  · exact N
  · exact (RoadRankB.node_len _ _).trans N
  · exact (RoadRankB.node_len _ _).trans N

theorem meta_segment {Φ : TailOp} (S : Works Φ) {T : ℕ→Pat} {G : O→O}
    (K : Kernel T G) : Segment ((metaOp Φ).op T) := by
  constructor
  · intro j J
    obtain ⟨R,R0⟩ := (S.jumps K).toSegment.head j J
    have E : (metaOp Φ).op T j = Φ.op T j ++
        wrappers j (j+(T j).length) Φ.len ++
          [nodeRow (j+(T j).length+Φ.len) (j+(T j).length+Φ.len+2)] := by
      simp [metaOp,TailOp.op,List.append_assoc]
    rw [E,R0]
    exact ⟨_,rfl⟩
  · intro j J c C CJ d
    have E (j : ℕ) : (metaOp Φ).op T j = (selfOp Φ).op T j ++
        [nodeRow (j+(T j).length+Φ.len) (j+(T j).length+Φ.len+2)] := by
      simp [metaOp,selfOp,TailOp.op,wrappers,List.append_assoc]
    have V := ((self_works S).jumps K).toSegment.shift j J c C CJ d
    have L : (T (j+d)).length=(T j).length := by rw [←K.toSegment.shift j J c C CJ d,lift_len]
    rw [E,E,lift_append,V,L,lift_row (by omega : 3≤c)
      (by omega : 3≤j+(T j).length+Φ.len) (by omega : c≤j+(T j).length+Φ.len+2)]
    simp only [sh,if_neg (show ¬j+(T j).length+Φ.len<c by omega)]
    rw [show j+(T j).length+Φ.len+d=j+d+(T j).length+Φ.len by omega,
        show j+(T j).length+Φ.len+2+d=j+d+(T j).length+Φ.len+2 by omega]

theorem meta_limit_works {Φ : TailOp} (S : Works Φ) : Works (metaOp Φ) := by
  refine ⟨by simp [metaOp],?_,?_,?_,?_⟩
  · intro j q
    simp [metaOp,wrappers,S.size]
  · intro j q d J Q
    have V := (self_works S).again j q d J Q
    change liftAt q d (Φ.rows j q++wrappers j q Φ.len)=
      Φ.rows j (q+d)++wrappers j (q+d) Φ.len at V
    simp only [metaOp,lift_append,V]
    rw [lift_row (by omega : 3≤q) (by omega : 3≤q+Φ.len)
      (by omega : q≤q+Φ.len+2),sh,if_neg (by omega : ¬q+Φ.len<q)]
    rw [show q+Φ.len+d=q+d+Φ.len by omega,show q+Φ.len+2+d=q+d+Φ.len+2 by omega]
  · intro T G K
    refine ⟨meta_segment S K,isNormal_derivFamily (metaFn Φ G),?_,?_⟩
    · intro x
      have R : metaOn Φ G x∈Set.range (metaOn Φ G) := ⟨x,rfl⟩
      have C := (mem_range_derivFamily (meta_normal_fin S K)).mp R 0
      have E := ((S.jumps K).eps (metaOn Φ G x))
      change Φ.on G (metaOn Φ G x)=metaOn Φ G x at C
      change ω^(metaOn Φ G x)=metaOn Φ G x
      exact C ▸ E
    · intro U z B E P
      rw [meta_op_eq S]
      exact meta_tape S K B E P
  · intro T G K x
    have R : metaOn Φ G x∈Set.range (metaOn Φ G) := ⟨x,rfl⟩
    have C := (mem_range_derivFamily (meta_normal_fin S K)).mp R 0
    change Φ.on G (metaOn Φ G x)=metaOn Φ G x at C
    change G (metaOn Φ G x)=metaOn Φ G x
    calc
      _ = G (Φ.on G (metaOn Φ G x)) := congrArg G C.symm
      _ = Φ.on G (metaOn Φ G x) := S.fixes K _
      _ = _ := C

#print axioms meta_tape
#print axioms meta_limit_works
#print axioms meta_width

end
end LogicUnity.CrossRepo.DotRankWidthUpperMetaLimit
