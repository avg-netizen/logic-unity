import LogicUnity.CrossRepo.DotRankWidthUpperMetaLimit

namespace LogicUnity.CrossRepo.DotRankWidthUpperMetaAlgebra

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.Lanes.AstraA2
open RankLinked RoadRankA Order
open OpusRankWidthMove (WideOp)
open DotRankWidthUpperSelfIndex
noncomputable section

/-- A higher-order change of tail transformation has one uniform
new block, with the original two anchors j,q and current length l.
Its ordinal action can depend on the whole preceding transformation. -/
structure Meta where
  len : ℕ
  rows : ℕ→ℕ→ℕ→Pat
  on : TailOp→(O→O)→O→O

def Meta.apply (M : Meta) (Φ : TailOp) : TailOp :=
  ⟨fun j q=>Φ.rows j q++M.rows j q Φ.len,Φ.len+M.len,M.on Φ⟩

def Thin (n : ℕ) (M : Meta) := ∀ j q l r, r∈M.rows j q l → r.1.length≤n

structure Sound (M : Meta) : Prop where
  pos : 0<M.len
  size : ∀ j q l,(M.rows j q l).length=M.len
  baseShift : ∀ j q l d, 4<j → j<q →
    liftAt q d (M.rows j q l)=M.rows j (q+d) l
  /-- Stronger repeat law: the cut can be anywhere between the
  preserved old anchor and the starting slot of the new block. -/
  repeatShift : ∀ j q l c d, 4<j → j<q → q<c → c≤q+l →
    liftAt c d (M.rows j q l)=M.rows j q (l+d)
  works : ∀ {Φ}, Works Φ → Works (M.apply Φ)
  fixes : ∀ {Φ T G}, Works Φ → Kernel T G → ∀ x, Φ.on G (M.on Φ G x)=M.on Φ G x

theorem apply_thin {M : Meta} {Φ : TailOp} {n : ℕ}
    (A : Thin n M) (B : WideOp n Φ) : WideOp n (M.apply Φ) := by
  intro j q r X
  rcases List.mem_append.mp X with X|X
  · exact B _ _ _ X
  · exact A _ _ _ _ X

def feedback : Meta :=
  ⟨2,DotRankWidthUpperMetaLimit.wrappers,selfEnum⟩

theorem feedback_apply (Φ : TailOp) : feedback.apply Φ=selfOp Φ := rfl

theorem feedback_sound : Sound feedback where
  pos := by decide
  size := by intros; rfl
  baseShift := by
    intro j q l d J Q
    simp [feedback,DotRankWidthUpperMetaLimit.wrappers,liftAt,mapRow,readAt,nodeRow,sh,
      show 3<q by omega,show 0<q by omega,show 1<q by omega,show 2<q by omega,
      Q,show j≠0 by omega,show ¬q+l<q by omega,
      show ¬q+l+1<q by omega,show ¬q+l+1+1<q by omega]
    omega
  repeatShift := by
    intro j q l c d J Q C L
    simp [feedback,DotRankWidthUpperMetaLimit.wrappers,liftAt,mapRow,readAt,nodeRow,sh,
      show 3<c by omega,show 4<c by omega,show j<c by omega,C,
      show 0<c by omega,show 1<c by omega,show 2<c by omega,show j≠0 by omega,
      show ¬q+l<c by omega,show ¬q+l+1<c by omega,show ¬q+l+1+1<c by omega]
    omega
  works := by intro Φ S; rw [feedback_apply]; exact self_works S
  fixes := by
    intro Φ T G S K x
    change Φ.on G (selfEnum Φ G x)=selfEnum Φ G x
    have R : selfEnum Φ G x∈Set.range (selfEnum Φ G) := ⟨x,rfl⟩
    rw [self_range S K] at R
    simpa [OpusRankWidthMove.itr_zero] using (mem_itr S K R.1.ne').mp R.2 0 R.1 1

theorem feedback_thin {n : ℕ} (N : 6≤n) : Thin n feedback := by
  intro j q l r X
  simp only [feedback,DotRankWidthUpperMetaLimit.wrappers,List.mem_cons,List.not_mem_nil,or_false] at X
  rcases X with rfl|rfl
  · exact N
  · exact (RoadRankB.node_len _ _).trans N

def diagonal : Meta :=
  ⟨1,fun _ q l=>[nodeRow q (q+l)],fun Φ=>Φ.diag.on⟩

theorem diagonal_apply (Φ : TailOp) : diagonal.apply Φ=Φ.diag := by
  rfl

theorem diagonal_sound : Sound diagonal where
  pos := by decide
  size := by intros; rfl
  baseShift := by
    intro j q l d J Q
    change liftAt q d [nodeRow q (q+l)]=[nodeRow (q+d) (q+d+l)]
    rw [lift_row (by omega : 3≤q) (by omega : 3≤q) (by omega : q≤q+l),sh,if_neg (lt_irrefl q)]
    rw [show q+l+d=q+d+l by omega]
  repeatShift := by
    intro j q l c d J Q C L
    change liftAt c d [nodeRow q (q+l)]=[nodeRow q (q+(l+d))]
    rw [lift_row (by omega : 3≤c) (by omega : 3≤q) L,sh,if_pos C]
    rw [Nat.add_assoc]
  works := by intro Φ S; rw [diagonal_apply]; exact S.diag
  fixes := by
    intro Φ T G S K x
    change Φ.on G ((derivFamily fun n : ℕ=>Φ.on^[n] G) x)=
      (derivFamily fun n : ℕ=>Φ.on^[n] G) x
    exact (mem_range_derivFamily (fun n => (S.support K n).normal)).mp ⟨x,rfl⟩ 1

theorem diagonal_thin {n : ℕ} (N : 6≤n) : Thin n diagonal := by
  intro j q l r X
  obtain rfl := List.mem_singleton.mp X
  exact (RoadRankB.node_len _ _).trans N

/-- Compose arbitrary higher transforms, not just their output
kernels. Both old anchors are shared by the two appended blocks. -/
def compose (M N : Meta) : Meta :=
  ⟨M.len+N.len,fun j q l=>M.rows j q l++N.rows j q (l+M.len),
    fun Φ=>N.on (M.apply Φ)⟩

theorem compose_apply (M N : Meta) (Φ : TailOp) :
    (compose M N).apply Φ=N.apply (M.apply Φ) := by
  simp [compose,Meta.apply,List.append_assoc,Nat.add_assoc]

theorem compose_sound {M N : Meta} (A : Sound M) (B : Sound N) : Sound (compose M N) where
  pos := by simp [compose]; have := A.pos;omega
  size := by intros; simp [compose,A.size,B.size]
  baseShift := by
    intro j q l d J Q
    simp only [compose,lift_append,A.baseShift j q l d J Q,
      B.baseShift j q (l+M.len) d J Q]
  repeatShift := by
    intro j q l c d J Q C L
    simp only [compose,lift_append,A.repeatShift j q l c d J Q C L,
      B.repeatShift j q (l+M.len) c d J Q C (by omega)]
    rw [show l+M.len+d=l+d+M.len by omega]
  works := by intro Φ S; rw [compose_apply]; exact B.works (A.works S)
  fixes := by
    intro Φ T G S K x
    have E := B.fixes (A.works S) K x
    change M.on Φ G (N.on (M.apply Φ) G x)=N.on (M.apply Φ) G x at E
    change Φ.on G (N.on (M.apply Φ) G x)=N.on (M.apply Φ) G x
    calc
      _ = Φ.on G (M.on Φ G (N.on (M.apply Φ) G x)) := congrArg _ E.symm
      _ = M.on Φ G (N.on (M.apply Φ) G x) := A.fixes S K _
      _ = _ := E

theorem compose_thin {M N : Meta} {n : ℕ} (A : Thin n M) (B : Thin n N) :
    Thin n (compose M N) := by
  intro j q l r R
  rcases List.mem_append.mp R with R|R
  · exact A _ _ _ _ R
  · exact B _ _ _ _ R

def series (M : Meta) (Φ : TailOp) (G : O→O) (n : ℕ) : O→O := ((M.apply^[n]) Φ).on G

theorem series_works {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ) (n : ℕ) :
    Works ((M.apply^[n]) Φ) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [Function.iterate_succ_apply']; exact A.works IH

theorem series_len (M : Meta) (Φ : TailOp) (n : ℕ) :
    ((M.apply^[n]) Φ).len=Φ.len+M.len*n := by
  induction n with
  | zero => simp
  | succ n IH => rw [Function.iterate_succ_apply']; simp [Meta.apply,IH,Nat.mul_succ,Nat.add_assoc]

theorem series_rows (M : Meta) (Φ : TailOp) (n j q : ℕ) :
    ((M.apply^[n+1]) Φ).rows j q=
      ((M.apply^[n]) Φ).rows j q++M.rows j q (Φ.len+M.len*n) := by
  rw [Function.iterate_succ_apply']
  simp only [Meta.apply,series_len]

theorem series_sequence {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {U : Pat} (P : 0<U.length) (n : ℕ) :
    sequence (U++Φ.op T (slot U)) (M.rows (slot U) (slot U+(T (slot U)).length) Φ.len) n =
      U++((M.apply^[n]) Φ).op T (slot U) := by
  induction n with
  | zero => simp [sequence_zero]
  | succ n IH =>
    have J := slot_gt P
    have Q : slot U<slot U+(T (slot U)).length := Nat.lt_add_of_pos_right (K.toSegment.pos J)
    have L := S.pos
    rw [sequence_step,IH]
    have V : slot (U++Φ.op T (slot U))=slot U+(T (slot U)).length+Φ.len := by
      simp only [slot_add,TailOp.op,List.length_append,S.size];omega
    rw [V,A.size,A.repeatShift _ _ _ _ _ J Q (by omega) le_rfl]
    simp only [TailOp.op,series_rows,List.append_assoc]

theorem series_normal {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) : IsNormal (series M Φ G n) :=
  ((series_works A S n).jumps K).normal

theorem series_fix_step {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) {x : O}
    (X : x∈Set.range (series M Φ G (n+1))) : series M Φ G n x=x := by
  obtain ⟨y,rfl⟩ := X
  change ((M.apply^[n]) Φ).on G (((M.apply^[n+1]) Φ).on G y)=_
  rw [Function.iterate_succ_apply']
  simpa only [series,Function.iterate_succ_apply',Meta.apply] using A.fixes (series_works A S n) K y

theorem series_range_anti {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {i j : ℕ} (L : i≤j) {x : O}
    (X : x∈Set.range (series M Φ G j)) : x∈Set.range (series M Φ G i) := by
  induction j,L using Nat.le_induction with
  | base => exact X
  | succ j _ IH => exact IH ⟨x,series_fix_step A S K j X⟩

theorem series_fixed {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {i j : ℕ} (L : i<j) {x : O}
    (X : x∈Set.range (series M Φ G j)) : series M Φ G i x=x :=
  series_fix_step A S K i (series_range_anti A S K (Nat.succ_le_of_lt L) X)

theorem series_next_mono {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    Monotone fun n=>nextOf (series M Φ G n) z := by
  intro i j L
  have X := (next_spec (series_normal A S K j) z).1
  exact (next_spec (series_normal A S K i) z).2 ⟨X.1,series_range_anti A S K L X.2⟩

def limit (M : Meta) : Meta :=
  ⟨M.len+1,fun j q l=>M.rows j q l++[nodeRow (q+l) (q+l+M.len)],
    fun Φ G=>derivFamily (series M Φ G)⟩

theorem limit_next {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    nextOf ((limit M).on Φ G) z=⨆ n,nextOf (series M Φ G n) z := by
  have N (n : ℕ) := series_normal A S K n
  have X := next_spec (isNormal_derivFamily (series M Φ G)) z
  refine le_antisymm ?_ ?_
  · apply X.2
    refine ⟨(next_spec (N 0) z).1.1.trans_le (Ordinal.le_iSup _ 0),?_⟩
    apply (mem_range_derivFamily N).mpr
    intro i
    refine le_antisymm ?_ (N i).strictMono.le_apply
    rw [(N i).map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    let j := max n (i+1)
    have Q := series_fixed A S K (show i<j by dsimp [j];omega) (next_spec (N j) z).1.2
    exact ((N i).monotone (series_next_mono A S K z (show n≤j by dsimp [j];omega))).trans
      (Q.le.trans (Ordinal.le_iSup _ j))
  · apply Ordinal.iSup_le
    intro n
    exact (next_spec (N n) z).2 ⟨X.1.1,_,(mem_range_derivFamily N).mp X.1.2 n⟩

theorem limit_eq {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ) (T : ℕ→Pat) (U : Pat) :
    U++((limit M).apply Φ).op T (slot U)=
      closeAt (U++Φ.op T (slot U)) (M.rows (slot U) (slot U+(T (slot U)).length) Φ.len) := by
  simp only [limit,Meta.apply,TailOp.op,closeAt,slot_add,List.length_append,
    S.size,A.size,List.append_assoc]
  simp only [Nat.add_assoc]

theorem limit_tape {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {U : Pat} {z : O}
    (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (U++((limit M).apply Φ).op T (slot U)) (nextOf ((limit M).on Φ G) z) := by
  have R (n : ℕ) :
      Tape (sequence (U++Φ.op T (slot U))
        (M.rows (slot U) (slot U+(T (slot U)).length) Φ.len) n)
        (nextOf (series M Φ G n) z) := by
    rw [series_sequence A S K P]
    exact ((series_works A S n).jumps K).step B E P
  rw [limit_eq A S,limit_next A S K,←dyadic_subseq (series_next_mono A S K z)]
  exact Tape.close (by simpa only [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] using R 1)
    (by rw [A.size]; exact A.pos) (fun m=>R (2^(m+1)))

theorem limit_segment {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) :
    Segment (((limit M).apply Φ).op T) := by
  constructor
  · intro j J
    obtain ⟨R,R0⟩ := ((A.works S).jumps K).toSegment.head j J
    have E : ((limit M).apply Φ).op T j =
      (M.apply Φ).op T j++[nodeRow (j+(T j).length+Φ.len) (j+(T j).length+Φ.len+M.len)] := by
      simp [limit,Meta.apply,TailOp.op,List.append_assoc]
    rw [E,R0]
    exact ⟨_,rfl⟩
  · intro j J c C CJ d
    have E (j : ℕ) : ((limit M).apply Φ).op T j =
        (M.apply Φ).op T j++[nodeRow (j+(T j).length+Φ.len) (j+(T j).length+Φ.len+M.len)] := by
      simp [limit,Meta.apply,TailOp.op,List.append_assoc]
    have V := ((A.works S).jumps K).toSegment.shift j J c C CJ d
    have L : (T (j+d)).length=(T j).length := by rw [←K.toSegment.shift j J c C CJ d,lift_len]
    rw [E,E,lift_append,V,L,lift_row (by omega : 3≤c)
      (by omega : 3≤j+(T j).length+Φ.len) (by omega : c≤j+(T j).length+Φ.len+M.len)]
    simp only [sh,if_neg (show ¬j+(T j).length+Φ.len<c by omega)]
    rw [show j+(T j).length+Φ.len+d=j+d+(T j).length+Φ.len by omega,
        show j+(T j).length+Φ.len+M.len+d=j+d+(T j).length+Φ.len+M.len by omega]

/-- Genuine closure of the higher-order programming language under
literal countable iteration of ANY sound repeatable meta-program. -/
theorem limit_sound {M : Meta} (A : Sound M) : Sound (limit M) where
  pos := by simp [limit]
  size := by intro j q l; simp [limit,A.size]
  baseShift := by
    intro j q l d J Q
    simp only [limit,lift_append,A.baseShift j q l d J Q]
    rw [lift_row (by omega : 3≤q) (by omega : 3≤q+l) (by omega : q≤q+l+M.len),
      sh,if_neg (by omega : ¬q+l<q)]
    rw [show q+l+d=q+d+l by omega,show q+l+M.len+d=q+d+l+M.len by omega]
  repeatShift := by
    intro j q l c d J Q C L
    simp only [limit,lift_append,A.repeatShift j q l c d J Q C L]
    rw [lift_row (by omega : 3≤c) (by omega : 3≤q+l)
      (by omega : c≤q+l+M.len),sh,if_neg (by omega : ¬q+l<c)]
    rw [show q+l+d=q+(l+d) by omega,show q+l+M.len+d=q+(l+d)+M.len by omega]
  works := by
    intro Φ S
    refine ⟨by simp [Meta.apply,limit],?_,?_,?_,?_⟩
    · intro j q
      simp [Meta.apply,limit,S.size,A.size,Nat.add_assoc]
    · intro j q d J Q
      simp only [Meta.apply,limit,lift_append,S.again j q d J Q,A.baseShift j q Φ.len d J Q]
      rw [lift_row (by omega : 3≤q) (by omega : 3≤q+Φ.len)
        (by omega : q≤q+Φ.len+M.len),sh,if_neg (by omega : ¬q+Φ.len<q)]
      rw [show q+Φ.len+d=q+d+Φ.len by omega,show q+Φ.len+M.len+d=q+d+Φ.len+M.len by omega]
    · intro T G K
      refine ⟨limit_segment A S K,isNormal_derivFamily (series M Φ G),?_,?_⟩
      · intro x
        let h := derivFamily (series M Φ G) x
        have R : h∈Set.range (derivFamily (series M Φ G)) := ⟨x,rfl⟩
        have C := (mem_range_derivFamily (series_normal A S K)).mp R 0
        have E := (S.jumps K).eps h
        change Φ.on G h=h at C
        change ω^h=h
        exact C ▸ E
      · intro U z B E P
        exact limit_tape A S K B E P
    · intro T G K x
      let h := derivFamily (series M Φ G) x
      have R : h∈Set.range (derivFamily (series M Φ G)) := ⟨x,rfl⟩
      have C := (mem_range_derivFamily (series_normal A S K)).mp R 0
      change Φ.on G h=h at C
      change G h=h
      calc
        _ = G (Φ.on G h) := congrArg G C.symm
        _ = Φ.on G h := S.fixes K h
        _ = _ := C
  fixes := by
    intro Φ T G S K x
    let h := derivFamily (series M Φ G) x
    have R : h∈Set.range (derivFamily (series M Φ G)) := ⟨x,rfl⟩
    exact (mem_range_derivFamily (series_normal A S K)).mp R 0

theorem limit_thin {M : Meta} {n : ℕ} (N : 6≤n) (A : Thin n M) :
    Thin n (limit M) := by
  intro j q l r R
  rcases List.mem_append.mp R with R|R
  · exact A _ _ _ _ R
  · obtain rfl := List.mem_singleton.mp R
    exact (RoadRankB.node_len _ _).trans N

/-- A finite higher-order program has both composition and an omega
iteration constructor at ANY syntactic nesting depth. -/
inductive Program where
  | feedback
  | diagonal
  | seq : Program→Program→Program
  | omega : Program→Program

def Program.compile : Program→Meta
  | .feedback => DotRankWidthUpperMetaAlgebra.feedback
  | .diagonal => DotRankWidthUpperMetaAlgebra.diagonal
  | .seq p q => compose p.compile q.compile
  | .omega p => limit p.compile

theorem Program.sound (p : Program) : Sound p.compile := by
  induction p with
  | feedback => exact feedback_sound
  | diagonal => exact diagonal_sound
  | seq p q IH JH => exact compose_sound IH JH
  | omega p IH => exact limit_sound IH

theorem Program.thin (p : Program) {n : ℕ} (N : 6≤n) : Thin n p.compile := by
  induction p with
  | feedback => exact feedback_thin N
  | diagonal => exact diagonal_thin N
  | seq p q IH JH => exact compose_thin IH JH
  | omega p IH => exact limit_thin N IH

/-- Every finite higher-order program in this entire language is
a reusable actual tail operator, at unchanged width. -/
theorem Program.literal (p : Program) {Φ : TailOp} {n : ℕ}
    (N : 6≤n) (S : Works Φ) (W : WideOp n Φ) :
    Works (p.compile.apply Φ) ∧ WideOp n (p.compile.apply Φ) :=
  ⟨p.sound.works S,apply_thin (p.thin N) W⟩

#print axioms limit_sound
#print axioms Program.literal


end
end LogicUnity.CrossRepo.DotRankWidthUpperMetaAlgebra
