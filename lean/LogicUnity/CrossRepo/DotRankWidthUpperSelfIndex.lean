import LogicUnity.CrossRepo.DotRankWidthUpperJointKernel

namespace LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.Lanes.AstraA2
open RankLinked RoadRankA Order
open OpusRankWidthMove (Wide WideOp itr mvOp)
open DotRankWidthUpperJointKernel (next_le)
noncomputable section
abbrev O := Ordinal.{0}

def selfBody (Φ : TailOp) (T : ℕ→Pat) (j : ℕ) : Pat :=
  Φ.op T j ++ [readAt j (j+(T j).length) (j+(Φ.op T j).length)]

def selfStep (Φ : TailOp) (G : O→O) (z : O) : O :=
  nextOf (itr Φ z G) z

/-- Copy the WHOLE current linked prefix under the first row of the
new tail using a six-entry readAt. This is the dynamic index, not a
fixed copy of the original input used in every iteration. -/
theorem self_tape {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) {U : Pat} {z : O} (B : Tape U z)
    (E : ω^z=z) (P : 0<U.length) :
    Tape (U++selfBody Φ T (slot U)) (selfStep Φ G z) := by
  have J := slot_gt P
  have p : slot U < slot (U++T (slot U)) := by
    rw [slot_add]
    exact Nat.lt_add_of_pos_right (K.toSegment.pos J)
  have q : slot (U++T (slot U)) < slot (U++Φ.op T (slot U)) := by
    simp only [slot_add,TailOp.op,List.length_append,S.size]
    have := S.pos
    omega
  have a := (S.jumps K).step B E P
  have b := ((S.move_eps B E).jumps K).step B E P
  have cp := copy_readAt B.valid a.valid P p q
  have eq := op_layer (W:=U) S (itr Φ z) T U
  rw [←slot_add] at eq
  rw [←as_layer,←eq] at cp
  rw [selfBody,←List.append_assoc,←slot_add,←slot_add]
  exact transient a (readAt_upper J p q) (readAt_at J p q)
    (stable_append_unsuitable a.stable (by simp [suitable,readAt])) cp b.stable b.rank

theorem self_segment {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) : Segment (selfBody Φ T) := by
  have F := (S.jumps K).toSegment
  constructor
  · intro j J
    obtain ⟨R,E⟩ := F.head j J
    unfold selfBody
    rw [E]
    exact ⟨_,rfl⟩
  · intro j J c C CJ d
    have H := F.shift j J c C CJ d
    have A : (Φ.op T (j+d)).length=(Φ.op T j).length := by rw [←H,lift_len]
    have B : (T (j+d)).length=(T j).length := by
      rw [←K.toSegment.shift j J c C CJ d,lift_len]
    rw [selfBody,selfBody,lift_append,H,A,B]
    congr 1
    simp [liftAt,mapRow,readAt,sh,show 3<c by omega,C,show ¬j<c by omega,
      show ¬j+(T j).length<c by omega,
      show ¬j+(Φ.op T j).length<c by omega,
      show ¬j+(Φ.op T j).length+1<c by omega]
    omega

theorem self_width {Φ : TailOp} {T : ℕ→Pat} {n : ℕ}
    (N : 6≤n) (A : WideOp n Φ) (B : Wide n T) : Wide n (selfBody Φ T) := by
  intro j r M
  rcases List.mem_append.mp M with M|M
  · rcases List.mem_append.mp M with H|H
    · exact B _ _ H
    · exact A _ _ _ H
  · obtain rfl := List.mem_singleton.mp M
    exact N

theorem self_strict {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) (z : O) : z<selfStep Φ G z :=
  (next_spec (itr_normal S K z) z).1.1

theorem self_eps {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) (z : O) : ω^(selfStep Φ G z)=selfStep Φ G z := by
  obtain ⟨x,X⟩ := (next_spec (itr_normal S K z) z).1.2
  change itr Φ z G x=selfStep Φ G z at X
  exact X ▸ itr_eps S K z x

theorem self_iter_tape {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) {U : Pat} {z : O} (B : Tape U z) (E : ω^z=z)
    (P : 0<U.length) (n : ℕ) :
    Tape (sequence U (selfBody Φ T (slot U)) n) ((selfStep Φ G)^[n] z) ∧
      ω^((selfStep Φ G)^[n] z)=(selfStep Φ G)^[n] z := by
  induction n with
  | zero => simpa [sequence_zero] using And.intro B E
  | succ n IH =>
    rw [(self_segment S K).repeat_step P,Function.iterate_succ_apply']
    exact ⟨self_tape S K IH.1 IH.2 (by simp only [Product.sequence,List.length_append];omega),
      self_eps S K _⟩

theorem self_seq_inc {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) (z : O) :
    StrictMono (fun n : ℕ => (selfStep Φ G)^[n] z) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact self_strict S K _

/-- An actual finite root (one final ordinary limit row) attains the
supremum of the whole dynamically self-fed index ladder. -/
theorem self_close_tape {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) {U : Pat} {z : O} (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (closeAt U (selfBody Φ T (slot U))) (⨆ n : ℕ,(selfStep Φ G)^[n] z) := by
  rw [←dyadic_subseq (self_seq_inc S K z).monotone]
  exact Tape.close (self_tape S K B E P) ((self_segment S K).pos (slot_gt P))
    (fun m=>(self_iter_tape S K B E P (2^(m+1))).1)

theorem self_close_width {Φ : TailOp} {T : ℕ→Pat} {U : Pat} {n : ℕ}
    (N : 6≤n) (A : WideOp n Φ) (B : Wide n T) (C : Width n U) :
    Width n (closeAt U (selfBody Φ T (slot U))) := by
  intro r M
  simp only [closeAt,List.mem_append,List.mem_singleton] at M
  rcases M with (M|M)|rfl
  · exact C _ M
  · exact self_width N A B _ _ M
  · exact (RoadRankB.node_len _ _).trans N

def SelfPoint (Φ : TailOp) (G : O→O) (e : O) : Prop :=
  0<e ∧ e∈Set.range (itr Φ e G)

theorem self_point_limit {Φ : TailOp} {T : ℕ→Pat} {G : O→O}
    (S : Works Φ) (K : Kernel T G) (z : O) :
    SelfPoint Φ G (⨆ n : ℕ,(selfStep Φ G)^[n] z) := by
  let b := fun n : ℕ=>(selfStep Φ G)^[n] z
  let e := ⨆ n,b n
  have Z : z<e := (self_strict S K z).trans_le (by simpa [b] using Ordinal.le_iSup b 1)
  have P : 0<e := (zero_le : 0≤z).trans_lt Z
  refine ⟨P,(mem_itr S K P.ne').mpr ?_⟩
  intro β H m
  obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp H
  have N := itr_pow_normal S K β m
  have I := self_seq_inc S K z
  refine le_antisymm ?_ N.strictMono.le_apply
  change (itr Φ β)^[m] G (⨆ n,b n)≤e
  rw [N.map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  let k := max n j
  have V : β<b k := J.trans_le (I.monotone (le_max_right n j))
  have R : b (k+1)∈Set.range (itr Φ (b k) G) := by
    change (selfStep Φ G)^[k+1] z∈_
    rw [Function.iterate_succ_apply']
    exact (next_spec (itr_normal S K (b k)) (b k)).1.2
  have O : (itr Φ β)^[m] G (b (k+1))=b (k+1) :=
    (mem_itr S K (ne_of_gt ((zero_le : 0≤β).trans_lt V))).mp R β V m
  exact (N.monotone (I.monotone (show n≤k+1 by dsimp [k];omega))).trans
    (O.le.trans (Ordinal.le_iSup b (k+1)))

theorem self_point_eps {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) {e : O} (P : SelfPoint Φ G e) : ω^e=e := by
  obtain ⟨x,X⟩ := P.2
  exact X ▸ itr_eps S K e x

theorem self_step_below {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) {e z : O} (P : SelfPoint Φ G e) (Z : z<e) :
    selfStep Φ G z<e := by
  have E := self_point_eps S K P
  have L : IsSuccLimit e := E ▸ isSuccLimit_opow_left isSuccLimit_omega0 P.1.ne'
  have A : z+1<e := by simpa only [Order.succ_eq_add_one] using L.succ_lt Z
  have F : itr Φ z G e=e := (mem_itr S K P.1.ne').mp P.2 z Z 1
  have N := itr_normal S K z
  have B := N.strictMono A
  rw [F] at B
  exact ((next_spec N z).2 ⟨(lt_add_one z).trans_le N.strictMono.le_apply,_,rfl⟩).trans_lt B

/-- The actual rank is the least self-indexed closure point strictly
above the starting rank, not merely a lower bound for its supremum. -/
theorem self_least {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) (z : O) :
    IsLeast {e | z<e ∧ SelfPoint Φ G e} (⨆ n : ℕ,(selfStep Φ G)^[n] z) := by
  constructor
  · have H := Ordinal.le_iSup (fun n : ℕ=>(selfStep Φ G)^[n] z) 1
    exact ⟨(self_strict S K z).trans_le (by simpa using H),self_point_limit S K z⟩
  · intro e H
    have Q (n : ℕ) : (selfStep Φ G)^[n] z<e := by
      induction n with
      | zero => exact H.1
      | succ n IH => rw [Function.iterate_succ_apply']; exact self_step_below S K H.2 IH
    exact Ordinal.iSup_le fun n=>(Q n).le

theorem self_unbounded {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) : ¬ BddAbove {e | SelfPoint Φ G e} := by
  rintro ⟨z,Z⟩
  have A := (self_least S K z).1
  exact A.1.not_ge (Z A.2)

theorem self_closed {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) {s : Set O} (H : s⊆{e | SelfPoint Φ G e})
    (N : s.Nonempty) (B : BddAbove s) : SelfPoint Φ G (sSup s) := by
  obtain ⟨a,A⟩ := N
  have P : 0<sSup s := (H A).1.trans_le (le_csSup B A)
  refine ⟨P,(mem_itr S K P.ne').mpr ?_⟩
  intro β L m
  have F := itr_pow_normal S K β m
  refine le_antisymm ?_ F.strictMono.le_apply
  rw [F.map_sSup ⟨a,A⟩ B]
  apply csSup_le'
  rintro _ ⟨x,X,rfl⟩
  obtain ⟨y,Y,Hβ⟩ := exists_lt_of_lt_csSup ⟨a,A⟩ L
  -- choose the greater of x and y, which still belongs to the set
  let w := max x y
  have W : w∈s := by rcases le_total x y with L|L <;> simp [w,L,X,Y]
  have Q : β<w := Hβ.trans_le (le_max_right _ _)
  have C := (mem_itr S K (H W).1.ne').mp (H W).2 β Q m
  exact (F.monotone (le_max_left x y)).trans (C.le.trans (le_csSup B W))

def selfEnum (Φ : TailOp) (G : O→O) : O→O := enumOrd {e | SelfPoint Φ G e}

theorem self_normal {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) : IsNormal (selfEnum Φ G) :=
  isNormal_enumOrd (fun _ H N B=>self_closed S K H N B) (self_unbounded S K)

theorem self_range {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) : Set.range (selfEnum Φ G)={e | SelfPoint Φ G e} :=
  range_enumOrd (self_unbounded S K)

theorem self_next {Φ : TailOp} {T : ℕ→Pat} {G : O→O} (S : Works Φ)
    (K : Kernel T G) (z : O) :
    nextOf (selfEnum Φ G) z=⨆ n : ℕ,(selfStep Φ G)^[n] z := by
  have A := next_spec (self_normal S K) z
  rw [self_range S K] at A
  have B := self_least S K z
  exact le_antisymm (A.2 B.1) (B.2 A.1)

/-- Feedback and one ordinary closing row, applied to any supported
tail change. The rows depend only on j,q, not on the content or
length of the prefix whose rank supplies the current index. -/
def selfOp (Φ : TailOp) : TailOp :=
  ⟨fun j q=>Φ.rows j q++[readAt j q (q+Φ.len),nodeRow j (q+Φ.len+1)],
    Φ.len+2,selfEnum Φ⟩

theorem self_op_eq {Φ : TailOp} (S : Works Φ) (T : ℕ→Pat) :
    (selfOp Φ).op T=capStep (selfBody Φ T) := by
  funext j
  simp only [selfOp,TailOp.op,capStep,selfBody,List.length_append,List.length_singleton,S.size,
    List.append_assoc]
  simp only [Nat.add_assoc,List.singleton_append]

theorem self_op_width {Φ : TailOp} {n : ℕ} (N : 6≤n) (W : WideOp n Φ) :
    WideOp n (selfOp Φ) := by
  intro j q r M
  rcases List.mem_append.mp M with M|M
  · exact W _ _ _ M
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at M
    rcases M with rfl|rfl
    · exact N
    · exact (RoadRankB.node_len _ _).trans N

/-- A genuinely new generic higher operator, not a family of
individual rank witnesses: the self-indexed closure of every sound
tail transformation is itself a sound tail transformation.
Its raw width bound is unchanged for every width >=6. -/
theorem self_works {Φ : TailOp} (S : Works Φ) : Works (selfOp Φ) := by
  refine ⟨by simp [selfOp],?_,?_,?_,?_⟩
  · intro j q
    simp [selfOp,S.size]
  · intro j q d J Q
    simp only [selfOp,lift_append,S.again j q d J Q]
    congr 1
    have A : 3<q := by omega
    have B : ¬q+Φ.len<q := by omega
    have C : ¬q+Φ.len+1<q := by omega
    have D : ¬q+Φ.len+1+1<q := by omega
    simp [liftAt,mapRow,readAt,nodeRow,sh,A,show 0<q by omega,show 1<q by omega,
      show 2<q by omega,Q,J,show j≠0 by omega,B,C,D]
    omega
  · intro T G K
    rw [self_op_eq S]
    refine ⟨(self_segment S K).cap,self_normal S K,?_,?_⟩
    · intro x
      have R : selfEnum Φ G x∈Set.range (selfEnum Φ G) := ⟨x,rfl⟩
      rw [self_range S K] at R
      exact self_point_eps S K R
    · intro U z B E P
      change Tape (U++capStep (selfBody Φ T) (slot U)) (nextOf (selfEnum Φ G) z)
      rw [cap_eq,self_next S K]
      exact self_close_tape S K B E P
  · intro T G K x
    have R : selfEnum Φ G x∈Set.range (selfEnum Φ G) := ⟨x,rfl⟩
    rw [self_range S K] at R
    obtain ⟨a,A⟩ := R.2
    change G (selfEnum Φ G x)=selfEnum Φ G x
    exact A ▸ itr_base S K (selfEnum Φ G x) a

/-- Self-indexed closure points are cofinal among ACTUAL ranked
linked width-n tapes, rather than only at the abstract supremum. -/
theorem self_cofinal {Φ : TailOp} {T : ℕ→Pat} {G : O→O} {n : ℕ}
    (N : 6≤n) (S : Works Φ) (K : Kernel T G) (A : WideOp n Φ) (B : Wide n T)
    {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ SelfPoint Φ G e := by
  obtain ⟨z,M,L,E⟩ := below_eps N U
  obtain ⟨V,Vt,Vw⟩ := M
  let e := ⨆ n : ℕ,(selfStep Φ G)^[n] z
  have R := (self_least S K z).1
  exact ⟨e,⟨_,self_close_tape S K Vt E (Vt.nonempty_eps E),
    self_close_width N A B Vw⟩,L.trans R.1,R.2⟩

#print axioms self_works
#print axioms self_op_width
#print axioms self_cofinal

#print axioms self_point_limit
#print axioms self_least
#print axioms self_normal

#print axioms self_tape
#print axioms self_close_tape
#print axioms self_close_width

end
end LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex
