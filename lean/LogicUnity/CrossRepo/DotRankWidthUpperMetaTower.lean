import LogicUnity.CrossRepo.DotRankWidthUpperMetaAlgebra

namespace LogicUnity.CrossRepo.DotRankWidthUpperMetaTower
open Ordinal Order
open scoped Ordinal
open LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.Lanes.AstraA2
open RankLinked RoadRankA
open OpusRankWidthMove (WideOp)
open DotRankWidthUpperSelfIndex (O)
open DotRankWidthUpperMetaAlgebra
noncomputable section

def tower (M : Meta) (n : ℕ) : Meta := (limit^[n]) M

theorem tower_sound {M : Meta} (S : Sound M) (n : ℕ) : Sound (tower M n) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [tower,Function.iterate_succ_apply']; exact limit_sound IH

theorem tower_thin {M : Meta} {n : ℕ} (N : 6≤n) (W : Thin n M) (k : ℕ) :
    Thin n (tower M k) := by
  induction k with
  | zero => exact W
  | succ k IH => rw [tower,Function.iterate_succ_apply']; exact limit_thin N IH

theorem tower_len (M : Meta) (n : ℕ) : (tower M n).len=M.len+n := by
  induction n with
  | zero => simp [tower]
  | succ n IH =>
    rw [tower,Function.iterate_succ_apply']
    change (tower M n).len+1=M.len+(n+1)
    rw [IH,Nat.add_assoc]

theorem tower_rows (M : Meta) (n j q l : ℕ) :
    (tower M (n+1)).rows j q l =
      (tower M n).rows j q l ++ [nodeRow (q+l) (q+l+M.len+n)] := by
  rw [tower,Function.iterate_succ_apply']
  change (tower M n).rows j q l++[nodeRow (q+l) (q+l+(tower M n).len)]=_
  rw [tower_len]
  simp only [Nat.add_assoc]

def towerFn (M : Meta) (Φ : TailOp) (G : O→O) (n : ℕ) : O→O :=
  (tower M n).on Φ G

theorem tower_sequence {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {U : Pat} (P : 0<U.length) (n : ℕ) :
    sequence (U++(M.apply Φ).op T (slot U))
      [nodeRow (slot U+(T (slot U)).length+Φ.len)
        (slot U+(T (slot U)).length+Φ.len+M.len)] n =
      U++((tower M n).apply Φ).op T (slot U) := by
  induction n with
  | zero => simp [sequence_zero,tower]
  | succ n IH =>
    rw [sequence_step,IH]
    have J := slot_gt P
    have L := A.pos
    have V : slot (U++(M.apply Φ).op T (slot U))=
      slot U+(T (slot U)).length+Φ.len+M.len := by
      simp only [slot_add,TailOp.op,Meta.apply,List.length_append,S.size,A.size];omega
    rw [V,List.length_singleton,one_mul,
      lift_row (by omega : 3≤slot U+(T (slot U)).length+Φ.len+M.len)
      (by omega : 3≤slot U+(T (slot U)).length+Φ.len) le_rfl,
      sh,if_pos (by omega : slot U+(T (slot U)).length+Φ.len<
        slot U+(T (slot U)).length+Φ.len+M.len)]
    simp only [TailOp.op,Meta.apply,tower_rows,List.append_assoc]

theorem tower_normal {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) : IsNormal (towerFn M Φ G n) :=
  (((tower_sound A n).works S).jumps K).normal

theorem tower_fix_step {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) {x : O}
    (X : x∈Set.range (towerFn M Φ G (n+1))) : towerFn M Φ G n x=x := by
  change x∈Set.range ((tower M (n+1)).on Φ G) at X
  rw [tower,Function.iterate_succ_apply'] at X
  change x∈Set.range (derivFamily (series (tower M n) Φ G)) at X
  have E := (mem_range_derivFamily (series_normal (tower_sound A n) S K)).mp X 1
  simpa only [series,Function.iterate_one,Meta.apply,towerFn] using E

theorem tower_anti {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {n m : ℕ} (L : n≤m) {x : O}
    (X : x∈Set.range (towerFn M Φ G m)) : x∈Set.range (towerFn M Φ G n) := by
  induction m,L using Nat.le_induction with
  | base => exact X
  | succ m _ IH => exact IH ⟨x,tower_fix_step A S K m X⟩

theorem tower_fixed {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {n m : ℕ} (L : n<m) {x : O}
    (X : x∈Set.range (towerFn M Φ G m)) : towerFn M Φ G n x=x :=
  tower_fix_step A S K n (tower_anti A S K (Nat.succ_le_of_lt L) X)

theorem tower_next_mono {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    Monotone fun n=>nextOf (towerFn M Φ G n) z := by
  intro n m L
  have X := (next_spec (tower_normal A S K m) z).1
  exact (next_spec (tower_normal A S K n) z).2 ⟨X.1,tower_anti A S K L X.2⟩

/-- Turn the operation M -> limit(M) itself into a literal
limit of all finite nesting levels. The higher operator library,
not merely a scalar index, is growing along the copied sequence. -/
def superLimit (M : Meta) : Meta :=
  ⟨M.len+2,fun j q l=>M.rows j q l++
    [nodeRow (q+l) (q+l+M.len),nodeRow (q+l+M.len) (q+l+M.len+1)],
    fun Φ G=>derivFamily (towerFn M Φ G)⟩

theorem super_next {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    nextOf ((superLimit M).on Φ G) z=⨆ n,nextOf (towerFn M Φ G n) z := by
  have N (n : ℕ) := tower_normal A S K n
  have X := next_spec (isNormal_derivFamily (towerFn M Φ G)) z
  refine le_antisymm ?_ ?_
  · apply X.2
    refine ⟨(next_spec (N 0) z).1.1.trans_le (Ordinal.le_iSup _ 0),?_⟩
    apply (mem_range_derivFamily N).mpr
    intro i
    refine le_antisymm ?_ (N i).strictMono.le_apply
    rw [(N i).map_iSup bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    let m := max n (i+1)
    have Y := tower_fixed A S K (show i<m by dsimp [m];omega) (next_spec (N m) z).1.2
    exact ((N i).monotone (tower_next_mono A S K z (show n≤m by dsimp [m];omega))).trans
      (Y.le.trans (Ordinal.le_iSup _ m))
  · apply Ordinal.iSup_le
    intro n
    exact (next_spec (N n) z).2 ⟨X.1.1,_,(mem_range_derivFamily N).mp X.1.2 n⟩

theorem super_eq {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    (T : ℕ→Pat) (U : Pat) :
    U++((superLimit M).apply Φ).op T (slot U)=
      closeAt (U++(M.apply Φ).op T (slot U))
        [nodeRow (slot U+(T (slot U)).length+Φ.len)
          (slot U+(T (slot U)).length+Φ.len+M.len)] := by
  simp only [superLimit,Meta.apply,TailOp.op,closeAt,slot_add,List.length_append,
    S.size,A.size,List.append_assoc,List.length_singleton]
  simp only [Nat.add_assoc,List.singleton_append]

theorem super_tape {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {U : Pat} {z : O}
    (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (U++((superLimit M).apply Φ).op T (slot U)) (nextOf ((superLimit M).on Φ G) z) := by
  rw [super_eq A S,super_next A S K,←dyadic_subseq (tower_next_mono A S K z)]
  have R (n : ℕ) : Tape (sequence (U++(M.apply Φ).op T (slot U))
      [nodeRow (slot U+(T (slot U)).length+Φ.len)
        (slot U+(T (slot U)).length+Φ.len+M.len)] n)
      (nextOf (towerFn M Φ G n) z) := by
    rw [tower_sequence A S K P]
    exact (((tower_sound A n).works S).jumps K).step B E P
  exact Tape.close (by simpa only [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] using R 1)
    (by simp) (fun m=>R (2^(m+1)))

theorem super_thin {M : Meta} {n : ℕ} (N : 6≤n) (W : Thin n M) :
    Thin n (superLimit M) := by
  intro j q l r R
  rcases List.mem_append.mp R with R|R
  · exact W _ _ _ _ R
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at R
    rcases R with rfl|rfl <;> exact (RoadRankB.node_len _ _).trans N

theorem super_segment {M : Meta} (A : Sound M) {Φ : TailOp} (S : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) :
    Segment (((superLimit M).apply Φ).op T) := by
  let B := ((limit_sound A).works S).jumps K
  have E (j : ℕ) : ((superLimit M).apply Φ).op T j =
      ((limit M).apply Φ).op T j ++
      [nodeRow (j+(T j).length+Φ.len+M.len) (j+(T j).length+Φ.len+M.len+1)] := by
    simp [superLimit,limit,Meta.apply,TailOp.op,List.append_assoc]
  constructor
  · intro j J
    obtain ⟨R,R0⟩ := B.toSegment.head j J
    rw [E,R0]
    exact ⟨_,rfl⟩
  · intro j J c C CJ d
    have H := B.toSegment.shift j J c C CJ d
    have V : (T (j+d)).length=(T j).length := by rw [←K.toSegment.shift j J c C CJ d,lift_len]
    change liftAt c d (((superLimit M).apply Φ).op T j)=((superLimit M).apply Φ).op T (j+d)
    rw [E,E,lift_append,H,V,lift_row (by omega : 3≤c)
      (by omega : 3≤j+(T j).length+Φ.len+M.len) (by omega : c≤j+(T j).length+Φ.len+M.len+1)]
    simp only [sh,if_neg (show ¬j+(T j).length+Φ.len+M.len<c by omega)]
    rw [show j+(T j).length+Φ.len+M.len+d=j+d+(T j).length+Φ.len+M.len by omega,
        show j+(T j).length+Φ.len+M.len+1+d=j+d+(T j).length+Φ.len+M.len+1 by omega]

theorem super_shift (q l m c d : ℕ) (HC : 3≤c) (H : c≤q+l)
    (P : 3≤q+l) :
    liftAt c d [nodeRow (q+l) (q+l+m),nodeRow (q+l+m) (q+l+m+1)] =
      [nodeRow (q+l+d) (q+l+m+d),nodeRow (q+l+m+d) (q+l+m+1+d)] := by
  rw [show [nodeRow (q+l) (q+l+m),nodeRow (q+l+m) (q+l+m+1)]=
    [nodeRow (q+l) (q+l+m)]++[nodeRow (q+l+m) (q+l+m+1)] by rfl,
    lift_append,lift_row HC P (by omega),lift_row HC (by omega) (by omega),
    sh,if_neg (not_lt.mpr H),sh,if_neg (by omega : ¬q+l+m<c)]
  rfl

/-- The omega-limit across *nesting depths of the meta-limit
constructor* is again a sound repeatable Meta, not just a kernel. -/
theorem super_sound {M : Meta} (A : Sound M) : Sound (superLimit M) where
  pos := by simp [superLimit]
  size := by intro j q l; simp [superLimit,A.size]
  baseShift := by
    intro j q l d J Q
    simp only [superLimit,lift_append,A.baseShift j q l d J Q,
      super_shift q l M.len q d (by omega) (by omega) (by omega)]
    rw [show q+l+d=q+d+l by omega,show q+l+M.len+d=q+d+l+M.len by omega,
        show q+l+M.len+1+d=q+d+l+M.len+1 by omega]
  repeatShift := by
    intro j q l c d J Q C H
    simp only [superLimit,lift_append,A.repeatShift j q l c d J Q C H,
      super_shift q l M.len c d (by omega) H (by omega)]
    simp only [show q+l+d=q+(l+d) by omega,
      show q+l+M.len+d=q+(l+d)+M.len by omega,
      show q+l+M.len+1+d=q+(l+d)+M.len+1 by omega]
  works := by
    intro Φ S
    refine ⟨by simp [Meta.apply,superLimit],?_,?_,?_,?_⟩
    · intro j q
      simp [Meta.apply,superLimit,S.size,A.size,Nat.add_assoc]
    · intro j q d J Q
      simp only [Meta.apply,superLimit,lift_append,S.again j q d J Q,
        A.baseShift j q Φ.len d J Q,
        super_shift q Φ.len M.len q d (by omega) (by omega) (by omega)]
      rw [show q+Φ.len+d=q+d+Φ.len by omega,
          show q+Φ.len+M.len+d=q+d+Φ.len+M.len by omega,
          show q+Φ.len+M.len+1+d=q+d+Φ.len+M.len+1 by omega]
    · intro T G K
      refine ⟨super_segment A S K,isNormal_derivFamily (towerFn M Φ G),?_,?_⟩
      · intro x
        let y := derivFamily (towerFn M Φ G) x
        have H := (mem_range_derivFamily (tower_normal A S K)).mp
          (show y∈Set.range (derivFamily (towerFn M Φ G)) from ⟨x,rfl⟩) 0
        change M.on Φ G y=y at H
        change ω^y=y
        exact H ▸ ((A.works S).jumps K).eps y
      · intro U z B E P
        exact super_tape A S K B E P
    · intro T G K x
      let y := derivFamily (towerFn M Φ G) x
      have H := (mem_range_derivFamily (tower_normal A S K)).mp
        (show y∈Set.range (derivFamily (towerFn M Φ G)) from ⟨x,rfl⟩) 0
      change M.on Φ G y=y at H
      change G y=y
      exact H ▸ (A.works S).fixes K y
  fixes := by
    intro Φ T G S K x
    let y := derivFamily (towerFn M Φ G) x
    have H := (mem_range_derivFamily (tower_normal A S K)).mp
      (show y∈Set.range (derivFamily (towerFn M Φ G)) from ⟨x,rfl⟩) 0
    change M.on Φ G y=y at H
    change Φ.on G y=y
    exact H ▸ A.fixes S K y

theorem super_cofinal {M : Meta} {Φ : TailOp} {T : ℕ→Pat} {G : O→O} {n : ℕ}
    (N : 6≤n) (A : Sound M) (W : Thin n M) (S : Works Φ) (V : WideOp n Φ)
    (K : Kernel T G) (F : OpusRankWidthMove.Wide n T) {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧ ∀ k : ℕ,towerFn M Φ G k e=e := by
  obtain ⟨z,⟨P,B,WP⟩,L,E⟩ := below_eps N U
  let J := ((super_sound A).works S).jumps K
  let e := nextOf ((superLimit M).on Φ G) z
  have X := (next_spec J.normal z).1
  obtain ⟨a,H⟩ := X.2
  have P0 : 0<P.length := B.nonempty_eps E
  have R := J.step B E P0
  have W0 : Width n (P++((superLimit M).apply Φ).op T (slot P)) := by
    intro r R
    rcases List.mem_append.mp R with R|R
    · exact WP _ R
    · rcases List.mem_append.mp R with R|R
      · exact F _ _ R
      · exact apply_thin (super_thin N W) V _ _ _ R
  have EE : ω^e=e := by
    change ω^(nextOf ((superLimit M).on Φ G) z)=nextOf ((superLimit M).on Φ G) z
    exact H ▸ J.eps a
  refine ⟨e,⟨_,R,W0⟩,L.trans X.1,EE,?_⟩
  exact (mem_range_derivFamily (tower_normal A S K)).mp X.2

#print axioms super_sound
#print axioms super_cofinal

#print axioms super_tape

end
end LogicUnity.CrossRepo.DotRankWidthUpperMetaTower
