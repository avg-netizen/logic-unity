import LogicUnity.CrossRepo.DotRankWidthUpperMetaTower

namespace LogicUnity.CrossRepo.DotRankWidthUpperHigherLimits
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

/-- First link to the old anchor, all subsequent links to the first
new owner. The arity r is unbounded, all rows have width at most six. -/
def links (p s r : ℕ) : Pat :=
  (List.range (r+1)).map (fun i=>nodeRow (if i=0 then p else s) (s+i))

@[simp] theorem links_len (p s r : ℕ) : (links p s r).length=r+1 := by simp [links]

theorem links_step (p s r : ℕ) :
    links p s (r+1)=links p s r++[nodeRow s (s+r+1)] := by
  simp [links,List.range_succ,Nat.add_assoc]

theorem links_lift {p s c : ℕ} (P : 3≤p) (S : 3≤s) (C : 3≤c) (B : c≤s)
    (d r : ℕ) :
    liftAt c d (links p s r)=links (sh c d p) (s+d) r := by
  unfold links liftAt
  rw [List.map_map]
  apply List.map_congr_left
  intro i I
  have X : mapRow (sh c d) (nodeRow (if i=0 then p else s) (s+i))=
      nodeRow (sh c d (if i=0 then p else s)) (s+i+d) := by
    have Q : 3≤(if i=0 then p else s) := by split <;> assumption
    have H := lift_row C Q (show c≤s+i by omega) (d:=d)
    exact List.cons.inj H |>.1
  simp only [Function.comp_apply,X]
  by_cases E : i=0
  · subst i; simp
  · simp [E,sh,show ¬s<c by omega]
    rw [show s+i+d=s+d+i by omega]

theorem links_thin {n : ℕ} (N : 6≤n) (p s r : ℕ) :
    ∀ x∈links p s r,x.1.length≤n := by
  intro x X
  obtain ⟨i,I,rfl⟩ := List.mem_map.mp X
  exact (RoadRankB.node_len _ _).trans N

/-- A higher step H appends the r+1 link block, preserves the
sound Meta calculus, and fixes the preceding Meta function. -/
structure Step (r : ℕ) (H : Meta→Meta) : Prop where
  rows : ∀ M j q l,(H M).rows j q l=
    M.rows j q l++links (q+l) (q+l+M.len) r
  len : ∀ M,(H M).len=M.len+r+1
  sound : ∀ {M},Sound M→Sound (H M)
  fixes : ∀ {M Φ T G},Sound M→Works Φ→Kernel T G→∀ x,
    M.on Φ G ((H M).on Φ G x)=(H M).on Φ G x

theorem limit_step : Step 0 limit where
  rows := by intros; rfl
  len := by simp [limit]
  sound := @limit_sound
  fixes := by
    intro M Φ T G A S K x
    exact (mem_range_derivFamily (series_normal A S K)).mp
      (show (limit M).on Φ G x∈Set.range (derivFamily (series M Φ G)) from ⟨x,rfl⟩) 1

def hfn (H : Meta→Meta) (M : Meta) (Φ : TailOp) (G : O→O) (n : ℕ) : O→O :=
  ((H^[n]) M).on Φ G

def hclose (r : ℕ) (H : Meta→Meta) (M : Meta) : Meta :=
  ⟨M.len+(r+2),fun j q l=>M.rows j q l++links (q+l) (q+l+M.len) (r+1),
    fun Φ G=>derivFamily (hfn H M Φ G)⟩

theorem hsound {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M) (n : ℕ) :
    Sound ((H^[n]) M) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [Function.iterate_succ_apply'];exact A.sound IH

theorem hlen {r : ℕ} {H : Meta→Meta} (A : Step r H) (M : Meta) (n : ℕ) :
    ((H^[n]) M).len=M.len+(r+1)*n := by
  induction n with
  | zero => simp
  | succ n IH => rw [Function.iterate_succ_apply',A.len,IH,Nat.mul_succ];omega

theorem hsequence {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G)
    {U : Pat} (P : 0<U.length) (n : ℕ) :
    sequence (U++(M.apply Φ).op T (slot U))
      (links (slot U+(T (slot U)).length+Φ.len) (slot U+(T (slot U)).length+Φ.len+M.len) r) n =
      U++(((H^[n]) M).apply Φ).op T (slot U) := by
  induction n with
  | zero => simp [sequence_zero]
  | succ n IH =>
    have J := slot_gt P
    have L := S.pos
    rw [sequence_step,IH]
    have V : slot (U++(M.apply Φ).op T (slot U))=
      slot U+(T (slot U)).length+Φ.len+M.len := by
      simp only [slot_add,TailOp.op,Meta.apply,List.length_append,F.size,S.size];omega
    rw [V,links_len,links_lift (by omega) (by omega) (by omega) le_rfl,
      sh,if_pos (by omega : slot U+(T (slot U)).length+Φ.len<
        slot U+(T (slot U)).length+Φ.len+M.len),Function.iterate_succ_apply']
    simp only [TailOp.op,Meta.apply,A.rows,hlen A,List.append_assoc,Nat.add_assoc]

theorem hnormal {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) :
    IsNormal (hfn H M Φ G n) :=
  (((hsound A S n).works F).jumps K).normal

theorem hfix_step {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G)
    (n : ℕ) {x : O} (X : x∈Set.range (hfn H M Φ G (n+1))) :
    hfn H M Φ G n x=x := by
  obtain ⟨y,rfl⟩ := X
  simpa only [hfn,Function.iterate_succ_apply'] using A.fixes (hsound A S n) F K y

theorem hanti {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G)
    {n m : ℕ} (L : n≤m) {x : O} (X : x∈Set.range (hfn H M Φ G m)) :
    x∈Set.range (hfn H M Φ G n) := by
  induction m,L using Nat.le_induction with
  | base => exact X
  | succ m _ IH => exact IH ⟨x,hfix_step A S F K m X⟩

theorem hfixed {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G)
    {n m : ℕ} (L : n<m) {x : O} (X : x∈Set.range (hfn H M Φ G m)) :
    hfn H M Φ G n x=x :=
  hfix_step A S F K n (hanti A S F K (Nat.succ_le_of_lt L) X)

theorem hnext_mono {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    Monotone fun n=>nextOf (hfn H M Φ G n) z := by
  intro n m L
  have X := (next_spec (hnormal A S F K m) z).1
  exact (next_spec (hnormal A S F K n) z).2 ⟨X.1,hanti A S F K L X.2⟩

theorem hnext {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    nextOf ((hclose r H M).on Φ G) z=⨆ n,nextOf (hfn H M Φ G n) z := by
  have N (n : ℕ) := hnormal A S F K n
  have X := next_spec (isNormal_derivFamily (hfn H M Φ G)) z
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
    have Q := hfixed A S F K (show i<m by dsimp [m];omega) (next_spec (N m) z).1.2
    exact ((N i).monotone (hnext_mono A S F K z (show n≤m by dsimp [m];omega))).trans
      (Q.le.trans (Ordinal.le_iSup _ m))
  · apply Ordinal.iSup_le
    intro n
    exact (next_spec (N n) z).2 ⟨X.1.1,_,(mem_range_derivFamily N).mp X.1.2 n⟩

theorem hclose_eq (r : ℕ) (H : Meta→Meta) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) (T : ℕ→Pat) (U : Pat) :
    U++((hclose r H M).apply Φ).op T (slot U)=
      closeAt (U++(M.apply Φ).op T (slot U))
        (links (slot U+(T (slot U)).length+Φ.len) (slot U+(T (slot U)).length+Φ.len+M.len) r) := by
  simp only [hclose,Meta.apply,TailOp.op,closeAt,slot_add,List.length_append,
    S.size,F.size,links_len,List.append_assoc,links_step,Nat.add_assoc]

theorem hclose_tape {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G)
    {U : Pat} {z : O} (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (U++((hclose r H M).apply Φ).op T (slot U)) (nextOf ((hclose r H M).on Φ G) z) := by
  rw [hclose_eq r H S F,hnext A S F K,←dyadic_subseq (hnext_mono A S F K z)]
  have R (n : ℕ) : Tape (sequence (U++(M.apply Φ).op T (slot U))
      (links (slot U+(T (slot U)).length+Φ.len) (slot U+(T (slot U)).length+Φ.len+M.len) r) n)
      (nextOf (hfn H M Φ G n) z) := by
    rw [hsequence A S F K P]
    exact (((hsound A S n).works F).jumps K).step B E P
  exact Tape.close (by simpa only [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] using R 1)
    (by simp) (fun m=>R (2^(m+1)))

theorem hclose_segment {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M)
    {Φ : TailOp} (F : Works Φ) {T : ℕ→Pat} {G : O→O} (K : Kernel T G) :
    Segment (((hclose r H M).apply Φ).op T) := by
  let B := ((A.sound S).works F).jumps K
  have E (j : ℕ) : ((hclose r H M).apply Φ).op T j =
      ((H M).apply Φ).op T j ++
      [nodeRow (j+(T j).length+Φ.len+M.len) (j+(T j).length+Φ.len+M.len+r+1)] := by
    simp only [hclose,Meta.apply,TailOp.op,links_step,A.rows,List.append_assoc]
  constructor
  · intro j J
    obtain ⟨Q,Q0⟩ := B.toSegment.head j J
    rw [E,Q0]
    exact ⟨_,rfl⟩
  · intro j J c C CJ d
    have V := B.toSegment.shift j J c C CJ d
    have L : (T (j+d)).length=(T j).length := by rw [←K.toSegment.shift j J c C CJ d,lift_len]
    change liftAt c d (((hclose r H M).apply Φ).op T j)=((hclose r H M).apply Φ).op T (j+d)
    rw [E,E,lift_append,V,L,lift_row (by omega : 3≤c)
      (by omega : 3≤j+(T j).length+Φ.len+M.len) (by omega : c≤j+(T j).length+Φ.len+M.len+r+1)]
    simp only [sh,if_neg (show ¬j+(T j).length+Φ.len+M.len<c by omega)]
    rw [show j+(T j).length+Φ.len+M.len+d=j+d+(T j).length+Φ.len+M.len by omega,
        show j+(T j).length+Φ.len+M.len+r+1+d=j+d+(T j).length+Φ.len+M.len+r+1 by omega]

theorem hclose_sound {r : ℕ} {H : Meta→Meta} (A : Step r H) {M : Meta} (S : Sound M) :
    Sound (hclose r H M) where
  pos := by simp [hclose]
  size := by intro j q l; simp [hclose,S.size]
  baseShift := by
    intro j q l d J Q
    simp only [hclose,lift_append,S.baseShift j q l d J Q,
      links_lift (by omega : 3≤q+l) (by omega : 3≤q+l+M.len)
        (by omega : 3≤q) (by omega : q≤q+l+M.len),sh,if_neg (by omega : ¬q+l<q)]
    rw [show q+l+d=q+d+l by omega,show q+l+M.len+d=q+d+l+M.len by omega]
  repeatShift := by
    intro j q l c d J Q C L
    simp only [hclose,lift_append,S.repeatShift j q l c d J Q C L,
      links_lift (by omega : 3≤q+l) (by omega : 3≤q+l+M.len)
        (by omega : 3≤c) (by omega : c≤q+l+M.len),sh,if_neg (by omega : ¬q+l<c)]
    rw [show q+l+d=q+(l+d) by omega,show q+l+M.len+d=q+(l+d)+M.len by omega]
  works := by
    intro Φ F
    refine ⟨by simp [Meta.apply,hclose],?_,?_,?_,?_⟩
    · intro j q
      simp [Meta.apply,hclose,F.size,S.size,Nat.add_assoc]
    · intro j q d J Q
      simp only [Meta.apply,hclose,lift_append,F.again j q d J Q,S.baseShift j q Φ.len d J Q,
        links_lift (by omega : 3≤q+Φ.len) (by omega : 3≤q+Φ.len+M.len)
          (by omega : 3≤q) (by omega : q≤q+Φ.len+M.len),
        sh,if_neg (by omega : ¬q+Φ.len<q)]
      rw [show q+Φ.len+d=q+d+Φ.len by omega,
          show q+Φ.len+M.len+d=q+d+Φ.len+M.len by omega]
    · intro T G K
      refine ⟨hclose_segment A S F K,isNormal_derivFamily (hfn H M Φ G),?_,?_⟩
      · intro x
        let y := derivFamily (hfn H M Φ G) x
        have R := (mem_range_derivFamily (hnormal A S F K)).mp
          (show y∈Set.range (derivFamily (hfn H M Φ G)) from ⟨x,rfl⟩) 0
        change M.on Φ G y=y at R
        change ω^y=y
        exact R ▸ ((S.works F).jumps K).eps y
      · intro U z B E P
        exact hclose_tape A S F K B E P
    · intro T G K x
      let y := derivFamily (hfn H M Φ G) x
      have R := (mem_range_derivFamily (hnormal A S F K)).mp
        (show y∈Set.range (derivFamily (hfn H M Φ G)) from ⟨x,rfl⟩) 0
      change M.on Φ G y=y at R
      change G y=y
      exact R ▸ (S.works F).fixes K y
  fixes := by
    intro Φ T G F K x
    let y := derivFamily (hfn H M Φ G) x
    have R := (mem_range_derivFamily (hnormal A S F K)).mp
      (show y∈Set.range (derivFamily (hfn H M Φ G)) from ⟨x,rfl⟩) 0
    change M.on Φ G y=y at R
    change Φ.on G y=y
    exact R ▸ S.fixes F K y

theorem hclose_step {r : ℕ} {H : Meta→Meta} (A : Step r H) :
    Step (r+1) (hclose r H) where
  rows := by intros; rfl
  len := by intro M; simp [hclose,Nat.add_assoc]
  sound := hclose_sound A
  fixes := by
    intro M Φ T G S F K x
    exact (mem_range_derivFamily (hnormal A S F K)).mp
      (show (hclose r H M).on Φ G x∈Set.range (derivFamily (hfn H M Φ G)) from ⟨x,rfl⟩) 0

/-- Arbitrary finite higher levels, with the previous-level action
iterated on the Meta itself. No per-level hypothesis or new width. -/
def higher : ℕ→Meta→Meta
  | 0 => limit
  | r+1 => hclose r (higher r)

theorem higher_step (r : ℕ) : Step r (higher r) := by
  induction r with
  | zero => exact limit_step
  | succ r IH => exact hclose_step IH

theorem higher_sound (r : ℕ) {M : Meta} (S : Sound M) : Sound (higher r M) :=
  (higher_step r).sound S

theorem higher_thin (r : ℕ) {M : Meta} {n : ℕ} (N : 6≤n) (S : Thin n M) : Thin n (higher r M) := by
  intro j q l x X
  rw [(higher_step r).rows] at X
  rcases List.mem_append.mp X with X|X
  · exact S _ _ _ _ X
  · exact links_thin N _ _ _ _ X

def higherFn (M : Meta) (Φ : TailOp) (G : O→O) (n : ℕ) :=
  (higher n M).on Φ G

theorem higher_normal {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) : IsNormal (higherFn M Φ G n) :=
  (((higher_sound n S).works F).jumps K).normal

theorem higher_fix_step {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) {x : O}
    (X : x∈Set.range (higherFn M Φ G (n+1))) : higherFn M Φ G n x=x := by
  change x∈Set.range (derivFamily (hfn (higher n) M Φ G)) at X
  have R := (mem_range_derivFamily (hnormal (higher_step n) S F K)).mp X 1
  simpa only [hfn,Function.iterate_one,higherFn] using R

theorem higher_anti {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {n m : ℕ} (L : n≤m) {x : O}
    (X : x∈Set.range (higherFn M Φ G m)) : x∈Set.range (higherFn M Φ G n) := by
  induction m,L using Nat.le_induction with
  | base => exact X
  | succ m _ IH => exact IH ⟨x,higher_fix_step S F K m X⟩

theorem higher_fixed {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {n m : ℕ} (L : n<m) {x : O}
    (X : x∈Set.range (higherFn M Φ G m)) : higherFn M Φ G n x=x :=
  higher_fix_step S F K n (higher_anti S F K (Nat.succ_le_of_lt L) X)

theorem higher_next_mono {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    Monotone fun n=>nextOf (higherFn M Φ G n) z := by
  intro n m L
  have X := (next_spec (higher_normal S F K m) z).1
  exact (next_spec (higher_normal S F K n) z).2 ⟨X.1,higher_anti S F K L X.2⟩

/-- Close over ALL finite higher levels, not just all powers of
one fixed-level constructor. This adds exactly three link rows. -/
def omegaHigher (M : Meta) : Meta :=
  ⟨M.len+3,fun j q l=>M.rows j q l++
    [nodeRow (q+l) (q+l+M.len),nodeRow (q+l+M.len) (q+l+M.len+1),
      nodeRow (q+l+M.len+1) (q+l+M.len+2)],
    fun Φ G=>derivFamily (higherFn M Φ G)⟩

theorem omega_next {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    nextOf ((omegaHigher M).on Φ G) z=⨆ n,nextOf (higherFn M Φ G n) z := by
  have N (n : ℕ) := higher_normal S F K n
  have X := next_spec (isNormal_derivFamily (higherFn M Φ G)) z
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
    have Q := higher_fixed S F K (show i<m by dsimp [m];omega) (next_spec (N m) z).1.2
    exact ((N i).monotone (higher_next_mono S F K z (show n≤m by dsimp [m];omega))).trans
      (Q.le.trans (Ordinal.le_iSup _ m))
  · apply Ordinal.iSup_le
    intro n
    exact (next_spec (N n) z).2 ⟨X.1.1,_,(mem_range_derivFamily N).mp X.1.2 n⟩

/-- Repeating only the second link of the new block varies the entire
higher level, as opposed to varying the number of iterations at one level. -/
theorem higher_sequence {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {U : Pat} (P : 0<U.length) (n : ℕ) :
    sequence (U++((higher 0 M).apply Φ).op T (slot U))
      [nodeRow (slot U+(T (slot U)).length+Φ.len+M.len)
        (slot U+(T (slot U)).length+Φ.len+M.len+1)] n =
      U++((higher n M).apply Φ).op T (slot U) := by
  induction n with
  | zero => simp [sequence_zero]
  | succ n IH =>
    have J := slot_gt P
    rw [sequence_step,IH]
    have V : slot (U++((higher 0 M).apply Φ).op T (slot U))=
      slot U+(T (slot U)).length+Φ.len+M.len+1 := by
      simp only [slot_add,TailOp.op,Meta.apply,List.length_append,F.size,
        ((higher_sound 0 S).size), (higher_step 0).len]
      omega
    -- The position calculation uses the full Meta size, not the width.
    rw [V,List.length_singleton,one_mul,
      lift_row (by omega : 3≤slot U+(T (slot U)).length+Φ.len+M.len+1)
      (by omega : 3≤slot U+(T (slot U)).length+Φ.len+M.len) le_rfl,
      sh,if_pos (by omega : slot U+(T (slot U)).length+Φ.len+M.len<
        slot U+(T (slot U)).length+Φ.len+M.len+1)]
    simp only [TailOp.op,Meta.apply,(higher_step n).rows,(higher_step (n+1)).rows,
      links_step,List.append_assoc,Nat.add_assoc,Nat.add_comm 1 n]

theorem omega_eq {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    (T : ℕ→Pat) (U : Pat) :
    U++((omegaHigher M).apply Φ).op T (slot U)=
      closeAt (U++((higher 0 M).apply Φ).op T (slot U))
        [nodeRow (slot U+(T (slot U)).length+Φ.len+M.len)
          (slot U+(T (slot U)).length+Φ.len+M.len+1)] := by
  simp only [omegaHigher,Meta.apply,TailOp.op,closeAt,slot_add,List.length_append,
    F.size,(higher_step 0).rows,links_len,S.size,List.append_assoc,List.length_singleton]
  simp [links,Nat.add_assoc]

theorem omega_tape {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {U : Pat} {z : O}
    (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (U++((omegaHigher M).apply Φ).op T (slot U)) (nextOf ((omegaHigher M).on Φ G) z) := by
  rw [omega_eq S F,omega_next S F K,←dyadic_subseq (higher_next_mono S F K z)]
  have R (n : ℕ) : Tape (sequence (U++((higher 0 M).apply Φ).op T (slot U))
      [nodeRow (slot U+(T (slot U)).length+Φ.len+M.len)
        (slot U+(T (slot U)).length+Φ.len+M.len+1)] n)
      (nextOf (higherFn M Φ G n) z) := by
    rw [higher_sequence S F K P]
    exact (((higher_sound n S).works F).jumps K).step B E P
  exact Tape.close (by simpa only [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] using R 1)
    (by simp) (fun m=>R (2^(m+1)))

theorem omega_node_shift {p s c : ℕ} (C : 3≤c) (P : c≤p) (Q : p≤s) (d : ℕ) :
    liftAt c d [nodeRow p s,nodeRow s (s+1),nodeRow (s+1) (s+2)]=
      [nodeRow (p+d) (s+d),nodeRow (s+d) (s+1+d),nodeRow (s+1+d) (s+2+d)] := by
  rw [show [nodeRow p s,nodeRow s (s+1),nodeRow (s+1) (s+2)]=
        [nodeRow p s]++[nodeRow s (s+1)]++[nodeRow (s+1) (s+2)] by rfl,
    lift_append,lift_append,lift_row C (by omega) (by omega),
    lift_row C (by omega) (by omega),lift_row C (by omega) (by omega)]
  simp [sh,if_neg (not_lt.mpr P),if_neg (by omega : ¬s<c),if_neg (by omega : ¬s+1<c)]

theorem omega_segment {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) : Segment (((omegaHigher M).apply Φ).op T) := by
  let A := ((higher_sound 1 S).works F).jumps K
  have E (j : ℕ) : ((omegaHigher M).apply Φ).op T j =
      ((higher 1 M).apply Φ).op T j ++
        [nodeRow (j+(T j).length+Φ.len+M.len+1) (j+(T j).length+Φ.len+M.len+2)] := by
    simp only [omegaHigher,Meta.apply,TailOp.op,(higher_step 1).rows,List.append_assoc]
    simp [links,Nat.add_assoc]
    rfl
  constructor
  · intro j J
    obtain ⟨R,R0⟩ := A.toSegment.head j J
    rw [E,R0]
    exact ⟨_,rfl⟩
  · intro j J c C CJ d
    have H := A.toSegment.shift j J c C CJ d
    have L : (T (j+d)).length=(T j).length := by rw [←K.toSegment.shift j J c C CJ d,lift_len]
    change liftAt c d (((omegaHigher M).apply Φ).op T j)=((omegaHigher M).apply Φ).op T (j+d)
    rw [E,E,lift_append,H,L,lift_row (by omega : 3≤c)
      (by omega : 3≤j+(T j).length+Φ.len+M.len+1) (by omega : c≤j+(T j).length+Φ.len+M.len+2)]
    simp only [sh,if_neg (show ¬j+(T j).length+Φ.len+M.len+1<c by omega)]
    rw [show j+(T j).length+Φ.len+M.len+1+d=j+d+(T j).length+Φ.len+M.len+1 by omega,
        show j+(T j).length+Φ.len+M.len+2+d=j+d+(T j).length+Φ.len+M.len+2 by omega]

theorem omega_sound {M : Meta} (S : Sound M) : Sound (omegaHigher M) where
  pos := by simp [omegaHigher]
  size := by intro j q l; simp [omegaHigher,S.size]
  baseShift := by
    intro j q l d J Q
    simp only [omegaHigher,lift_append,S.baseShift j q l d J Q,
      omega_node_shift (by omega : 3≤q) (by omega : q≤q+l) (by omega : q+l≤q+l+M.len)]
    rw [show q+l+d=q+d+l by omega,show q+l+M.len+d=q+d+l+M.len by omega,
      show q+l+M.len+1+d=q+d+l+M.len+1 by omega,show q+l+M.len+2+d=q+d+l+M.len+2 by omega]
  repeatShift := by
    intro j q l c d J Q C L
    simp only [omegaHigher,lift_append,S.repeatShift j q l c d J Q C L,
      omega_node_shift (by omega : 3≤c) L (by omega : q+l≤q+l+M.len)]
    rw [show q+l+d=q+(l+d) by omega,show q+l+M.len+d=q+(l+d)+M.len by omega,
      show q+l+M.len+1+d=q+(l+d)+M.len+1 by omega,show q+l+M.len+2+d=q+(l+d)+M.len+2 by omega]
  works := by
    intro Φ F
    refine ⟨by simp [Meta.apply,omegaHigher],?_,?_,?_,?_⟩
    · intro j q
      simp [Meta.apply,omegaHigher,F.size,S.size,Nat.add_assoc]
    · intro j q d J Q
      simp only [Meta.apply,omegaHigher,lift_append,F.again j q d J Q,S.baseShift j q Φ.len d J Q,
        omega_node_shift (by omega : 3≤q) (by omega : q≤q+Φ.len)
          (by omega : q+Φ.len≤q+Φ.len+M.len)]
      rw [show q+Φ.len+d=q+d+Φ.len by omega,show q+Φ.len+M.len+d=q+d+Φ.len+M.len by omega,
        show q+Φ.len+M.len+1+d=q+d+Φ.len+M.len+1 by omega,
        show q+Φ.len+M.len+2+d=q+d+Φ.len+M.len+2 by omega]
    · intro T G K
      refine ⟨omega_segment S F K,isNormal_derivFamily (higherFn M Φ G),?_,?_⟩
      · intro x
        let y := derivFamily (higherFn M Φ G) x
        have R := (mem_range_derivFamily (higher_normal S F K)).mp
          (show y∈Set.range (derivFamily (higherFn M Φ G)) from ⟨x,rfl⟩) 0
        change (limit M).on Φ G y=y at R
        change ω^y=y
        exact R ▸ (((limit_sound S).works F).jumps K).eps y
      · intro U z B E P
        exact omega_tape S F K B E P
    · intro T G K x
      let y := derivFamily (higherFn M Φ G) x
      have R := (mem_range_derivFamily (higher_normal S F K)).mp
        (show y∈Set.range (derivFamily (higherFn M Φ G)) from ⟨x,rfl⟩) 0
      change (limit M).on Φ G y=y at R
      change G y=y
      exact R ▸ ((limit_sound S).works F).fixes K y
  fixes := by
    intro Φ T G F K x
    let y := derivFamily (higherFn M Φ G) x
    have R := (mem_range_derivFamily (higher_normal S F K)).mp
      (show y∈Set.range (derivFamily (higherFn M Φ G)) from ⟨x,rfl⟩) 0
    change (limit M).on Φ G y=y at R
    change Φ.on G y=y
    exact R ▸ (limit_sound S).fixes F K y

theorem omega_thin {M : Meta} {n : ℕ} (N : 6≤n) (S : Thin n M) :
    Thin n (omegaHigher M) := by
  intro j q l x X
  rcases List.mem_append.mp X with X|X
  · exact S _ _ _ _ X
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at X
    rcases X with rfl|rfl|rfl <;> exact (RoadRankB.node_len _ _).trans N

/-- A genuine ranked width-six successor of every finite level,
cofinally over all starting ranks. -/
theorem omega_higher_cofinal {M : Meta} {Φ : TailOp} {T : ℕ→Pat} {G : O→O} {n : ℕ}
    (N : 6≤n) (S : Sound M) (W : Thin n M) (F : Works Φ) (V : WideOp n Φ)
    (K : Kernel T G) (B : OpusRankWidthMove.Wide n T) {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧ ∀ k : ℕ,higherFn M Φ G k e=e := by
  obtain ⟨z,⟨P,R,WP⟩,L,E⟩ := below_eps N U
  let J := ((omega_sound S).works F).jumps K
  let e := nextOf ((omegaHigher M).on Φ G) z
  have X := (next_spec J.normal z).1
  obtain ⟨a,H⟩ := X.2
  have P0 : 0<P.length := R.nonempty_eps E
  have Q := J.step R E P0
  have W0 : Width n (P++((omegaHigher M).apply Φ).op T (slot P)) := by
    intro r R0
    rcases List.mem_append.mp R0 with R0|R0
    · exact WP _ R0
    · rcases List.mem_append.mp R0 with R0|R0
      · exact B _ _ R0
      · exact apply_thin (omega_thin N W) V _ _ _ R0
  have EE : ω^e=e := by
    change ω^(nextOf ((omegaHigher M).on Φ G) z)=nextOf ((omegaHigher M).on Φ G) z
    exact H ▸ J.eps a
  refine ⟨e,⟨_,Q,W0⟩,L.trans X.1,EE,?_⟩
  exact (mem_range_derivFamily (higher_normal S F K)).mp X.2

#print axioms omega_sound
#print axioms omega_higher_cofinal

#print axioms omega_tape

#print axioms higher_step
#print axioms higher_thin

#print axioms hclose_tape

end
end LogicUnity.CrossRepo.DotRankWidthUpperHigherLimits
