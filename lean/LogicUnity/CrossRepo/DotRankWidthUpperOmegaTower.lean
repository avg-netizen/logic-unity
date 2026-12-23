import LogicUnity.CrossRepo.DotRankWidthUpperHigherSemantics

namespace LogicUnity.CrossRepo.DotRankWidthUpperOmegaTower
open Ordinal Order
open scoped Ordinal
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product
open RankLinked RoadRankA
open OpusRankWidthMove (Wide WideOp)
open DotRankWidthUpperSelfIndex (O)
open DotRankWidthUpperMetaAlgebra DotRankWidthUpperHigherLimits
open DotRankWidthUpperOrdinalOrder DotRankWidthUpperHigherSemantics
noncomputable section

def block (p s : ℕ) : Pat :=
  [nodeRow p s,nodeRow s (s+1),nodeRow (s+1) (s+2)]

def tower (M : Meta) (n : ℕ) : Meta := (omegaHigher^[n]) M

theorem tower_sound {M : Meta} (S : Sound M) (n : ℕ) : Sound (tower M n) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [tower,Function.iterate_succ_apply']; exact omega_sound IH

theorem tower_thin {n : ℕ} (N : 6≤n) {M : Meta} (S : Thin n M) (k : ℕ) :
    Thin n (tower M k) := by
  induction k with
  | zero => exact S
  | succ k IH => rw [tower,Function.iterate_succ_apply'];exact omega_thin N IH

theorem tower_len (M : Meta) (n : ℕ) : (tower M n).len=M.len+3*n := by
  induction n with
  | zero => simp [tower]
  | succ n IH => rw [tower,Function.iterate_succ_apply'];change (tower M n).len+3=_
                 rw [IH,Nat.mul_succ,Nat.add_assoc]

theorem tower_rows (M : Meta) (n j q l : ℕ) :
    (tower M (n+1)).rows j q l=
      (tower M n).rows j q l++block (q+l) (q+l+M.len+3*n) := by
  rw [tower,Function.iterate_succ_apply']
  change (tower M n).rows j q l ++ block (q+l) (q+l+(tower M n).len)=_
  rw [tower_len]; simp only [Nat.add_assoc]

theorem block_shift {p s : ℕ} (P : 3≤p) (L : p<s) (d : ℕ) :
    liftAt s d (block p s)=block p (s+d) := by
  rw [show block p s=[nodeRow p s]++[nodeRow s (s+1)]++[nodeRow (s+1) (s+2)] by rfl,
    lift_append,lift_append,lift_row (by omega : 3≤s) P le_rfl,
    lift_row (by omega : 3≤s) (by omega : 3≤s) (by omega : s≤s+1),
    lift_row (by omega : 3≤s) (by omega : 3≤s+1) (by omega : s≤s+2)]
  simp only [sh,if_pos L,if_neg (lt_irrefl s),if_neg (show ¬s+1<s by omega)]
  simp only [block,Nat.add_assoc]
  rw [show 1+d=d+1 by omega,show 2+d=d+2 by omega]
  rfl


theorem tower_sequence {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {U : Pat} (P : 0<U.length) (n : ℕ) :
    sequence (U++(M.apply Φ).op T (slot U))
      (block (slot U+(T (slot U)).length+Φ.len) (slot U+(T (slot U)).length+Φ.len+M.len)) n =
      U++((tower M n).apply Φ).op T (slot U) := by
  induction n with
  | zero => simp [sequence_zero,tower]
  | succ n IH =>
    have J := slot_gt P
    have L := S.pos
    rw [sequence_step,IH]
    have V : slot (U++(M.apply Φ).op T (slot U))=slot U+(T (slot U)).length+Φ.len+M.len := by
      simp only [slot_add,TailOp.op,Meta.apply,List.length_append,F.size,S.size];omega
    rw [V,show (block (slot U+(T (slot U)).length+Φ.len) (slot U+(T (slot U)).length+Φ.len+M.len)).length=3 by rfl,
      block_shift (by omega) (by omega)]
    simp only [TailOp.op,Meta.apply,tower_rows,List.append_assoc]

def towerFn (M : Meta) (Φ : TailOp) (G : O→O) (n : ℕ) :=
  (tower M n).on Φ G

theorem tower_normal {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) : IsNormal (towerFn M Φ G n) :=
  (((tower_sound S n).works F).jumps K).normal

theorem tower_fix_step {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (n : ℕ) {x : O}
    (X : x∈Set.range (towerFn M Φ G (n+1))) : towerFn M Φ G n x=x := by
  obtain ⟨y,rfl⟩ := X
  change (tower M n).on Φ G ((tower M (n+1)).on Φ G y)=(tower M (n+1)).on Φ G y
  have E : tower M (n+1)=omegaHigher (tower M n) := by simp only [tower,Function.iterate_succ_apply']
  rw [E]
  let Z := tower M n
  let f := (omegaHigher Z).on Φ G y
  have A : f∈Set.range (derivFamily (higherFn Z Φ G)) := ⟨y,rfl⟩
  have H0 := (mem_range_derivFamily (higher_normal (tower_sound S n) F K)).mp A 0
  change (limit Z).on Φ G f=f at H0
  have B : f∈Set.range (derivFamily (series Z Φ G)) := ⟨f,H0⟩
  exact (mem_range_derivFamily (series_normal (tower_sound S n) F K)).mp B 1

theorem tower_anti {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {n m : ℕ} (L : n≤m) {x : O}
    (X : x∈Set.range (towerFn M Φ G m)) : x∈Set.range (towerFn M Φ G n) := by
  induction m,L using Nat.le_induction with
  | base => exact X
  | succ m _ IH => exact IH ⟨x,tower_fix_step S F K m X⟩

theorem tower_fixed {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {n m : ℕ} (L : n<m) {x : O}
    (X : x∈Set.range (towerFn M Φ G m)) : towerFn M Φ G n x=x :=
  tower_fix_step S F K n (tower_anti S F K (Nat.succ_le_of_lt L) X)

theorem tower_next_mono {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    Monotone fun n=>nextOf (towerFn M Φ G n) z := by
  intro n m L
  have X := (next_spec (tower_normal S F K m) z).1
  exact (next_spec (tower_normal S F K n) z).2 ⟨X.1,tower_anti S F K L X.2⟩

theorem tower_next {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (z : O) :
    nextOf (derivFamily (towerFn M Φ G)) z=⨆ n,nextOf (towerFn M Φ G n) z := by
  have N (n : ℕ) := tower_normal S F K n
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
    have Q := tower_fixed S F K (show i<m by dsimp [m];omega) (next_spec (N m) z).1.2
    exact ((N i).monotone (tower_next_mono S F K z (show n≤m by dsimp [m];omega))).trans
      (Q.le.trans (Ordinal.le_iSup _ m))
  · apply Ordinal.iSup_le
    intro n
    exact (next_spec (N n) z).2 ⟨X.1.1,_,(mem_range_derivFamily N).mp X.1.2 n⟩

/-- Even the operation omegaHigher of closing ALL finite higher
levels can itself be iterated arbitrarily often in one literal
pattern, with four new links and no increase of width. -/
theorem omega_tower_tape {M : Meta} (S : Sound M) {Φ : TailOp} (F : Works Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) {U : Pat} {z : O}
    (B : Tape U z) (E : ω^z=z) (P : 0<U.length) :
    Tape (closeAt (U++(M.apply Φ).op T (slot U))
      (block (slot U+(T (slot U)).length+Φ.len) (slot U+(T (slot U)).length+Φ.len+M.len)))
      (nextOf (derivFamily (towerFn M Φ G)) z) := by
  rw [tower_next S F K,←dyadic_subseq (tower_next_mono S F K z)]
  have R (n : ℕ) : Tape (sequence (U++(M.apply Φ).op T (slot U))
      (block (slot U+(T (slot U)).length+Φ.len) (slot U+(T (slot U)).length+Φ.len+M.len)) n)
      (nextOf (towerFn M Φ G n) z) := by
    rw [tower_sequence S F K P]
    exact (((tower_sound S n).works F).jumps K).step B E P
  exact Tape.close (by simpa only [sequence_step,sequence_zero,Nat.mul_zero,Above.lift_id] using R 1)
    (by simp [block]) (fun m=>R (2^(m+1)))

theorem omega_tower_cofinal {n : ℕ} (N : 6≤n) {M : Meta} (S : Sound M)
    (W : Thin n M) {Φ : TailOp} (F : Works Φ) (V : WideOp n Φ)
    {T : ℕ→Pat} {G : O→O} (K : Kernel T G) (A : Wide n T)
    {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n,u<e ∧ ω^e=e ∧ ∀ k : ℕ,towerFn M Φ G k e=e := by
  obtain ⟨z,⟨P,B,WP⟩,L,E⟩ := below_eps N U
  let e := nextOf (derivFamily (towerFn M Φ G)) z
  have X := (next_spec (isNormal_derivFamily (towerFn M Φ G)) z).1
  have H := (mem_range_derivFamily (tower_normal S F K)).mp X.2
  have H0 : M.on Φ G e=e := H 0
  have EE : ω^e=e := H0 ▸ ((S.works F).jumps K).eps e
  refine ⟨e,⟨_,omega_tower_tape S F K B E (B.nonempty_eps E),?_⟩,L.trans X.1,EE,H⟩
  intro r R
  simp only [closeAt,List.mem_append,List.mem_singleton] at R
  rcases R with ((R|R)|R)|rfl
  · exact WP _ R
  · rcases List.mem_append.mp R with R|R
    · exact A _ _ R
    · exact apply_thin W V _ _ _ R
  · simp only [block,List.mem_cons,List.not_mem_nil,or_false] at R
    rcases R with rfl|rfl|rfl <;> exact (RoadRankB.node_len _ _).trans N
  · exact (RoadRankB.node_len _ _).trans N

#print axioms omega_tower_tape
#print axioms omega_tower_cofinal

end
end LogicUnity.CrossRepo.DotRankWidthUpperOmegaTower
