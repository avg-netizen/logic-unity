import LogicUnity.CrossRepo.DotRankWidthUpperJointKernel
import LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure

namespace LogicUnity.CrossRepo.DotRankWidthUpperLibraryClosure

open Ordinal
open scoped Ordinal
open PointerCover.Stack Script
open DotRankWidthUpperScriptBounds DotRankWidthUpperScalarClosure
open DotRankWidthUpperJointKernel
open RankLinked RoadRankA
open BOPath BOPath.Above BOPath.Above.Product
open Order
open OpusRankWidthMove (Wide WideOp itr mvOp)
noncomputable section

/-- All scalar scripts, plus arbitrarily many applications and least
strict range successors of members of a fixed kernel library. -/
inductive LibraryGenerated (L : List Spec) (u : O) : O → Prop
  | seed {x : O} : x≤u → LibraryGenerated L u x
  | script {s : Script} {ρ : ℕ→O} :
      (∀ i,has i s→LibraryGenerated L u (ρ i)) →
      LibraryGenerated L u (eval ρ s)
  | apply {k : Spec} {x : O} : k∈L → LibraryGenerated L u x →
      LibraryGenerated L u (k.2 x)
  | next {k : Spec} {x : O} : k∈L → LibraryGenerated L u x →
      LibraryGenerated L u (nextOf k.2 x)

theorem next_below_fixed {F : O→O} (N : IsNormal F) {e x : O}
    (E : ω^e=e) (H : F e=e) (X : x<e) : nextOf F x<e := by
  have P : 0<e := (zero_le : 0≤x).trans_lt X
  have L : IsSuccLimit e := E ▸ isSuccLimit_opow_left isSuccLimit_omega0 P.ne'
  have A : x+1<e := by simpa only [Order.succ_eq_add_one] using L.succ_lt X
  have B := N.strictMono A
  rw [H] at B
  exact ((next_spec N x).2 ⟨(lt_add_one x).trans_le N.strictMono.le_apply,_,rfl⟩).trans_lt B

theorem library_generated_lt {L : List Spec} {u x e : O}
    (G : Good L) (U : u<e) (E : ω^e=e) (F : ∀ k∈L,k.2 e=e)
    (P : LibraryGenerated L u x) : x<e := by
  induction P with
  | seed H => exact H.trans_lt U
  | script _ IH => exact script_below_fixed E IH
  | @apply k x K _ IH =>
    exact ((G k K).normal.strictMono IH).trans_eq (F k K)
  | @next k x K _ IH =>
    exact next_below_fixed (G k K).normal E (F k K) IH

/-- No fixed finite library of supported normal kernels, arbitrary
finite script substitutions, and bounded scalar seeds below L6 can
majorize the ranks of all actually ranked stable linked width-six tapes. -/
theorem library_obstruction {L : List Spec} (G : Good L) (W : Fits 6 L)
    {u : O} (U : u<linkedSup 6) :
    ∃ e∈ranks 6, u<e ∧ ∀ x,LibraryGenerated L u x→x<e := by
  obtain ⟨e,M,A,E,F⟩ := joint_fixed_cofinal le_rfl G W U
  exact ⟨e,M,A,fun _ P=>library_generated_lt G A E F P⟩

/-- One parameterized hierarchy (tail transformation and base kernel)
as a potential infinite indexed scalar library. -/
abbrev Scheme := TailOp × Spec

def SoundSchemes (S : List Scheme) :=
  ∀ k∈S, Works k.1 ∧ Kernel k.2.1 k.2.2

def WideSchemes (n : ℕ) (S : List Scheme) :=
  ∀ k∈S, WideOp n k.1 ∧ Wide n k.2.1

def sampled (V : LogicUnity.TrackA.Raw.Pat) (a : O) (k : Scheme) : Spec :=
  ((mvOp k.1 V (itr k.1 a)).op k.2.1,itr k.1 a k.2.2)

theorem sampled_good {S : List Scheme} (G : SoundSchemes S)
    {V : LogicUnity.TrackA.Raw.Pat} {a : O} (B : Tape V a) (E : ω^a=a) :
    Good (S.map (sampled V a)) := by
  intro t T
  obtain ⟨k,K,rfl⟩ := List.mem_map.mp T
  have A := G k K
  exact (A.1.move_eps B E).jumps A.2

theorem sampled_width {S : List Scheme} {n : ℕ}
    (W : WideSchemes n S) {V : LogicUnity.TrackA.Raw.Pat} {a : O} (B : Width n V) :
    Fits n (S.map (sampled V a)) := by
  intro t T
  obtain ⟨k,K,rfl⟩ := List.mem_map.mp T
  exact move_width (W k K).1 (W k K).2 B

/-- A finite collection of entire transfinite iteration hierarchies,
each at all indices below an arbitrary fixed cut b<L_n, has cofinally
many common fixed points below L_n, realized by actual width-n tapes.
The same one sampled represented index dominates the whole cut. -/
theorem bounded_hierarchies_obstruction {S : List Scheme} {n : ℕ}
    (N : 6≤n) (G : SoundSchemes S) (W : WideSchemes n S)
    {b u : O} (B : b<linkedSup n) (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧
      ∀ k∈S, ∀ β≤b, itr k.1 β k.2.2 e=e := by
  obtain ⟨a,A,AB,E⟩ := below_eps N (max_lt B U)
  obtain ⟨V,T,WV⟩ := A
  have AL : a<linkedSup n := lt_linkedSup N ⟨V,T,WV⟩
  obtain ⟨e,M,L,EP,F⟩ := joint_fixed_cofinal N
    (sampled_good G T E) (sampled_width W WV) AL
  refine ⟨e,M,(le_max_right b u).trans_lt (AB.trans L),EP,?_⟩
  intro k K β H
  have C := F (sampled V a k) (List.mem_map_of_mem K)
  have X : β<a := H.trans_lt ((le_max_left b u).trans_lt AB)
  have Z := itr_fixed (G k K).1 (G k K).2 X e
  change itr k.1 a k.2.2 e=e at C
  rwa [C] at Z

/-- Even a transfinite index library is allowed, with arbitrary choices
of indices on each application, provided the index cap is fixed. -/
inductive CappedGenerated (S : List Scheme) (b u : O) : O→Prop
  | seed {x : O} : x≤u → CappedGenerated S b u x
  | script {s : Script} {ρ : ℕ→O} :
      (∀ i,has i s→CappedGenerated S b u (ρ i)) →
      CappedGenerated S b u (eval ρ s)
  | apply {k : Scheme} {β x : O} : k∈S → β≤b → CappedGenerated S b u x →
      CappedGenerated S b u (itr k.1 β k.2.2 x)
  | next {k : Scheme} {β x : O} : k∈S → β≤b → CappedGenerated S b u x →
      CappedGenerated S b u (nextOf (itr k.1 β k.2.2) x)

theorem capped_generated_lt {S : List Scheme} {b u x e : O}
    (G : SoundSchemes S) (U : u<e) (E : ω^e=e)
    (F : ∀ k∈S, ∀ β≤b, itr k.1 β k.2.2 e=e)
    (P : CappedGenerated S b u x) : x<e := by
  induction P with
  | seed H => exact H.trans_lt U
  | script _ IH => exact script_below_fixed E IH
  | @apply k β x K B _ IH =>
    exact ((itr_normal (G k K).1 (G k K).2 β).strictMono IH).trans_eq (F k K β B)
  | @next k β x K B _ IH =>
    exact next_below_fixed (itr_normal (G k K).1 (G k K).2 β) E (F k K β B) IH

theorem capped_library_obstruction {S : List Scheme}
    (G : SoundSchemes S) (W : WideSchemes 6 S)
    {b u : O} (B : b<linkedSup 6) (U : u<linkedSup 6) :
    ∃ e∈ranks 6, u<e ∧ ∀ x,CappedGenerated S b u x→x<e := by
  obtain ⟨e,M,A,E,F⟩ := bounded_hierarchies_obstruction le_rfl G W B U
  exact ⟨e,M,A,fun _ P=>capped_generated_lt G A E F P⟩

#print axioms capped_library_obstruction

#print axioms library_obstruction
#print axioms bounded_hierarchies_obstruction

end
end LogicUnity.CrossRepo.DotRankWidthUpperLibraryClosure
