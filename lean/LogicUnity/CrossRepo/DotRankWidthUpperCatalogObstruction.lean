import LogicUnity.CrossRepo.DotRankWidthUpperGrammarObstruction

namespace LogicUnity.CrossRepo.DotRankWidthUpperCatalogObstruction

open Ordinal Order
open scoped Ordinal
open BOPath BOPath.Above BOPath.Above.Product
open RankLinked RoadRankA
open PointerCover.Stack Script
open DotRankWidthUpperScriptBounds DotRankWidthUpperScalarClosure
open DotRankWidthUpperSelfIndex
open DotRankWidthUpperMetaAlgebra DotRankWidthUpperMetaTower
open DotRankWidthUpperOrdinalOrder
open DotRankWidthUpperLibraryClosure
open DotRankWidthUpperJointKernel hiding O
open OpusRankWidthMove (Wide WideOp itr)
noncomputable section

def CatalogSound (L : List Meta) := ∀ m∈L,Sound m
def CatalogSem (L : List Meta) := ∀ m∈L,SemanticMeta m
def CatalogThin (n : ℕ) (L : List Meta) := ∀ m∈L,Thin n m

def combined : List Meta→Meta
  | [] => feedback
  | m::L => compose m (combined L)

theorem combined_sound {L : List Meta} (S : CatalogSound L) : Sound (combined L) := by
  induction L with
  | nil => exact feedback_sound
  | cons m L IH => exact compose_sound (S m (by simp)) (IH (fun t T=>S t (by simp [T])))

theorem combined_sem {L : List Meta} (S : CatalogSem L) :
    SemanticMeta (combined L) := by
  induction L with
  | nil => exact feedback_sem
  | cons m L IH => exact compose_sem (S m (by simp)) (IH (fun t T=>S t (by simp [T])))

theorem combined_thin {n : ℕ} (N : 6≤n) {L : List Meta} (S : CatalogThin n L) :
    Thin n (combined L) := by
  induction L with
  | nil => exact feedback_thin N
  | cons m L IH => exact compose_thin (S m (by simp)) (IH (fun t T=>S t (by simp [T])))

theorem left_dom {M N : Meta} (A : SemanticMeta M) (B : SemanticMeta N) :
    MetaDom M (compose M N) := by
  intro Φ S
  rw [compose_apply]
  exact B.above (A.preserve S)

theorem right_dom {M N : Meta} (A : SemanticMeta M) (B : SemanticMeta N) :
    MetaDom N (compose M N) := by
  intro Φ S
  rw [compose_apply]
  exact B.compare S (A.preserve S) (A.above S)

theorem combined_atom {L : List Meta} (S : CatalogSem L) {m : Meta} (K : m∈L) :
    MetaDom m (combined L) := by
  induction L with
  | nil => simp at K
  | cons t L IH =>
    have A := S t (by simp)
    have B : CatalogSem L := fun x X=>S x (by simp [X])
    rcases List.mem_cons.mp K with E|R
    · subst m
      change MetaDom t (compose t (combined L))
      exact left_dom A (combined_sem B)
    · change MetaDom m (compose t (combined L))
      exact meta_dom_trans (IH B R) (right_dom A (combined_sem B))

theorem combined_feedback {L : List Meta} (S : CatalogSem L) :
    MetaDom feedback (combined L) := by
  induction L with
  | nil => exact fun T=>dom_refl _
  | cons t L IH =>
    have B : CatalogSem L := fun x X=>S x (by simp [X])
    change MetaDom feedback (compose t (combined L))
    exact meta_dom_trans (IH B) (right_dom (S t (by simp)) (combined_sem B))

theorem tower_sem_gen {M : Meta} (S : SemanticMeta M) (n : ℕ) :
    SemanticMeta (DotRankWidthUpperMetaTower.tower M n) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [DotRankWidthUpperMetaTower.tower,Function.iterate_succ_apply']; exact limit_sem IH

theorem tower_succ (M : Meta) (n : ℕ) : DotRankWidthUpperMetaTower.tower M (n+1)=limit (DotRankWidthUpperMetaTower.tower M n) := by
  simp only [DotRankWidthUpperMetaTower.tower,Function.iterate_succ_apply']

theorem tower_dom {M : Meta} (S : SemanticMeta M) {i j : ℕ} (L : i≤j) :
    MetaDom (DotRankWidthUpperMetaTower.tower M i) (DotRankWidthUpperMetaTower.tower M j) := by
  induction j,L using Nat.le_induction with
  | base => exact fun S=>dom_refl _
  | succ j _ IH =>
    rw [tower_succ]
    exact meta_dom_trans IH (limit_dominates (tower_sem_gen S j))

/-- Arbitrary finite heterogeneous programs from a finite user-chosen
catalogue of higher-order primitives; feedback and diagonal may
always be used as well. There is no nesting or length bound. -/
inductive FlexProgram (L : List Meta) where
  | atom (m : Meta) (mem : m∈L)
  | feedback
  | diagonal
  | seq : FlexProgram L→FlexProgram L→FlexProgram L
  | omega : FlexProgram L→FlexProgram L

def FlexProgram.compile {L : List Meta} : FlexProgram L→Meta
  | .atom m _ => m
  | .feedback => DotRankWidthUpperMetaAlgebra.feedback
  | .diagonal => DotRankWidthUpperMetaAlgebra.diagonal
  | .seq p q => compose p.compile q.compile
  | .omega p => limit p.compile

theorem flex_sound {L : List Meta} (S : CatalogSound L) (p : FlexProgram L) :
    Sound p.compile := by
  induction p with
  | atom m M => exact S m M
  | feedback => exact feedback_sound
  | diagonal => exact diagonal_sound
  | seq p q IH JH => exact compose_sound IH JH
  | omega p IH => exact limit_sound IH

theorem flex_sem {L : List Meta} (S : CatalogSem L) (p : FlexProgram L) :
    SemanticMeta p.compile := by
  induction p with
  | atom m M => exact S m M
  | feedback => exact feedback_sem
  | diagonal => exact diag_meta_sem
  | seq p q IH JH => exact compose_sem IH JH
  | omega p IH => exact limit_sem IH

theorem flex_canonical {L : List Meta} (S : CatalogSem L) (p : FlexProgram L) :
    ∃ n,MetaDom p.compile (DotRankWidthUpperMetaTower.tower (combined L) n) := by
  let B := combined_sem S
  induction p with
  | atom m M => exact ⟨0,combined_atom S M⟩
  | feedback => exact ⟨0,combined_feedback S⟩
  | diagonal =>
    have D : MetaDom diagonal feedback := by
      intro Φ T
      rw [diagonal_apply,feedback_apply]
      exact diag_below_feedback T
    exact ⟨0,meta_dom_trans D (combined_feedback S)⟩
  | seq p q IH JH =>
    obtain ⟨i,I⟩ := IH
    obtain ⟨j,J⟩ := JH
    let n := max i j
    have A : MetaDom p.compile (DotRankWidthUpperMetaTower.tower (combined L) n) :=
      meta_dom_trans I (tower_dom B (le_max_left i j))
    have C : MetaDom q.compile (DotRankWidthUpperMetaTower.tower (combined L) n) :=
      meta_dom_trans J (tower_dom B (le_max_right i j))
    refine ⟨n+1,?_⟩
    intro Φ T
    change Dom ((compose p.compile q.compile).apply Φ) ((DotRankWidthUpperMetaTower.tower (combined L) (n+1)).apply Φ)
    rw [compose_apply]
    apply dom_trans (C ((flex_sem S p).preserve T))
    apply dom_trans ((tower_sem_gen B n).compare ((flex_sem S p).preserve T)
      ((tower_sem_gen B n).preserve T) (A T))
    have E : Dom (((DotRankWidthUpperMetaTower.tower (combined L) n).apply^[2]) Φ) ((limit (DotRankWidthUpperMetaTower.tower (combined L) n)).apply Φ) :=
      limit_dominates_iter (tower_sem_gen B n) T 2
    rw [tower_succ]
    intro G K
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using E K
  | omega p IH =>
    obtain ⟨n,N⟩ := IH
    refine ⟨n+1,?_⟩
    change MetaDom (limit p.compile) (DotRankWidthUpperMetaTower.tower (combined L) (n+1))
    rw [tower_succ]
    exact meta_limit_order (flex_sem S p) (tower_sem_gen B n) N

def SemanticSchemes (S : List Scheme) := ∀ k∈S,Sem k.1

def megaSpec (M : Meta) (k : Scheme) : Spec :=
  (((superLimit M).apply k.1).op k.2.1,(superLimit M).on k.1 k.2.2)

theorem mega_good {M : Meta} (A : Sound M) {S : List Scheme} (G : SoundSchemes S) :
    Good (S.map (megaSpec M)) := by
  intro t T
  obtain ⟨k,K,rfl⟩ := List.mem_map.mp T
  exact (((super_sound A).works (G k K).1).jumps (G k K).2)

theorem mega_width {M : Meta} {n : ℕ} (N : 6≤n) (A : Thin n M)
    {S : List Scheme} (W : WideSchemes n S) : Fits n (S.map (megaSpec M)) := by
  intro t T
  obtain ⟨k,K,rfl⟩ := List.mem_map.mp T
  intro j r R
  rcases List.mem_append.mp R with R|R
  · exact (W k K).2 _ _ R
  · exact apply_thin (super_thin N A) (W k K).1 _ _ _ R

/-- A single attained e works for the entire unbounded language
generated by ANY finite catalogue of repeatable semantic Meta
primitives and ANY finite collection of supported initial schemes. -/
theorem catalog_cofinal {L : List Meta} (A : CatalogSound L) (B : CatalogSem L)
    {S : List Scheme} (G : SoundSchemes S) (H : SemanticSchemes S)
    {n : ℕ} (N : 6≤n) (W : CatalogThin n L) (V : WideSchemes n S)
    {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧
      ∀ k∈S,∀ p : FlexProgram L,(p.compile.apply k.1).on k.2.2 e=e := by
  let M := combined L
  have MA := combined_sound A
  have MW := combined_thin N W
  obtain ⟨e,R,E,P,F⟩ := joint_fixed_cofinal N (mega_good MA G) (mega_width N MW V) U
  refine ⟨e,R,E,P,?_⟩
  intro k K p
  have X : ((superLimit M).on k.1 k.2.2) e=e := F (megaSpec M k) (List.mem_map_of_mem K)
  have X0 : e∈Set.range (derivFamily (towerFn M k.1 k.2.2)) := ⟨e,X⟩
  have Y := (mem_range_derivFamily (tower_normal MA (G k K).1 (G k K).2)).mp X0
  obtain ⟨i,I⟩ := flex_canonical B p
  have Z := I (H k K) (show BaseOK k.2.2 from ⟨(G k K).2.normal,(G k K).2.eps⟩) e
  change (p.compile.apply k.1).on k.2.2 e≤towerFn M k.1 k.2.2 i e at Z
  have A0 := (((flex_sem B p).preserve (H k K)).normal
    (show BaseOK k.2.2 from ⟨(G k K).2.normal,(G k K).2.eps⟩)).1
  exact le_antisymm (Z.trans_eq (Y i)) A0.strictMono.le_apply

theorem catalog_selfpoints {L : List Meta} (A : CatalogSound L) (B : CatalogSem L)
    {S : List Scheme} (G : SoundSchemes S) (H : SemanticSchemes S)
    {n : ℕ} (N : 6≤n) (W : CatalogThin n L) (V : WideSchemes n S)
    {u : O} (U : u<linkedSup n) :
    ∃ e∈ranks n, u<e ∧ ω^e=e ∧ ∀ k∈S,∀ p : FlexProgram L,
      SelfPoint (p.compile.apply k.1) k.2.2 e := by
  obtain ⟨e,M,L0,E,F⟩ := catalog_cofinal A B G H N W V U
  refine ⟨e,M,L0,E,fun k K p=>?_⟩
  have Q := F k K (.seq p .feedback)
  change selfEnum (p.compile.apply k.1) k.2.2 e=e at Q
  have X : e∈Set.range (selfEnum (p.compile.apply k.1) k.2.2) := ⟨e,Q⟩
  rwa [self_range ((flex_sound A p).works (G k K).1) (G k K).2] at X

inductive CatalogGenerated (L : List Meta) (S : List Scheme) (u : O) : O→Prop
  | seed {x : O} : x≤u → CatalogGenerated L S u x
  | script {s : Script} {ρ : ℕ→O} :
      (∀ i,has i s→CatalogGenerated L S u (ρ i)) →
      CatalogGenerated L S u (eval ρ s)
  | apply {k : Scheme} {β x : O} (p : FlexProgram L) : k∈S →
      CatalogGenerated L S u β → CatalogGenerated L S u x →
      CatalogGenerated L S u (itr (p.compile.apply k.1) β k.2.2 x)
  | next {k : Scheme} {β x : O} (p : FlexProgram L) : k∈S →
      CatalogGenerated L S u β → CatalogGenerated L S u x →
      CatalogGenerated L S u (nextOf (itr (p.compile.apply k.1) β k.2.2) x)

theorem catalog_generated_lt {L : List Meta} (A : CatalogSound L) {S : List Scheme}
    (G : SoundSchemes S) {u x e : O} (U : u<e) (EP : ω^e=e)
    (F : ∀ k∈S,∀ p : FlexProgram L,SelfPoint (p.compile.apply k.1) k.2.2 e)
    (X : CatalogGenerated L S u x) : x<e := by
  induction X with
  | seed H => exact H.trans_lt U
  | script _ IH => exact script_below_fixed EP IH
  | @apply k β x p K _ _ B X =>
    have GW := (flex_sound A p).works (G k K).1
    have R : itr (p.compile.apply k.1) β k.2.2 e=e :=
      (mem_itr GW (G k K).2 (F k K p).1.ne').mp (F k K p).2 β B 1
    exact ((itr_normal GW (G k K).2 β).strictMono X).trans_eq R
  | @next k β x p K _ _ B X =>
    have GW := (flex_sound A p).works (G k K).1
    have R : itr (p.compile.apply k.1) β k.2.2 e=e :=
      (mem_itr GW (G k K).2 (F k K p).1.ne').mp (F k K p).2 β B 1
    exact next_below_fixed (itr_normal GW (G k K).2 β) EP R X

/-- A broad impossibility theorem: no finite choice of semantic
repeatable higher-order primitives and supported base schemes, even
after closure under the ENTIRE finite composition/omega grammar and
uncapped dynamically selected scalar indices, can majorize the
ranked width-six linked fragment from bounded seeds. -/
theorem catalog_obstruction {L : List Meta} (A : CatalogSound L) (B : CatalogSem L)
    (W : CatalogThin 6 L) {S : List Scheme} (G : SoundSchemes S)
    (H : SemanticSchemes S) (V : WideSchemes 6 S) {u : O} (U : u<linkedSup 6) :
    ∃ e∈ranks 6, u<e ∧ ∀ x,CatalogGenerated L S u x→x<e := by
  obtain ⟨e,M,L0,EP,F⟩ := catalog_selfpoints A B G H le_rfl W V U
  exact ⟨e,M,L0,fun _ X=>catalog_generated_lt A G L0 EP F X⟩

#print axioms flex_canonical
#print axioms catalog_cofinal
#print axioms catalog_obstruction

end
end LogicUnity.CrossRepo.DotRankWidthUpperCatalogObstruction
