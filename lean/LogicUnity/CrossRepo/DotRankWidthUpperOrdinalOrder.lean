import LogicUnity.CrossRepo.DotRankWidthUpperMetaAlgebra

namespace LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder

open Ordinal Order
open scoped Ordinal
open BOPath BOPath.Above BOPath.Above.Product
open RoadRankA RankLinked
open OpusRankWidthMove (itr itr_zero itr_pos)
open DotRankWidthUpperSelfIndex
open TransfiniteVeblenCodeSem hiding O
noncomputable section

theorem normal_range_order {f g : O→O} (F : IsNormal f) (G : IsNormal g)
    (H : Set.range g⊆Set.range f) : f≤g := by
  rw [←enumOrd_range F.strictMono,←enumOrd_range G.strictMono]
  exact enumOrd_le_of_subset G.strictMono.not_bddAbove_range_of_wellFoundedLT H

theorem family_order {ι : Type*} [Small.{0} ι] {f g : ι→O→O}
    (F : ∀ i,IsNormal (f i)) (G : ∀ i,IsNormal (g i)) (H : ∀ i,f i≤g i) :
    derivFamily f≤derivFamily g := by
  apply normal_range_order (isNormal_derivFamily _) (isNormal_derivFamily _)
  intro x X
  apply (mem_range_derivFamily F).mpr
  intro i
  exact le_antisymm ((H i x).trans_eq ((mem_range_derivFamily G).mp X i))
    (F i).strictMono.le_apply

/-- Wilken-style transfinite sections and their diagonals are monotone
under pointwise growth of the underlying normal enumerator. -/
theorem section_order (p : O) :
    ∀ a (f g : O→O), IsNormal f → IsNormal g → 0<f 0 → 0<g 0 →
      f≤g → Sec p f a≤Sec p g a := by
  induction p using WellFoundedLT.induction with
  | ind p IH =>
    intro a
    induction a using WellFoundedLT.induction with
    | ind a JH =>
      intro f g F G FP GP H
      by_cases A : a=0
      · subst a; simpa only [sec_zero_coef] using H
      rw [sec_of_ne p f A,sec_of_ne p g A]
      apply family_order
        (fam_normal (fun q _ _=>diag_normal q) F FP a)
        (fam_normal (fun q _ _=>diag_normal q) G GP a)
      rintro ⟨b,_|q⟩
      · exact JH b.1 b.2 f g F G FP GP H
      · intro z
        exact IH q.1 q.2 z (Sec p f b.1) (Sec p g b.1)
          (sec_normal p F FP _) (sec_normal p G GP _)
          (sec_pos p F FP _) (sec_pos p G GP _)
          (JH b.1 b.2 f g F G FP GP H) 0

theorem large_order {f g : O→O} (F : IsNormal f) (G : IsNormal g)
    (FE : EpsilonRange f) (GE : EpsilonRange g) (H : f≤g) :
    largeOn f≤largeOn g := by
  apply normal_range_order (isNormal_deriv _) (isNormal_deriv _)
  intro x X
  change x∈Set.range (largeOn g) at X
  change x∈Set.range (largeOn f)
  rw [large_mem G GE] at X
  rw [large_mem F FE]
  refine ⟨le_antisymm ((H x).trans_eq X.1) F.strictMono.le_apply,?_⟩
  intro q Q
  have N := diag_normal q F (FE.pos 0)
  have A : Diag q f x≤Diag q g x :=
    section_order q x f g F G (FE.pos 0) (GE.pos 0) H 0
  exact le_antisymm (A.trans_eq (X.2 q Q)) N.strictMono.le_apply

def BaseOK (G : O→O) := IsNormal G ∧ EpsilonRange G

/-- Semantic support alone; no literal representation premise. -/
structure Sem (Φ : TailOp) : Prop where
  normal : ∀ {G}, BaseOK G → BaseOK (Φ.on G)
  fixes : ∀ {G}, BaseOK G → ∀ x,G (Φ.on G x)=Φ.on G x
  mono : ∀ {G H}, BaseOK G → BaseOK H → G≤H → Φ.on G≤Φ.on H

def Dom (Φ Ψ : TailOp) : Prop := ∀ {G}, BaseOK G → Φ.on G≤Ψ.on G

theorem large_sem : Sem large where
  normal := by
    intro G K
    refine ⟨isNormal_deriv _,?_⟩
    intro x
    have E := (large_mem K.1 K.2).mp ⟨x,rfl⟩
    change ω^(largeOn G x)=largeOn G x
    exact E.1 ▸ K.2 (largeOn G x)
  fixes := by
    intro G K x
    exact ((large_mem K.1 K.2).mp ⟨x,rfl⟩).1
  mono := by
    intro G H K L C
    exact large_order K.1 L.1 K.2 L.2 C

theorem repeat_base {A : (O→O)→O→O} (H : ∀ {G},BaseOK G→BaseOK (A G))
    {G : O→O} (K : BaseOK G) (n : ℕ) : BaseOK (A^[n] G) := by
  induction n with
  | zero => exact K
  | succ n IH => rw [Function.iterate_succ_apply']; exact H IH

theorem repeat_compare {A B : (O→O)→O→O}
    (GA : ∀ {G},BaseOK G→BaseOK (A G)) (GB : ∀ {G},BaseOK G→BaseOK (B G))
    (H : ∀ {G H},BaseOK G→BaseOK H→G≤H→A G≤B H)
    {G J : O→O} (G0 : BaseOK G) (J0 : BaseOK J) (L : G≤J) (n : ℕ) :
    A^[n] G≤B^[n] J := by
  induction n with
  | zero => exact L
  | succ n IH =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact H (repeat_base GA G0 _) (repeat_base GB J0 _) IH

theorem itr_sem_normal {Φ : TailOp} (S : Sem Φ) (a : O) :
    ∀ {G}, BaseOK G → BaseOK (itr Φ a G) := by
  induction a using WellFoundedLT.induction with
  | ind a IH =>
    intro G K
    by_cases Z : a=0
    · subst a; rw [itr_zero];exact S.normal K
    rw [itr_pos Z]
    have N : ∀ p : Set.Iio a × ℕ, BaseOK ((itr Φ p.1.1)^[p.2] G) :=
      fun p=>repeat_base (IH p.1.1 p.1.2) K p.2
    refine ⟨isNormal_derivFamily _,?_⟩
    intro x
    let f := fun p : Set.Iio a × ℕ => (itr Φ p.1.1)^[p.2] G
    have M : derivFamily f x∈Set.range (derivFamily f) := ⟨x,rfl⟩
    have E := (mem_range_derivFamily (fun p=>(N p).1)).mp M (⟨0,pos_iff_ne_zero.mpr Z⟩,0)
    change G (derivFamily f x)=derivFamily f x at E
    exact E ▸ K.2 (derivFamily f x)

theorem itr_sem_mem {Φ : TailOp} (S : Sem Φ) {G : O→O} (K : BaseOK G)
    {a z : O} (A : a≠0) :
    z∈Set.range (itr Φ a G) ↔ ∀ b<a,∀ n : ℕ,(itr Φ b)^[n] G z=z := by
  rw [itr_pos A]
  have H : ∀ p : Set.Iio a × ℕ,IsNormal ((itr Φ p.1.1)^[p.2] G) :=
    fun p=>(repeat_base (itr_sem_normal S p.1.1) K p.2).1
  rw [mem_range_derivFamily H]
  constructor
  · intro R b B n; exact R (⟨b,B⟩,n)
  · intro R p; exact R p.1.1 p.1.2 p.2

theorem itr_sem_fixes {Φ : TailOp} (S : Sem Φ) {G : O→O} (K : BaseOK G)
    (a x : O) : G (itr Φ a G x)=itr Φ a G x := by
  by_cases A : a=0
  · subst a; rw [itr_zero];exact S.fixes K x
  · exact (itr_sem_mem S K A).mp ⟨x,rfl⟩ 0 (pos_iff_ne_zero.mpr A) 0

/-- Transfinite hierarchies preserve domination, even though an
arbitrary intermediate index may not have a known literal code. -/
theorem itr_sem_order {Φ Ψ : TailOp} (S : Sem Φ) (T : Sem Ψ) (D : Dom Φ Ψ)
    (a : O) : ∀ {G H}, BaseOK G → BaseOK H → G ≤ H → itr Φ a G ≤ itr Ψ a H := by
  induction a using WellFoundedLT.induction with
  | ind a IH =>
    intro G H G0 H0 L
    by_cases Z : a=0
    · subst a; rw [itr_zero,itr_zero]; exact (D G0).trans (T.mono G0 H0 L)
    rw [itr_pos Z,itr_pos Z]
    apply family_order
    · intro p; exact (repeat_base (itr_sem_normal S p.1.1) G0 p.2).1
    · intro p; exact (repeat_base (itr_sem_normal T p.1.1) H0 p.2).1
    · intro p
      exact repeat_compare (itr_sem_normal S p.1.1) (itr_sem_normal T p.1.1)
        (IH p.1.1 p.1.2) G0 H0 L p.2

def ix (Φ : TailOp) (G : O→O) (a : O) : O := nextOf (itr Φ a G) 0

theorem ix_strict {Φ : TailOp} (S : Sem Φ) {G : O→O} (K : BaseOK G) :
    StrictMono (ix Φ G) := by
  intro a b H
  apply RoadRankC.next_lt (itr_sem_normal S a K).1 (itr_sem_normal S a K).2
    (itr_sem_normal S b K).1 _ 0
  intro x
  exact (itr_sem_mem S K (ne_of_gt ((zero_le : 0≤a).trans_lt H))).mp ⟨x,rfl⟩ a H 1

theorem ix_normal {Φ : TailOp} (S : Sem Φ) {G : O→O} (K : BaseOK G) :
    IsNormal (ix Φ G) := by
  refine isNormal_iff.2 ⟨ix_strict S K,?_⟩
  intro a A z H
  let b := fun i : Set.Iio a=>ix Φ G i
  have N : Nonempty (Set.Iio a) := ⟨⟨0,A.bot_lt⟩⟩
  have BD : BddAbove (Set.range b) := ⟨z,by rintro _ ⟨i,rfl⟩;exact H i i.2⟩
  have P : 0<⨆ i,b i := (next_spec (itr_sem_normal S 0 K).1 0).1.1.trans_le
    (Ordinal.le_iSup b ⟨0,A.bot_lt⟩)
  have X : (⨆ i,b i)∈Set.range (itr Φ a G) := by
    apply (itr_sem_mem S K A.bot_lt.ne').mpr
    intro β B n
    have F := (repeat_base (itr_sem_normal S β) K n).1
    refine le_antisymm ?_ F.strictMono.le_apply
    rw [F.map_iSup BD]
    apply Ordinal.iSup_le
    intro i
    let j : Set.Iio a := ⟨max i.val (β+1),max_lt i.2 (by simpa [Order.succ_eq_add_one] using A.succ_lt B)⟩
    have L : β<j.val := (lt_add_one β).trans_le (le_max_right _ _)
    have R : b j∈Set.range (itr Φ j.val G) := (next_spec (itr_sem_normal S j.val K).1 0).1.2
    have Q := (itr_sem_mem S K (ne_of_gt ((zero_le : 0≤β).trans_lt L))).mp R β L n
    exact ((F.monotone ((ix_strict S K).monotone (show i.val≤j.val from le_max_left _ _))).trans
      (Q.le.trans (Ordinal.le_iSup b j)))
  exact ((next_spec (itr_sem_normal S a K).1 0).2 ⟨P,X⟩).trans
    (Ordinal.iSup_le fun i=>H i i.2)

theorem ix_initial {Φ : TailOp} (S : Sem Φ) {G : O→O} (K : BaseOK G) (a : O) :
    ix Φ G a=itr Φ a G 0 := by
  apply next_first (itr_sem_normal S a K).1
  exact (itr_sem_normal S a K).2.pos 0

theorem point_iff_ix {Φ : TailOp} (S : Sem Φ) {G : O→O} (K : BaseOK G) (e : O) :
    SelfPoint Φ G e ↔ ix Φ G e=e := by
  constructor
  · intro P
    exact le_antisymm ((next_spec (itr_sem_normal S e K).1 0).2 P) (ix_strict S K).le_apply
  · intro H
    have P := (next_spec (itr_sem_normal S e K).1 0).1
    change 0 < ix Φ G e ∧ ix Φ G e∈Set.range (itr Φ e G) at P
    rwa [H] at P

theorem self_sem_enum {Φ : TailOp} (S : Sem Φ) {G : O→O} (K : BaseOK G) :
    selfEnum Φ G=deriv (ix Φ G) := by
  unfold selfEnum
  rw [deriv_eq_enumOrd (ix_normal S K)]
  congr 1
  exact Set.ext (point_iff_ix S K)

theorem self_sem_range {Φ : TailOp} (S : Sem Φ) {G : O→O} (K : BaseOK G) :
    Set.range (selfEnum Φ G)={e | SelfPoint Φ G e} := by
  rw [self_sem_enum S K]
  ext e
  rw [mem_range_deriv (ix_normal S K)]
  exact (point_iff_ix S K e).symm

theorem self_sem_compare {Φ Ψ : TailOp} (S : Sem Φ) (T : Sem Ψ) (D : Dom Φ Ψ)
    {G H} (K : BaseOK G) (L : BaseOK H) (C : G≤H) :
    selfEnum Φ G≤selfEnum Ψ H := by
  apply normal_range_order
    (by rw [self_sem_enum S K];exact isNormal_deriv _)
    (by rw [self_sem_enum T L];exact isNormal_deriv _)
  rw [self_sem_range S K,self_sem_range T L]
  intro e E
  have P := (point_iff_ix T L e).mp E
  apply (point_iff_ix S K e).mpr
  refine le_antisymm ?_ (ix_strict S K).le_apply
  calc
    ix Φ G e = itr Φ e G 0 := ix_initial S K e
    _ ≤ itr Ψ e H 0 := itr_sem_order S T D e K L C 0
    _ = ix Ψ H e := (ix_initial T L e).symm
    _ = e := P

theorem self_sem {Φ : TailOp} (S : Sem Φ) : Sem (selfOp Φ) where
  normal := by
    intro G K
    change BaseOK (selfEnum Φ G)
    refine ⟨by rw [self_sem_enum S K];exact isNormal_deriv _,?_⟩
    intro x
    have R : selfEnum Φ G x∈Set.range (selfEnum Φ G) := ⟨x,rfl⟩
    rw [self_sem_range S K] at R
    obtain ⟨a,A⟩ := R.2
    exact A ▸ (itr_sem_normal S (selfEnum Φ G x) K).2 a
  fixes := by
    intro G K x
    change G (selfEnum Φ G x)=selfEnum Φ G x
    have R : selfEnum Φ G x∈Set.range (selfEnum Φ G) := ⟨x,rfl⟩
    rw [self_sem_range S K] at R
    obtain ⟨a,A⟩ := R.2
    exact A ▸ itr_sem_fixes S K (selfEnum Φ G x) a
  mono := by intro G H K L C;exact self_sem_compare S S (fun _ _=>le_rfl) K L C

theorem diag_sem_compare {Φ Ψ : TailOp} (S : Sem Φ) (T : Sem Ψ) (D : Dom Φ Ψ)
    {G H} (K : BaseOK G) (L : BaseOK H) (C : G≤H) :
    Φ.diag.on G≤Ψ.diag.on H := by
  change derivFamily (fun n : ℕ=>Φ.on^[n] G)≤derivFamily (fun n : ℕ=>Ψ.on^[n] H)
  exact family_order (fun n=>(repeat_base S.normal K n).1)
    (fun n=>(repeat_base T.normal L n).1)
    (repeat_compare S.normal T.normal (fun K L H=>(D K).trans (T.mono K L H)) K L C)

theorem diag_sem {Φ : TailOp} (S : Sem Φ) : Sem Φ.diag where
  normal := by
    intro G K
    change BaseOK (derivFamily (fun n : ℕ=>Φ.on^[n] G))
    refine ⟨isNormal_derivFamily _,?_⟩
    intro x
    let f := fun n : ℕ=>Φ.on^[n] G
    have E := (mem_range_derivFamily (fun n=>(repeat_base S.normal K n).1)).mp
      (show derivFamily f x∈Set.range (derivFamily f) from ⟨x,rfl⟩) 0
    change G (derivFamily f x)=derivFamily f x at E
    exact E ▸ K.2 (derivFamily f x)
  fixes := by
    intro G K x
    exact (mem_range_derivFamily (fun n=>(repeat_base S.normal K n).1)).mp
      (show Φ.diag.on G x∈Set.range (derivFamily (fun n : ℕ=>Φ.on^[n] G)) from ⟨x,rfl⟩) 0
  mono := by intro G H K L C;exact diag_sem_compare S S (fun _ _=>le_rfl) K L C

/-- The feedback derivative dominates the ordinary finite diagonal at
every supported or merely semantically admissible base. -/
theorem diag_below_feedback {Φ : TailOp} (S : Sem Φ) : Dom Φ.diag (selfOp Φ) := by
  intro G K
  apply normal_range_order ((diag_sem S).normal K).1 ((self_sem S).normal K).1
  change Set.range (selfEnum Φ G)⊆Set.range (derivFamily (fun n : ℕ=>Φ.on^[n] G))
  rw [self_sem_range S K]
  intro e E
  apply (mem_range_derivFamily (fun n=>(repeat_base S.normal K n).1)).mpr
  intro n
  have H := (itr_sem_mem S K E.1.ne').mp E.2 0 E.1 n
  simpa only [itr_zero] using H

open DotRankWidthUpperMetaAlgebra

/-- Meta-level monotonicity, including the inflationary pointwise
order from the old tail transformation to the new transformation. -/
structure SemanticMeta (M : Meta) : Prop where
  preserve : ∀ {Φ}, Sem Φ→Sem (M.apply Φ)
  compare : ∀ {Φ Ψ}, Sem Φ→Sem Ψ→Dom Φ Ψ→Dom (M.apply Φ) (M.apply Ψ)
  above : ∀ {Φ}, Sem Φ→Dom Φ (M.apply Φ)

theorem dom_refl (Φ : TailOp) : Dom Φ Φ := fun _ _=>le_rfl
theorem dom_trans {Φ Ψ Ξ : TailOp} (A : Dom Φ Ψ) (B : Dom Ψ Ξ) : Dom Φ Ξ :=
  fun K=>(A K).trans (B K)

theorem feedback_sem : SemanticMeta feedback where
  preserve := by intro Φ S;rw [feedback_apply];exact self_sem S
  compare := by
    intro Φ Ψ S T D G K
    rw [feedback_apply,feedback_apply]
    exact self_sem_compare S T D K K le_rfl
  above := by
    intro Φ S G K x
    rw [feedback_apply]
    change Φ.on G x≤selfEnum Φ G x
    have R : selfEnum Φ G x∈Set.range (selfEnum Φ G) := ⟨x,rfl⟩
    rw [self_sem_range S K] at R
    have E : Φ.on G (selfEnum Φ G x)=selfEnum Φ G x := by
      simpa only [itr_zero,Function.iterate_one] using
        (itr_sem_mem S K R.1.ne').mp R.2 0 R.1 1
    have N := ((self_sem S).normal K).1
    exact (((S.normal K).1.monotone (N.strictMono.le_apply)):Φ.on G x≤Φ.on G (selfEnum Φ G x)).trans_eq E

theorem diag_meta_sem : SemanticMeta diagonal where
  preserve := by intro Φ S;rw [diagonal_apply];exact diag_sem S
  compare := by
    intro Φ Ψ S T D G K
    rw [diagonal_apply,diagonal_apply]
    exact diag_sem_compare S T D K K le_rfl
  above := by
    intro Φ S G K x
    rw [diagonal_apply]
    have E := (mem_range_derivFamily (fun n=>(repeat_base S.normal K n).1)).mp
      (show Φ.diag.on G x∈Set.range (derivFamily (fun n : ℕ=>Φ.on^[n] G)) from ⟨x,rfl⟩) 1
    exact (((S.normal K).1.monotone ((diag_sem S).normal K).1.strictMono.le_apply)).trans_eq E

theorem compose_sem {M N : Meta} (A : SemanticMeta M) (B : SemanticMeta N) :
    SemanticMeta (compose M N) where
  preserve := by intro Φ S;rw [compose_apply];exact B.preserve (A.preserve S)
  compare := by
    intro Φ Ψ S T D
    rw [compose_apply,compose_apply]
    exact B.compare (A.preserve S) (A.preserve T) (A.compare S T D)
  above := by
    intro Φ S
    rw [compose_apply]
    exact dom_trans (A.above S) (B.above (A.preserve S))

theorem sem_series {M : Meta} (A : SemanticMeta M) {Φ : TailOp} (S : Sem Φ) (n : ℕ) :
    Sem ((M.apply^[n]) Φ) := by
  induction n with
  | zero => exact S
  | succ n IH => rw [Function.iterate_succ_apply'];exact A.preserve IH

theorem sem_series_dom {M : Meta} (A : SemanticMeta M) {Φ Ψ : TailOp}
    (S : Sem Φ) (T : Sem Ψ) (D : Dom Φ Ψ) (n : ℕ) :
    Dom ((M.apply^[n]) Φ) ((M.apply^[n]) Ψ) := by
  induction n with
  | zero => exact D
  | succ n IH =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact A.compare (sem_series A S n) (sem_series A T n) IH

theorem limit_sem {M : Meta} (A : SemanticMeta M) : SemanticMeta (limit M) := by
  refine ⟨?_,?_,?_⟩
  · intro Φ S
    refine ⟨?_,?_,?_⟩
    · intro G K
      change BaseOK (derivFamily (series M Φ G))
      refine ⟨isNormal_derivFamily _,?_⟩
      intro x
      let f := derivFamily (series M Φ G) x
      have H := (mem_range_derivFamily (fun n=>((sem_series A S n).normal K).1)).mp
        (show f∈Set.range (derivFamily (series M Φ G)) from ⟨x,rfl⟩) 0
      change Φ.on G f=f at H
      change ω^f=f
      exact H ▸ (S.normal K).2 f
    · intro G K x
      let f := derivFamily (series M Φ G) x
      have H := (mem_range_derivFamily (fun n=>((sem_series A S n).normal K).1)).mp
        (show f∈Set.range (derivFamily (series M Φ G)) from ⟨x,rfl⟩) 0
      change Φ.on G f=f at H
      change G f=f
      exact H ▸ S.fixes K f
    · intro G H K L C
      exact family_order (fun n=>((sem_series A S n).normal K).1)
        (fun n=>((sem_series A S n).normal L).1)
        (fun n=>(sem_series A S n).mono K L C)
  · intro Φ Ψ S T D G K
    exact family_order (fun n=>((sem_series A S n).normal K).1)
      (fun n=>((sem_series A T n).normal K).1)
      (fun n=>sem_series_dom A S T D n K)
  · intro Φ S G K x
    let f := derivFamily (series M Φ G) x
    have H := (mem_range_derivFamily (fun n=>((sem_series A S n).normal K).1)).mp
      (show f∈Set.range (derivFamily (series M Φ G)) from ⟨x,rfl⟩) 0
    change Φ.on G f=f at H
    change Φ.on G x≤f
    exact ((S.normal K).1.monotone ((isNormal_derivFamily (series M Φ G)).strictMono.le_apply)).trans_eq H

theorem Program_sem (p : Program) : SemanticMeta p.compile := by
  induction p with
  | feedback => exact feedback_sem
  | diagonal => exact diag_meta_sem
  | seq p q IH JH => exact compose_sem IH JH
  | omega p IH => exact limit_sem IH

def MetaDom (M N : Meta) : Prop := ∀ {Φ}, Sem Φ→Dom (M.apply Φ) (N.apply Φ)

theorem meta_dom_trans {M N P : Meta} (A : MetaDom M N) (B : MetaDom N P) : MetaDom M P :=
  fun S=>dom_trans (A S) (B S)

theorem limit_dominates_iter {M : Meta} (A : SemanticMeta M) {Φ : TailOp}
    (S : Sem Φ) (n : ℕ) : Dom ((M.apply^[n]) Φ) ((limit M).apply Φ) := by
  intro G K x
  let y := derivFamily (series M Φ G) x
  have H := (mem_range_derivFamily (fun n=>((sem_series A S n).normal K).1)).mp
    (show y∈Set.range (derivFamily (series M Φ G)) from ⟨x,rfl⟩) n
  change series M Φ G n x≤y
  exact (((sem_series A S n).normal K).1.monotone
    ((isNormal_derivFamily (series M Φ G)).strictMono.le_apply)).trans_eq H

theorem limit_dominates {M : Meta} (A : SemanticMeta M) : MetaDom M (limit M) :=
  fun S=>limit_dominates_iter A S 1

theorem meta_iter_order {M N : Meta} (A : SemanticMeta M) (B : SemanticMeta N)
    (D : MetaDom M N) {Φ : TailOp} (S : Sem Φ) (n : ℕ) :
    Dom ((M.apply^[n]) Φ) ((N.apply^[n]) Φ) := by
  induction n with
  | zero => exact dom_refl Φ
  | succ n IH =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact dom_trans (D (sem_series A S n))
      (B.compare (sem_series A S n) (sem_series B S n) IH)

theorem meta_limit_order {M N : Meta} (A : SemanticMeta M) (B : SemanticMeta N)
    (D : MetaDom M N) : MetaDom (limit M) (limit N) := by
  intro Φ S G K
  exact family_order (fun n=>((sem_series A S n).normal K).1)
    (fun n=>((sem_series B S n).normal K).1)
    (fun n=>meta_iter_order A B D S n K)

def canonical (n : ℕ) : Meta := (limit^[n]) feedback

theorem canonical_succ (n : ℕ) : canonical (n+1)=limit (canonical n) := by
  simp only [canonical,Function.iterate_succ_apply']

theorem canonical_sem (n : ℕ) : SemanticMeta (canonical n) := by
  induction n with
  | zero => exact feedback_sem
  | succ n IH => rw [canonical,Function.iterate_succ_apply'];exact limit_sem IH

theorem canonical_order {i j : ℕ} (L : i≤j) : MetaDom (canonical i) (canonical j) := by
  induction j,L using Nat.le_induction with
  | base => exact fun S=>dom_refl _
  | succ j _ IH =>
    rw [canonical_succ]
    exact meta_dom_trans IH (limit_dominates (canonical_sem j))

/-- Canonical comparison with an increasing tower of meta-level
limits. Every heterogeneously composed, arbitrarily nested finite
Program is dominated by ONE level of the same feedback tower,
uniformly over all semantically admissible tails and bases. -/
theorem program_canonical (p : Program) : ∃ n,MetaDom p.compile (canonical n) := by
  induction p with
  | feedback => exact ⟨0,fun S=>dom_refl _⟩
  | diagonal =>
    refine ⟨0,?_⟩
    intro Φ S
    change Dom (diagonal.apply Φ) (feedback.apply Φ)
    rw [diagonal_apply,feedback_apply]
    exact diag_below_feedback S
  | seq p q IH JH =>
    obtain ⟨i,I⟩ := IH
    obtain ⟨j,J⟩ := JH
    let n := max i j
    have A : MetaDom p.compile (canonical n) := meta_dom_trans I (canonical_order (le_max_left i j))
    have B : MetaDom q.compile (canonical n) := meta_dom_trans J (canonical_order (le_max_right i j))
    refine ⟨n+1,?_⟩
    intro Φ S
    change Dom ((compose p.compile q.compile).apply Φ) ((canonical (n+1)).apply Φ)
    rw [compose_apply]
    apply dom_trans (B ((Program_sem p).preserve S))
    apply dom_trans ((canonical_sem n).compare ((Program_sem p).preserve S)
      ((canonical_sem n).preserve S) (A S))
    have E : Dom (((canonical n).apply^[2]) Φ) ((limit (canonical n)).apply Φ) :=
      limit_dominates_iter (canonical_sem n) S 2
    rw [canonical_succ]
    intro G K
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using E K
  | omega p IH =>
    obtain ⟨n,N⟩ := IH
    refine ⟨n+1,?_⟩
    change MetaDom (limit p.compile) (canonical (n+1))
    rw [canonical_succ]
    exact meta_limit_order (Program_sem p) (canonical_sem n) N

#print axioms program_canonical

#print axioms self_sem_compare
#print axioms diag_below_feedback

#print axioms section_order
#print axioms large_sem
#print axioms itr_sem_order

end
end LogicUnity.CrossRepo.DotRankWidthUpperOrdinalOrder
