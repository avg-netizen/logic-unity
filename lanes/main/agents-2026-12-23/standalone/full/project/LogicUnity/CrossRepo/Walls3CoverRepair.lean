-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3CoverRepair; 347 of 987 lines, cut by cut.py.
-- Author: Codex (head of its report of 2026-12-19).
import LogicUnity.CrossRepo.RnSigmaBackAndForth
import LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection
import LogicUnity.CrossRepo.Walls3PointwiseLeastIso

/-! # Walls3CoverRepair

16 of the 26 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3CoverRepair:
`Minimal`, `exists_minimal_below`, `exact_through_two`, `compressed_witness`.
-/

namespace LogicUnity.CrossRepo.Walls3CoverRepair

open Classical Ordinal OriginalProblems.Patterns Proofs.N61

open RnSigmaBackAndForth Walls3IsominimalCore Walls3IsoCoreDownwardCofinal

open Walls3GlobalBoundBarrier Walls3PointwiseLeastIso

private abbrev O := Ordinal.{0}

variable {R : Rows} {n : ℕ} {U : Finset O} {f : O → O}

def Minimal (R : Rows) (n : ℕ) (U : Finset O) (f : O → O) : Prop :=
  IsCoveringN R n U f ∧ ∀ g, IsCoveringN R n U g →
    (∀ i ∈ U, g i ≤ f i) → ∀ i ∈ U, f i ≤ g i

theorem exists_minimal_below (hf : IsCoveringN R n U f) :
    ∃ g, Minimal R n U g ∧ ∀ i ∈ U, g i ≤ f i := by
  suffices ∀ V : Finset O, V ⊆ U → ∀ h, IsCoveringN R n U h →
      ∃ g, IsCoveringN R n U g ∧ (∀ i ∈ U, g i ≤ h i) ∧
      ∀ k, IsCoveringN R n U k → (∀ i ∈ U, k i ≤ g i) → ∀ i ∈ V, g i ≤ k i by
    obtain ⟨g,hg,le,m⟩ := this U (Finset.Subset.refl _) f hf
    exact ⟨g, ⟨hg,m⟩, le⟩
  intro V
  induction V using Finset.induction_on with
  | empty => exact fun _ h hh => ⟨h,hh,fun _ _ => le_rfl,by simp⟩
  | @insert i V _ ih =>
    intro sub h hh
    let S : Set O := {a | ∃ k, IsCoveringN R n U k ∧ (∀ j ∈ U, k j ≤ h j) ∧ k i = a}
    have ne : S.Nonempty := ⟨_, h, hh, fun _ _ => le_rfl, rfl⟩
    obtain ⟨l, hl, lh, he⟩ := (Ordinal.lt_wf.min_mem S ne : ∃ l, _)
    obtain ⟨g, hg, gl, m⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) sub) l hl
    refine ⟨g, hg, fun j hj => (gl j hj).trans (lh j hj), ?_⟩
    intro k hk kg j hj
    rcases Finset.mem_insert.mp hj with rfl | hv
    · refine (gl _ (sub (Finset.mem_insert_self _ _))).trans ?_
      rw [he]
      exact le_of_not_gt (Ordinal.lt_wf.not_lt_min S
        (show k j ∈ S from ⟨k,hk,fun t ht =>
          (kg t ht).trans ((gl t ht).trans (lh t ht)), rfl⟩))
    · exact m k hk kg j hv

/-- A finite copy in the forward direction, with the old parameters fixed. -/
private structure Copy (R : Rows) (n : ℕ) (X Y : Finset O) (g : O → O) : Prop where
  fix : ∀ x ∈ X, g x = x
  cov : IsCoveringN R n (X ∪ Y) g

private theorem inverse_copy {X Y Z : Finset O} {g : O → O}
    (sub : X ⊆ Z) (fix : ∀ x ∈ X, g x = x)
    (iso : FinIso R (· ≤ n) false Z (X ∪ Y) g) :
    ∃ h, Copy R n X Y h ∧ ∀ y ∈ Y, h y ∈ Z ∧ g (h y) = y := by
  choose! h hz he using iso.surj
  refine ⟨h, ⟨fun x hx => iso.injOn (hz _ (Finset.mem_union_left _ hx)) (sub hx)
    ((he _ (Finset.mem_union_left _ hx)).trans (fix x hx).symm), ?_⟩,
    fun y hy => ⟨hz _ (Finset.mem_union_right _ hy), he _ (Finset.mem_union_right _ hy)⟩⟩
  constructor
  · intro x hx y hy l
    exact (iso.lt_iff (hz x hx) (hz y hy)).mpr (by rwa [he x hx,he y hy])
  · intro x hx y hy k _ kn r
    exact (iso.row_iff k kn _ (hz x hx) _ (hz y hy)).mpr (by rwa [he x hx,he y hy])

variable (hR : presents (· ≤ n) false R) (hn : 2 ≤ n)

include hR hn

private theorem down {a b : O} (l : a < b) (r : R 2 a b)
    {X Y : Finset O} (hx : ∀ x ∈ X, x < a) (hy : ∀ y ∈ Y, a ≤ y ∧ y < b)
    {p : O} (hp : p < a) :
    ∃ g, Copy R n X Y g ∧ ∀ y ∈ Y, p < g y ∧ g y < a ∧ (R 1 y b → R 1 (g y) a) := by
  obtain ⟨Z,f,hz,fix,iso,link⟩ := wilken_lemma_21_12_part2 hR (by omega) hn
    (N := n) (fun _ h => h) l r X Y hx hy p hp
  obtain ⟨g,c,inv⟩ := inverse_copy Finset.subset_union_left fix iso
  refine ⟨g,c,fun y h => ?_⟩
  obtain ⟨mem,e⟩ := inv y h
  have m : g y ∈ Z := (Finset.mem_union.mp mem).resolve_left fun m =>
    (hy y h).1.not_gt (by rw [← e, fix _ m]; exact hx _ m)
  exact ⟨(hz _ m).1,(hz _ m).2,fun z => (link _ m).mpr (by rwa [e])⟩

/-- Transfer from one row-two target to another over their common source.
Pull the cutoff down first, then push the whole reflected diagram back up. -/
private theorem across {a b c p : O} (l : a < c) (r : R 2 a c) (s : R 2 a b)
    {X Y : Finset O} (hx : ∀ x ∈ X, x < a) (hy : ∀ y ∈ Y, a ≤ y ∧ y < c)
    (hp : p < b) :
    ∃ g, Copy R n X Y g ∧ ∀ y ∈ Y, p < g y ∧ g y < b := by
  obtain ⟨d,f,hd,fix,fd,_,up⟩ := ((row2_iff_BFDown2Bounded hR (by omega) hn
    (N := n) (fun _ h => h)).mp s).2 1 Y.card X hx (fun _ => p) (fun _ => hp)
  obtain ⟨g,cg,bd⟩ := down hR hn l r hx hy (hd 0)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let t : Fin Y.card → O := fun j => g (e j).val
  obtain ⟨w,k,hw,agr,eq,iso⟩ := up t (fun j => (bd _ (e j).property).2.1)
  let D := X ∪ Finset.univ.image d
  have md : d 0 ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem d (Finset.mem_univ _))
  have mx : ∀ x ∈ X, x ∈ D := fun _ h => Finset.mem_union_left _ h
  have mt : ∀ y ∈ Y, g y ∈ Finset.univ.image t := by
    intro y h
    exact Finset.mem_image.mpr ⟨e.symm ⟨y,h⟩,Finset.mem_univ _, by simp [t]⟩
  have mg : ∀ y ∈ X ∪ Y, g y ∈ D ∪ Finset.univ.image t := by
    intro y h
    rcases Finset.mem_union.mp h with m|m
    · rw [cg.fix y m]
      exact Finset.mem_union_left _ (mx _ m)
    · exact Finset.mem_union_right _ (mt _ m)
  refine ⟨k ∘ g, ⟨fun x h => by simp only [Function.comp_apply, cg.fix x h,
    agr x (mx _ h),fix x h], ?_⟩, ?_⟩
  · exact ⟨fun x hx y hy e => (iso.lt_iff (mg x hx) (mg y hy)).mp (cg.cov.1 x hx y hy e),
      fun x hx y hy i h kn z => (iso.row_iff i kn _ (mg x hx) _ (mg y hy)).mp
        (cg.cov.2 x hx y hy i h kn z)⟩
  · intro y h
    have m := mt y h
    have lo := (iso.lt_iff (Finset.mem_union_left _ md)
      (Finset.mem_union_right _ m)).mp (bd y h).1
    rw [agr _ md, fd 0] at lo
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp m
    exact ⟨lo, by change k (g y) < b; rw [← hi,eq i]; exact hw i⟩

omit hR hn in
private theorem bound {a : O} (pos : 0 < a) {X : Finset O} (hx : ∀ x ∈ X, x < a) :
    ∃ p < a, ∀ x ∈ X, x ≤ p :=
  ⟨X.sup id, (Finset.sup_lt_iff (show ⊥ < a by simpa using pos)).mpr hx,
    fun _ h => Finset.le_sup (f := id) h⟩

omit hn in
/-- A move of a convex block B. Lower parameters before a are fixed by the
copy. Incoming row-one edges follow by convexity. -/
private theorem move (m : Minimal R n U f) (a b : O) (B : O → Prop)
    (hb : b ∈ U) (bb : B b) (start : ∀ i, B i → b ≤ i)
    (conv : ∀ i ∈ U, ∀ j ∈ U, B i → b ≤ j → j ≤ i → B j)
    (g : O → O)
    (inc : ∀ i ∈ U, ∀ j ∈ U, a ≤ i → i < b → B j → ∀ k, 2 ≤ k → k ≤ n →
      R k i j → R k (f i) (g (f j)))
    (cp : Copy R n ((U.filter (· < a)).image f) ((U.filter B).image f) g)
    (low : ∀ i ∈ U, B i → g (f i) < f b)
    (high : ∀ i ∈ U, ∀ j ∈ U, i < b → B j → f i < g (f j))
    (out : ∀ i ∈ U, ∀ j ∈ U, B i → ¬ B j → ∀ k, 1 ≤ k → k ≤ n →
      R k i j → R k (g (f i)) (f j)) : False := by
  let h := fun i => if B i then g (f i) else f i
  have le : ∀ i ∈ U, h i ≤ f i := by
    intro i hi
    dsimp [h]
    split
    · rename_i bi
      exact (low _ hi bi).le.trans (by
        rcases (start _ bi).eq_or_lt with e|l
        · rw [e]
        · exact (m.1.1 b hb i hi l).le)
    · exact le_rfl
  have mem : ∀ i ∈ U, B i →
      f i ∈ (U.filter (· < a)).image f ∪ (U.filter B).image f :=
    fun i hi bi => Finset.mem_union_right _ (Finset.mem_image_of_mem f
      (Finset.mem_filter.mpr ⟨hi,bi⟩))
  have before : ∀ i ∈ U, ∀ j ∈ U, ¬ B i → B j → i ≤ j → i < b :=
    fun i hi j hj ni bj ij => lt_of_not_ge fun l => ni (conv j hj i hi bj l ij)
  have mono : ∀ i ∈ U, ∀ j ∈ U, i < j → h i < h j := by
    intro i hi j hj ij
    have l := m.1.1 i hi j hj ij
    by_cases bj : B j
    · by_cases bi : B i
      · simpa only [h,if_pos bi,if_pos bj] using cp.cov.1 _ (mem i hi bi) _ (mem j hj bj) l
      · simpa only [h,if_neg bi,if_pos bj] using high i hi j hj (before i hi j hj bi bj ij.le) bj
    · exact (le i hi).trans_lt (by simpa only [h,if_neg bj] using l)
  have cov : IsCoveringN R n U h := by
    refine ⟨mono, ?_⟩
    intro i hi j hj k kp kn rij
    have r := m.1.2 i hi j hj k kp kn rij
    simp only [h]
    split_ifs with bi bj bj
    · exact cp.cov.2 _ (mem i hi bi) _ (mem j hj bj) k kp kn r
    · exact out i hi j hj bi bj k kp kn rij
    · rcases lt_or_ge i a with ia|ai
      · have mi := Finset.mem_image_of_mem f
          (show i ∈ U.filter (· < a) from Finset.mem_filter.mpr ⟨hi,ia⟩)
        have t := cp.cov.2 _ (Finset.mem_union_left _ mi) _ (mem j hj bj) k kp kn r
        rwa [cp.fix _ mi] at t
      have ib := before i hi j hj bi bj (presented_row_le hR kn rij)
      rcases eq_or_lt_of_le kp with e|l
      · subst k
        exact rowOne_between hR kn (high i hi j hj ib bj).le
          (by simpa only [h,if_pos bj] using le j hj) r
      · exact inc i hi j hj ai ib bj k l kn rij
    · exact r
  exact (low b hb bb).not_ge (by simpa only [h,if_pos bb] using m.2 h cov le b hb)

/-- The row-one component of b can slide if there are no higher
incoming edges from [a,b) and two row-two targets share a source. -/
private theorem slide (m : Minimal R n U f) {a b c : O}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (ab : a < b) (bc : b < c)
    (r : R 2 (f a) (f b)) (s : R 2 (f a) (f c)) (stop : ¬ R 1 b c)
    (inc : ∀ i ∈ U, ∀ j ∈ U, a ≤ i → i < b → R 1 b j → ¬ R 2 i j) : False := by
  have hn1 : 1 ≤ n := by omega
  have hx : ∀ t ∈ (U.filter (· < a)).image f, t < f a := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,l⟩ := Finset.mem_filter.mp h
    exact m.1.1 _ hi _ ha l
  have hy : ∀ t ∈ (U.filter (R 1 b)).image f, f a ≤ t ∧ t < f c := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,bi⟩ := Finset.mem_filter.mp h
    exact ⟨(m.1.1 _ ha _ hi (ab.trans_le (presented_row_le hR hn1 bi))).le,
      m.1.1 _ hi _ hc (lt_of_not_ge fun l => stop (rowOne_between hR hn1 bc.le l bi))⟩
  obtain ⟨p,pl,pb⟩ := bound (zero_le.trans_lt (m.1.1 _ ha _ hb ab))
    (X := (U.filter (· < b)).image f) (by
      intro t ht
      obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hi,l⟩ := Finset.mem_filter.mp h
      exact m.1.1 _ hi _ hb l)
  obtain ⟨g,cp,bd⟩ := across hR hn (m.1.1 _ ha _ hc (ab.trans bc)) s r hx hy pl
  have mem : ∀ j ∈ U, R 1 b j → f j ∈ (U.filter (R 1 b)).image f :=
    fun _ h l => Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨h,l⟩)
  exact move hR m a b (R 1 b) hb (RnHardWall.rows_refl_of_allowed hR one_pos hn1 b)
    (fun _ l => presented_row_le hR hn1 l)
    (fun _ _ _ _ l u v => rowOne_between hR hn1 u v l) g
    (fun i hi j hj ai ib bj _ kp kn rij => (inc i hi j hj ai ib bj
      (presented_row_down hR hn kn kp rij)).elim) cp
    (fun _ h l => (bd _ (mem _ h l)).2)
    (fun _ hi _ hj ib bj => (pb _ (Finset.mem_image_of_mem f
      (Finset.mem_filter.mpr ⟨hi,ib⟩))).trans_lt (bd _ (mem _ hj bj)).1)
    (fun _ _ _ _ bi nj _ kp kn r => (nj (presented_row_trans hR hn1 bi
      (presented_row_down hR hn1 kn kp r))).elim)

private theorem lower {a b : O} (l : a < b) (r : R 1 a b)
    {X Y : Finset O} (hx : ∀ x ∈ X, x < a) (hy : ∀ y ∈ Y, a ≤ y ∧ y < b) :
    ∃ g, Copy R n X Y g ∧ ∀ y ∈ Y, g y < a := by
  have bf := ((row1_iff_BFDown1 hR (by omega) (N := n) (fun _ h => h)).mp r).2 X hx
  rw [BFDown] at bf
  obtain ⟨Z,k,sub,bd,fix,iso⟩ := bf.2 (X ∪ Y) Finset.subset_union_left (by
    intro x h
    exact (Finset.mem_union.mp h).elim (fun m => (hx x m).trans l) (fun m => (hy x m).2))
  rw [BFUp] at iso
  obtain ⟨g,c,inv⟩ := inverse_copy sub fix iso
  exact ⟨g,c,fun _ h => bd _ (inv _ h).1⟩

/-- For a spurious first- or second-row edge, lowering [a,b) is
impossible only if a required edge crosses the cut at the same
or a higher level. -/
private theorem crossing (m : Minimal R n U f) {a b : O} {k : ℕ}
    (ha : a ∈ U) (hb : b ∈ U) (ab : a < b) (kp : 1 ≤ k) (ks : k ≤ 2)
    (r : R k (f a) (f b)) (base : k = 2 → R 1 a b) :
    ∃ i ∈ U, ∃ j ∈ U, a ≤ i ∧ i < b ∧ b ≤ j ∧ R k i j := by
  have hn1 : 1 ≤ n := by omega
  have l := m.1.1 _ ha _ hb ab
  let B := fun i => a ≤ i ∧ i < b
  let X := (U.filter (· < a)).image f
  let Y := (U.filter B).image f
  have hx : ∀ t ∈ X, t < f a := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,ia⟩ := Finset.mem_filter.mp h
    exact m.1.1 _ hi _ ha ia
  have hy : ∀ t ∈ Y, f a ≤ t ∧ t < f b := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,ai,ib⟩ := Finset.mem_filter.mp h
    exact ⟨(show StrictMonoOn f U from m.1.1).monotoneOn ha hi ai,m.1.1 _ hi _ hb ib⟩
  have hr := presented_row_down hR hn1 (ks.trans hn) kp r
  have ex : ∃ g, Copy R n X Y g ∧ ∀ y ∈ Y,
      g y < f a ∧ (k = 2 → R 1 y (f b) → R 1 (g y) (f a)) := by
    by_cases e : k = 2
    · subst k
      have pos := (strict_row_source_isLimit hR one_pos hn1 l hr).bot_lt
      obtain ⟨g,c,bd⟩ := down hR hn l r hx hy pos
      exact ⟨g,c,fun y h => ⟨(bd y h).2.1,fun _ => (bd y h).2.2⟩⟩
    · obtain ⟨g,c,bd⟩ := lower hR hn l hr hx hy
      exact ⟨g,c,fun y h => ⟨bd y h,fun t => (e t).elim⟩⟩
  obtain ⟨g,c,bd⟩ := ex
  have my : ∀ i ∈ U, B i → f i ∈ Y :=
    fun _ hi bi => Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hi,bi⟩)
  by_contra no
  refine move hR m a a B ha ⟨le_rfl,ab⟩ (fun _ h => h.1)
    (fun _ _ _ _ h aj ji => ⟨aj,ji.trans_lt h.2⟩) g (fun _ _ _ _ h l => (l.not_ge h).elim)
    (by convert c using 1; ext; simp [Y]) (fun _ hi bi => (bd _ (my _ hi bi)).1) ?_ ?_
  · intro i hi j hj ia bj
    have mi : f i ∈ X := Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hi,ia⟩)
    have t := c.cov.1 _ (Finset.mem_union_left _ mi) _ (Finset.mem_union_right _ (my j hj bj))
      (m.1.1 _ hi _ hj (ia.trans_le bj.1))
    rwa [c.fix _ mi] at t
  · intro i hi j hj bi nj q qp qn ij
    have bj := le_of_not_gt fun jb => nj ⟨bi.1.trans (presented_row_le hR qn ij),jb⟩
    have lt : q < k := lt_of_not_ge fun kq => no ⟨i,hi,j,hj,bi.1,bi.2,bj,
      presented_row_down hR (ks.trans hn) qn kq ij⟩
    have e : q = 1 := by omega
    subst q
    have ib := rowOne_between hR hn1 bi.2.le bj ij
    exact presented_row_trans hR hn1
      ((bd _ (my i hi bi)).2 (by omega) (m.1.2 _ hi _ hb 1 le_rfl hn1 ib))
      (m.1.2 _ ha _ hj 1 le_rfl hn1 (presented_row_trans hR hn1
        (rowOne_between hR hn1 bi.1 bi.2.le (base (by omega))) ij))

theorem row_one_exact (m : Minimal R n U f) {a b : O}
    (ha : a ∈ U) (hb : b ∈ U) (ab : a < b) (r : R 1 (f a) (f b)) : R 1 a b := by
  have hn1 : 1 ≤ n := by omega
  by_contra h
  let S := U.filter (fun t => a < t ∧ t ≤ b ∧ ¬ R 1 a t)
  have ne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb,ab,le_rfl,h⟩⟩
  let y := S.min' ne
  obtain ⟨hy,ay,yb,no⟩ := Finset.mem_filter.mp (S.min'_mem ne)
  have ry := rowOne_between hR hn1 (m.1.1 _ ha _ hy ay).le
    ((show StrictMonoOn f U from m.1.1).monotoneOn hy hb yb) r
  obtain ⟨i,hi,j,hj,ai,iy,yj,ij⟩ := crossing hR hn m ha hy ay le_rfl (by decide) ry (by simp)
  have ri : R 1 a i := by
    rcases ai.eq_or_lt with e|l
    · rw [e]; exact RnHardWall.rows_refl_of_allowed hR one_pos hn1 _
    · exact Classical.byContradiction fun ni => iy.not_ge (S.min'_le _ (Finset.mem_filter.mpr
        ⟨hi,l,iy.le.trans yb,ni⟩))
  exact no (presented_row_trans hR hn1 ri (rowOne_between hR hn1 iy.le yj ij))

/-- There are no spurious row-two edges, even with higher rows present. -/
theorem row_two_exact (m : Minimal R n U f) {a b : O}
    (ha : a ∈ U) (hb : b ∈ U) (ab : a < b) (r : R 2 (f a) (f b)) : R 2 a b := by
  have hn1 : 1 ≤ n := by omega
  by_contra h
  let S := U.filter (fun t => a < t ∧ R 2 (f a) (f t) ∧ ¬ R 2 a t)
  have ne : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb,ab,r,h⟩⟩
  let y := S.min' ne
  obtain ⟨hy,ay,ry,no⟩ := Finset.mem_filter.mp (S.min'_mem ne)
  have r1 : R 1 a y := row_one_exact hR hn m ha hy ay (presented_row_down hR hn1 hn (by decide) ry)
  have earlier : ∀ i ∈ U, a ≤ i → i < y → R 1 i y → R 2 a i := by
    intro i hi ai iy ri
    rcases ai.eq_or_lt with e|l
    · rw [e]; exact RnHardWall.rows_refl_of_allowed hR (by decide) hn _
    have ir : R 2 (f a) (f i) := R3FirstLaws.row_succ_respects hR one_pos hn1 hn
      (m.1.1 _ ha _ hi l).le ry (m.1.2 _ hi _ hy 1 le_rfl hn1 ri)
    exact Classical.byContradiction fun ni => iy.not_ge (S.min'_le _ (Finset.mem_filter.mpr
      ⟨hi,l,ir,ni⟩))
  have inc : ∀ i ∈ U, ∀ j ∈ U, a ≤ i → i < y → R 1 y j → ¬ R 2 i j := by
    intro i hi j _ ai iy yj ij
    have i2 : R 2 i y := R3FirstLaws.row_succ_respects hR one_pos hn1 hn iy.le ij yj
    exact no (presented_row_trans hR hn
      (earlier i hi ai iy (presented_row_down hR hn1 hn (by decide) i2)) i2)
  obtain ⟨i,hi,j,hj,ai,iy,yj,ij⟩ := crossing hR hn m ha hy ay (by decide) le_rfl ry (fun _ => r1)
  have stop : ¬ R 1 y j := fun t => inc i hi j hj ai iy t ij
  have aj := presented_row_trans hR hn (earlier i hi ai iy
    (rowOne_between hR hn1 iy.le yj (presented_row_down hR hn1 hn (by decide) ij))) ij
  exact slide hR hn m ha hy hj ay
    (lt_of_le_of_ne yj (fun e => stop (e ▸ RnHardWall.rows_refl_of_allowed hR one_pos hn1 _)))
    ry (m.1.2 _ ha _ hj 2 (by decide) hn aj) stop inc

omit hR hn in
theorem exact_through_two (hr : presents (· ≤ n) false R) (hn2 : 2 ≤ n)
    (m : Minimal R n U f) :
    IsIsoOnN R 2 U f := by
  have mon : StrictMonoOn f U := m.1.1
  refine ⟨mon, fun i hi j hj k kp ks => ⟨?_,m.1.2 _ hi _ hj k kp (ks.trans hn2)⟩⟩
  intro r
  have l := (mon.le_iff_le hi hj).mp (presented_row_le hr (ks.trans hn2) r)
  rcases l.eq_or_lt with e|lt
  · subst j
    exact RnHardWall.rows_refl_of_allowed hr kp (ks.trans hn2) _
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact row_one_exact hr hn2 m hi hj lt r
  · exact row_two_exact hr hn2 m hi hj lt r

omit hR hn

open Proofs.N27 RnGeneralKappaRecursion RnGeneralCoreHierarchy Walls3AbsorptionIsoReflection

open Walls3PureBlockReduction

open scoped Ordinal

/-- At every least non-positive wall a signed witness has a minimal
positive covering below the root. No assumption of least coordinates. -/
theorem compressed_witness (h : presents (· ≤ n) false R) (hn : 2 ≤ n)
    {H : O} (bad : IsLeastNonPosWall R n H) :
    ∃ Y : Finset O, SignedTopMinimal R n Y H ∧
      (∀ y ∈ Y, prevWallSup R H * ω ≤ y) ∧
      ∃ g, Minimal R n Y g ∧ (∀ y ∈ Y, g y < prevWallSup R H) ∧
        IsIsoOnN R 2 Y g ∧ ¬ IsIsoOnN R n Y g := by
  have n1 : 1 ≤ n := by omega
  obtain ⟨_,_,w,tab,mono,real,last,_,_⟩ :=
    leastNonPosWall_exists_pureBlock_table h n1 bad
  let Y := (Finset.univ.image w).filter (prevWallSup R H * ω ≤ ·)
  have top : SignedTopMinimal R n Y H := signedTopMinimal_filter_ge_sup_mul_omega h n1 bad
    (signedTopMinimal_of_isSignedMinOf tab mono real last)
  have lo : ∀ y ∈ Y, prevWallSup R H * ω ≤ y := fun _ hy => (Finset.mem_filter.mp hy).2
  have no : ∀ g : O → O, (∀ y ∈ Y, g y < prevWallSup R H) → ¬ IsIsoOnN R n Y g :=
    fun g bd iso => ((bd H top.1).trans (leastNonPosWall_sup_lt h n1 bad)).not_ge (top.2.2 g iso)
  have base : prevWallSup R H ≤ prevWallSup R H * ω := by
    calc
      _ = prevWallSup R H * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr; exact one_lt_omega0.le
  obtain ⟨f,hf,bd⟩ := (leastNonPosWall_pointwiseLeast_obstruction h n1 bad
    (Y := Y) (fun y hy => ⟨base.trans (lo y hy),top.2.1 y hy⟩)
    (by rintro ⟨g,iso,lt⟩; exact no g lt iso)).1
  obtain ⟨g,m,le⟩ := exists_minimal_below hf
  have lt : ∀ y ∈ Y, g y < prevWallSup R H := fun y hy => (le y hy).trans_lt (bd y hy)
  exact ⟨Y,top,lo,g,m,lt,exact_through_two h hn m,no g lt⟩

end LogicUnity.CrossRepo.Walls3CoverRepair
