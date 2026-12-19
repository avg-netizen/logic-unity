import LogicUnity.CrossRepo.Walls3GeneralCofinalReflection
import LogicUnity.CrossRepo.Walls3AbsorptionIsoReflection
import LogicUnity.CrossRepo.Walls3PointwiseLeastIso
import LogicUnity.CrossRepo.RnSigmaBackAndForth

/-!
# Exactness through row two in an arbitrary finite pure hierarchy

A covering minimal under pointwise decreases need not be assumed least.
The cofinal transfer between two targets of one row-two source is the
step needed when reflection of a prefix would lose a later edge.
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
section Three
variable (h : presents (· ≤ 3) false R)
include h

/-- At a row-three edge a < b, any finite diagram below b reflects below
a with BOTH its positive endpoint links. Use one common cofinal witness
for every link, chosen among the row-one predecessors of b. -/
private theorem linked {a b : O} (l : a < b) (r : R 3 a b)
    {X Y : Finset O} (hx : ∀ x ∈ X, x < a) (hy : ∀ y ∈ Y, a ≤ y ∧ y < b)
    (ne : Y.Nonempty) :
    ∃ g, Copy R 3 X Y g ∧ ∀ y ∈ Y, g y < a ∧
      (R 1 y b → R 1 (g y) a) ∧ (R 2 y b → R 2 (g y) a) := by
  let S := X ∪ Y
  let m := S.card
  have mp : 0 < m := Finset.card_pos.mpr (ne.mono Finset.subset_union_right)
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w : Fin m → O := fun i => (e i).1
  have mem : ∀ i, w i ∈ S := fun i => (e i).2
  have sur : ∀ x ∈ S, ∃ i, w i = x := fun x hx => ⟨e.symm ⟨x,hx⟩, by simp [w]⟩
  have bd : ∀ i, w i < b := fun i => (Finset.mem_union.mp (mem i)).elim
    (fun t => (hx _ t).trans l) (fun t => (hy _ t).2)
  have ap : 0 < a := (strict_row_source_isLimit h (by decide) (by decide : 3 ≤ 3) l r).bot_lt
  let v : ℕ → O := fun j => if t : j < m then
    if w ⟨j,t⟩ < a then w ⟨j,t⟩ else 0 else 0
  have hv : ∀ i < m, v i < a := by
    intro i hi
    simp only [v,hi,dite_true]
    split <;> assumption
  let D := diagOf R (· ≤ 3) false 3 w
  let cond : Fin m → Matrix := fun i =>
    .conj (if w i < a then .eqn (i.val+2) (m+i.val+2) else .eqn 0 0)
      (.conj (if R 1 (w i) b then .row 1 (i.val+2) 0 else .eqn 0 0)
             (if R 2 (w i) b then .row 2 (i.val+2) 0 else .eqn 0 0))
  let P : OriginalProblems.Patterns.Matrix := .neg (.conj (matLt 1 0) (.conj (remapVar (· + 2) (diagMatrix D))
    (matConjList (.eqn 0 0) ((List.finRange m).map cond))))
  have scope : P.inScope ([m,1,1].sum + m) := by
    refine ⟨matLt_inScope (by simp; omega) (by simp), ?_, ?_⟩
    · exact inScope_remapVar (m := m) (by simp; intros; omega) _ (diagMatrix_inScope mp D)
    · refine matConjList_inScope (by simp [Matrix.inScope]) _ ?_
      intro q hq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      dsimp only [cond]
      split_ifs <;> simp [Matrix.inScope] <;> omega
  have ev (t : Fin m → O) (p z : Fin 1 → O) :
      ¬ P.eval R (· ≤ 3) false (push 1 z (push 1 p (push m t v))) ↔
      p 0 < z 0 ∧ diagOf R (· ≤ 3) false 3 t = D ∧
        ∀ i, (w i < a → t i = w i) ∧ (R 1 (w i) b → R 1 (t i) (z 0)) ∧
          (R 2 (w i) b → R 2 (t i) (z 0)) := by
    let u := push 1 z (push 1 p (push m t v))
    have ut (i : Fin m) : u (i.val+2) = t i := by simp [u,push,i.isLt]
    have uv (i : Fin m) (hi : w i < a) : u (m+i.val+2) = w i := by
      simp [u,push,v,i.isLt,hi]
    simp only [P,Matrix.eval,not_not,matLt_eval,eval_remapVar,diagMatrix_eval_iff,
      matConjList_eval, true_and]
    have eq : (fun i : Fin m => (u ∘ (· + 2)) i.val) = t := funext ut
    change (_ ∧ diagOf R (· ≤ 3) false 3 (fun i : Fin m => (u ∘ (· + 2)) i.val) = D ∧
      ∀ q ∈ (List.finRange m).map cond, q.eval R (· ≤ 3) false u) ↔ _
    rw [eq]
    refine and_congr ?_ (and_congr Iff.rfl ?_)
    · simp [push]
    · simp only [List.forall_mem_map, List.mem_finRange, forall_const]
      apply forall_congr'
      intro i
      have uz : u 0 = z 0 := rfl
      dsimp only [cond]
      by_cases hi : w i < a <;> by_cases hj : R 1 (w i) b <;>
        by_cases hk : R 2 (w i) b <;> simp [Matrix.eval,ut,uz,hi,hj,hk,uv]
  have tr := ((h.2 3 (by decide) le_rfl a b).mp r).2 [m,1,1] (by simp) m P scope v hv
  have big : sigma R (· ≤ 3) false b P [m,1,1] v := by
    refine ⟨w,bd,?_⟩
    rintro ⟨p,hp,no⟩
    obtain ⟨q,qb,qm⟩ := bound (ap.trans l) (X := insert (p 0) S) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|t
      · exact hp 0
      · obtain ⟨i,rfl⟩ := sur _ t
        exact bd i)
    obtain ⟨z,qz,zb,rz⟩ := R3FirstLaws.third_target_rowOne_cofinal h (by decide) (by decide)
      le_rfl l r q qb
    have wz : ∀ i, w i ≤ z := fun i =>
      (qm _ (Finset.mem_insert_of_mem (mem i))).trans qz.le
    refine no ⟨fun _ => z,fun _ => zb, (ev w p (fun _ => z)).mpr ⟨(qm _ (Finset.mem_insert_self _ _)).trans_lt qz,
        rfl,fun i => ⟨fun _ => rfl,?_,?_⟩⟩⟩
    · exact fun ri => rowOne_between h (by decide) (wz i) (presented_row_le h (by decide) rz) ri
    · exact fun ri => R3FirstLaws.row_succ_respects h one_pos (by decide) (by decide)
        (wz i) ri rz
  obtain ⟨t,ht,no⟩ := tr.mpr big
  have cof (p : O) (hp : p < a) : ∃ z < a, p < z ∧ diagOf R (· ≤ 3) false 3 t = D ∧
        ∀ i, (w i < a → t i = w i) ∧ (R 1 (w i) b → R 1 (t i) z) ∧
          (R 2 (w i) b → R 2 (t i) z) := by
    have ex : sigma R (· ≤ 3) false a P [1] (push 1 (fun _ => p) (push m t v)) :=
      Classical.byContradiction fun neg => no ⟨fun _ => p,fun _ => hp,neg⟩
    obtain ⟨z,hz,ok⟩ := ex
    exact ⟨z 0,hz 0,(ev t (fun _ => p) z).mp ok⟩
  obtain ⟨_,_,_,dg,fix⟩ := cof 0 ap
  obtain ⟨g,ge,iso⟩ := finIso_of_diagOf_eq (N := 3) (fun _ h => h) dg.symm
  have img : Finset.univ.image w = S := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨by rintro ⟨i,rfl⟩; exact mem i, sur x⟩
  rw [img] at iso
  refine ⟨g,⟨?_, ⟨fun _ hi _ hj ij => (iso.lt_iff hi hj).mp ij,
    fun i hi j hj k _ kn ij => (iso.row_iff k kn i hi j hj).mp ij⟩⟩,?_⟩
  · intro x hx'
    obtain ⟨i,rfl⟩ := sur x (Finset.mem_union_left _ hx')
    exact (ge i).trans ((fix i).1 (hx _ hx'))
  · intro y hy'
    obtain ⟨i,rfl⟩ := sur y (Finset.mem_union_right _ hy')
    rw [ge]
    refine ⟨ht i, fun r => Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne h
      (by decide) (ht i) ?_, fun r => Walls3GeneralCofinalReflection.rowTwo_of_cofinal_rowTwo_N h
      (by decide) (ht i) ?_⟩
    · intro p hp
      obtain ⟨z,hz,l,_,ok⟩ := cof p hp
      exact ⟨z,l,hz,(ok i).2.1 r⟩
    · intro p hp
      obtain ⟨z,hz,l,_,ok⟩ := cof p hp
      exact ⟨z,l,hz,(ok i).2.2 r⟩


/-- A new row-three edge forces a strict crossing. In the first case
the crossing misses row one at its middle point. In the second case
it misses row two there. Both occur in the original diagram. -/
def Crosses (R : Rows) (U : Finset O) (a b : O) : Prop :=
  ∃ c ∈ U, b < c ∧ ((R 2 a c ∧ ¬ R 1 b c) ∨ (R 3 a c ∧ ¬ R 2 b c))

theorem crossing_three (m : Minimal R 3 U f) (up : UpgradesRowK R 3 U f) :
    ∃ a ∈ U, ∃ b ∈ U, a < b ∧ R 2 a b ∧ ¬ R 3 a b ∧ R 3 (f a) (f b) ∧ Crosses R U a b ∧
      ∀ i ∈ U, i < b → R 3 (f a) (f i) → R 3 a i := by
  obtain ⟨a,ha,t,ht,nt,rt⟩ := up
  let S := U.filter (fun j => ¬ R 3 a j ∧ R 3 (f a) (f j))
  have ne : S.Nonempty := ⟨t,Finset.mem_filter.mpr ⟨ht,nt,rt⟩⟩
  let b := S.min' ne
  obtain ⟨hb,nb,rb⟩ := Finset.mem_filter.mp (S.min'_mem ne)
  have mon : StrictMonoOn f U := m.1.1
  have ab : a < b := lt_of_le_of_ne ((mon.le_iff_le ha hb).mp
    (presented_row_le h le_rfl rb)) (by
      intro e
      apply nb
      rw [e]
      exact RnHardWall.rows_refl_of_allowed h (by decide) le_rfl _)
  have ab2 := row_two_exact h (by decide) m ha hb ab
    (presented_row_down h (by decide : 2 ≤ 3) le_rfl (by decide) rb)
  refine ⟨a,ha,b,hb,ab,ab2,nb,rb,?_,fun i hi ib ri =>
    Classical.byContradiction fun ni => ib.not_ge
      (S.min'_le _ (Finset.mem_filter.mpr ⟨hi,ni,ri⟩))⟩
  by_contra nx
  let B := fun i => a ≤ i ∧ i < b
  let X := (U.filter (· < a)).image f
  let Y := (U.filter B).image f
  have hx : ∀ t ∈ X, t < f a := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,ia⟩ := Finset.mem_filter.mp h
    exact mon hi ha ia
  have hy : ∀ t ∈ Y, f a ≤ t ∧ t < f b := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,ai,ib⟩ := Finset.mem_filter.mp h
    exact ⟨mon.monotoneOn ha hi ai,mon hi hb ib⟩
  have my : ∀ i ∈ U, B i → f i ∈ Y :=
    fun _ hi bi => Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hi,bi⟩)
  obtain ⟨g,c,bd⟩ := linked h (mon ha hb ab) rb hx hy ⟨_,my a ha ⟨le_rfl,ab⟩⟩
  refine move h m a a B ha ⟨le_rfl,ab⟩ (fun _ h => h.1)
    (fun _ _ _ _ h aj ji => ⟨aj,ji.trans_lt h.2⟩) g (fun _ _ _ _ h l => (l.not_ge h).elim)
    (by convert c using 1; ext; simp [Y]) (fun _ hi bi => (bd _ (my _ hi bi)).1) ?_ ?_
  · intro i hi j hj ia bj
    have mi : f i ∈ X := Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hi,ia⟩)
    have u := c.cov.1 _ (Finset.mem_union_left _ mi) _ (Finset.mem_union_right _ (my j hj bj))
      (mon hi hj (ia.trans_le bj.1))
    rwa [c.fix _ mi] at u
  · intro i hi j hj bi nj q qp qn ij
    have bj := le_of_not_gt fun jb => nj ⟨bi.1.trans (presented_row_le h qn ij),jb⟩
    have ib := rowOne_between h (by decide) bi.2.le bj (presented_row_down h (by decide) qn qp ij)
    have ai2 : R 2 a i := R3FirstLaws.row_succ_respects h one_pos (by decide) (by decide)
      bi.1 ab2 ib
    have links := (bd _ (my i hi bi)).2
    rcases eq_or_lt_of_le qp with e|l
    · subst q
      exact presented_row_trans h (by decide) (links.1 (m.1.2 _ hi _ hb 1 le_rfl (by decide) ib))
        (m.1.2 _ ha _ hj 1 le_rfl (by decide) (presented_row_trans h (by decide)
          (presented_row_down h (by decide) (by decide : 2 ≤ 3) (by decide) ai2) ij))
    have ij2 := presented_row_down h (by decide : 2 ≤ 3) qn l ij
    have aj2 := presented_row_trans h (by decide) ai2 ij2
    have bj1 : R 1 b j := by
      by_contra no
      exact nx ⟨j,hj,lt_of_le_of_ne bj (fun e => no (e ▸
        RnHardWall.rows_refl_of_allowed h one_pos (by decide) _)),Or.inl ⟨aj2,no⟩⟩
    have ib2 : R 2 i b := R3FirstLaws.row_succ_respects h one_pos (by decide) (by decide)
      bi.2.le ij2 bj1
    rcases (show q = 2 ∨ q = 3 by omega) with rfl|rfl
    · exact presented_row_trans h (by decide) (links.2 (m.1.2 _ hi _ hb 2 (by decide) (by decide) ib2))
        (m.1.2 _ ha _ hj 2 (by decide) (by decide) aj2)
    have ai3 : R 3 a i := by
      have u : R 3 (f a) (f i) := R3FirstLaws.row_succ_respects h (i := 2)
        (by decide) (by decide) (by decide) (mon.monotoneOn ha hi bi.1) rb
          (m.1.2 _ hi _ hb 2 (by decide) (by decide) ib2)
      exact Classical.byContradiction fun ni => bi.2.not_ge (S.min'_le _ (Finset.mem_filter.mpr
        ⟨hi,ni,u⟩))
    have aj3 := presented_row_trans h le_rfl ai3 ij
    have nbj : ¬ R 2 b j := fun bj2 => nb (R3FirstLaws.row_succ_respects h (i := 2)
      (by decide) (by decide) (by decide) ab.le aj3 bj2)
    exact (nx ⟨j,hj,lt_of_le_of_ne bj (fun e => nbj (e ▸
      RnHardWall.rows_refl_of_allowed h (by decide) (by decide) _)),Or.inr ⟨aj3,nbj⟩⟩).elim


/-- Push cofinal linked copies up through a row-three edge. A predecessor
p of the new endpoint can be named even when it lies above the old one. -/
private theorem fork {a b c p q : O} (l : a < b) (r : R 3 a b)
    (ac : a < c) (rc : R 2 a c) (pb : p < b) (pr : R 2 p b) (qb : q < b)
    {X Y : Finset O} (hx : ∀ x ∈ X, x < a) (hy : ∀ y ∈ Y, a ≤ y ∧ y < c)
    (ne : Y.Nonempty) :
    ∃ g, Copy R 3 X Y g ∧ ∀ y ∈ Y, q < g y ∧ g y < b ∧
      (R 1 y c → R 1 (g y) b) ∧ (R 2 a y → R 2 p (g y)) := by
  let S := X ∪ Y
  let m := S.card
  have mp : 0 < m := Finset.card_pos.mpr (ne.mono Finset.subset_union_right)
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w : Fin m → O := fun i => (e i).1
  have mem : ∀ i, w i ∈ S := fun i => (e i).2
  have sur : ∀ x ∈ S, ∃ i, w i = x := fun x hx => ⟨e.symm ⟨x,hx⟩, by simp [w]⟩
  have ap : 0 < a := (strict_row_source_isLimit h (by decide) (by decide : 3 ≤ 3) l r).bot_lt
  let v : ℕ → O := fun j => if t : j < m then
    if w ⟨j,t⟩ < a then w ⟨j,t⟩ else 0 else 0
  have hv : ∀ i < m, v i < a := by
    intro i hi
    simp only [v,hi,dite_true]
    split <;> assumption
  let D := diagOf R (· ≤ 3) false 3 w
  let cond : Fin m → Matrix := fun i =>
    .conj (if w i < a then .eqn (i.val+1) (m+i.val+3) else matLt (m+2) (i.val+1))
      (.conj (if R 1 (w i) c then .row 1 (i.val+1) 0 else .eqn 0 0)
             (if R 2 a (w i) then .row 2 (m+1) (i.val+1) else .eqn 0 0))
  obtain ⟨j,_,jm⟩ := Finset.exists_max_image Finset.univ w
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨⟨0,mp⟩,Finset.mem_univ _⟩)
  let P : OriginalProblems.Patterns.Matrix := matImp
    (.conj (matLt (j.val+1) 0) (.row 2 (m+1) 0))
    (.conj (remapVar (· + 1) (diagMatrix D))
      (matConjList (.eqn 0 0) ((List.finRange m).map cond)))
  have scope : P.inScope ([2,m,1].sum + m) := by
    refine matImp_inScope ⟨matLt_inScope (by simp; omega) (by simp),
      by simp [Matrix.inScope]; omega⟩ ⟨?_,?_⟩
    · exact inScope_remapVar (m := m) (by simp; intros; omega) _ (diagMatrix_inScope mp D)
    · refine matConjList_inScope (by simp [Matrix.inScope]) _ ?_
      intro u hu
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      dsimp only [cond]
      split_ifs <;> simp [matLt,Matrix.inScope] <;> omega
  have ev (d : Fin 2 → O) (t : Fin m → O) (z : Fin 1 → O) :
      P.eval R (· ≤ 3) false (push 1 z (push m t (push 2 d v))) ↔
      (t j < z 0 ∧ R 2 (d 0) (z 0) →
       diagOf R (· ≤ 3) false 3 t = D ∧ ∀ i,
        (if w i < a then t i = w i else d 1 < t i) ∧
        (R 1 (w i) c → R 1 (t i) (z 0)) ∧ (R 2 a (w i) → R 2 (d 0) (t i))) := by
    let u := push 1 z (push m t (push 2 d v))
    have ut (i : Fin m) : u (i.val+1) = t i := by simp [u,push,i.isLt]
    have uv (i : Fin m) (hi : w i < a) : u (m+i.val+3) = w i := by
      simp [u,push,v,show ¬ m+i.val+2 < m by omega,
        show m+i.val+2-m = i.val+2 by omega,i.isLt,hi]
    have up : u (m+1) = d 0 := by simp [u,push]
    have uq : u (m+2) = d 1 := by simp [u,push]
    have uz : u 0 = z 0 := rfl
    rw [matImp_eval]
    refine imp_congr ?_ ?_
    · change (_ ∧ _) ↔ _
      rw [matLt_eval]
      change (u (j.val+1) < u 0 ∧ 2 ≤ 3 ∧ R 2 (u (m+1)) (u 0)) ↔ _
      rw [up,uz,ut j]
      simp
    · change (_ ∧ _) ↔ _
      rw [eval_remapVar,diagMatrix_eval_iff,matConjList_eval]
      have eq : (fun i : Fin m => (u ∘ (· + 1)) i.val) = t := funext ut
      change (diagOf R (· ≤ 3) false 3 (fun i : Fin m => (u ∘ (· + 1)) i.val) = D ∧
        u 0 = u 0 ∧ ∀ q ∈ (List.finRange m).map cond, q.eval R (· ≤ 3) false u) ↔ _
      rw [eq]
      simp only [List.forall_mem_map, List.mem_finRange, forall_const,true_and]
      apply and_congr Iff.rfl
      apply forall_congr'
      intro i
      dsimp only [cond]
      by_cases hi : w i < a <;> by_cases hj : R 1 (w i) c <;>
        by_cases hk : R 2 a (w i) <;> simp [matLt_eval,Matrix.eval,ut,uz,up,uq,hi,hj,hk,uv]
  have tr := ((h.2 3 (by decide) le_rfl a b).mp r).2 [2,m,1] (by simp) m P scope v hv
  have small : ¬ sigma R (· ≤ 3) false a P [2,m,1] v := by
    rintro ⟨d,hd,no⟩
    by_cases pred : R 2 (d 0) a
    swap
    · obtain ⟨s,sa,gap⟩ := Walls3GeneralCofinalReflection.rowTwo_gap_of_not_rowTwo h
        (by decide) (hd 0) pred
      refine no ⟨fun _ => s,fun _ => sa,?_⟩
      rintro ⟨z,hz,bad⟩
      exact bad ((ev d (fun _ => s) z).mpr fun e => (gap _ e.1 (hz 0) e.2).elim)
    let A := insert (d 0) X
    have ha : ∀ x ∈ A, x < a := by
      intro x hx'
      rcases Finset.mem_insert.mp hx' with rfl|m
      · exact hd 0
      · exact hx x m
    obtain ⟨Z,k,lo,fix,iso,link⟩ := wilken_lemma_21_12_part2 h (by decide) (by decide)
      (N := 3) (fun _ h => h) ac rc A Y ha hy (d 1) (hd 1)
    obtain ⟨g,cg,inv⟩ := inverse_copy Finset.subset_union_left fix iso
    have sw : ∀ i, w i ∈ A ∪ Y := fun i => (Finset.mem_union.mp (mem i)).elim
      (fun t => Finset.mem_union_left _ (Finset.mem_insert_of_mem t)) (Finset.mem_union_right _)
    have sm : ∀ i, g (w i) ∈ A ∪ Z ∧ k (g (w i)) = w i := by
      intro i
      rcases Finset.mem_union.mp (sw i) with m|m
      · rw [cg.fix _ m,fix _ m]
        exact ⟨Finset.mem_union_left _ m,rfl⟩
      · exact inv _ m
    have ym (i) (ai : ¬ w i < a) : g (w i) ∈ Z :=
      (Finset.mem_union.mp (sm i).1).resolve_left fun t => ai (by
        have e := (fix _ t).symm.trans (sm i).2
        exact e ▸ ha _ t)
    let t := g ∘ w
    have low : ∀ i, t i < a := fun i => (Finset.mem_union.mp (sm i).1).elim
      (ha _) (fun m => (lo _ m).2)
    refine no ⟨t,low,?_⟩
    rintro ⟨z,hz,bad⟩
    apply bad
    apply (ev d t z).mpr
    rintro ⟨tj,rz⟩
    refine ⟨?_,fun i => ⟨?_,?_,?_⟩⟩
    · dsimp only [D,diagOf]
      congr 1
      · funext i j
        apply decide_eq_decide.mpr
        simpa only [t,Function.comp_apply,(sm i).2,(sm j).2] using iso.le_iff _ (sm i).1 _ (sm j).1
      · funext k i j
        apply decide_eq_decide.mpr
        apply and_congr_right
        intro hk
        simpa only [t,Function.comp_apply,(sm i).2,(sm j).2] using iso.row_iff _ hk _ (sm i).1 _ (sm j).1

    · split
      · rename_i lt
        have wi := (Finset.mem_union.mp (mem i)).resolve_right fun y => lt.not_ge (hy _ y).1
        exact cg.fix _ (Finset.mem_insert_of_mem wi)
      · rename_i ai
        exact (lo _ (ym _ ai)).1
    · intro ri
      have ta : R 1 (t i) a := by
        by_cases lt : w i < a
        · have wi := (Finset.mem_union.mp (mem i)).resolve_right fun y => lt.not_ge (hy _ y).1
          simp only [t, Function.comp_apply, cg.fix _ (Finset.mem_insert_of_mem wi)]
          exact rowOne_between h (by decide) lt.le ac.le ri
        · exact (link _ (ym _ lt)).mpr (by rwa [(sm i).2])
      have le : t i ≤ t j := (iso.le_iff _ (sm i).1 _ (sm j).1).mpr
        (by rw [(sm i).2,(sm j).2]; exact jm i (Finset.mem_univ _))
      exact rowOne_between h (by decide) (le.trans tj.le) (hz 0).le ta
    · intro ri
      have md : d 0 ∈ A := Finset.mem_insert_self _ _
      have e := cg.cov.2 _ (Finset.mem_union_left _ md) _ (sw i) 2 (by decide) (by decide)
        (presented_row_trans h (by decide) pred ri)
      rwa [cg.fix _ md] at e

  let d : Fin 2 → O := ![p,q]
  have hd : ∀ i, d i < b := by intro i; fin_cases i <;> assumption
  have ex : sigma R (· ≤ 3) false b P [m,1] (push 2 d v) :=
    Classical.byContradiction fun neg => small (tr.mpr ⟨d,hd,neg⟩)
  obtain ⟨t,ht,no⟩ := ex
  have cof (u : O) (hu : u < b) : ∃ z < b, u < z ∧ diagOf R (· ≤ 3) false 3 t = D ∧
       ∀ i, (if w i < a then t i = w i else q < t i) ∧
        (R 1 (w i) c → R 1 (t i) z) ∧ (R 2 a (w i) → R 2 p (t i)) := by
    obtain ⟨z,lz,zb,rz⟩ := R3FirstLaws.third_target_rowOne_cofinal h (by decide) (by decide)
      le_rfl l r (max (max u p) (t j)) (max_lt (max_lt hu pb) (ht j))
    have ok : P.eval R (· ≤ 3) false (push 1 (fun _ => z) (push m t (push 2 d v))) :=
      Classical.byContradiction fun neg => no ⟨fun _ => z,fun _ => zb,neg⟩
    have pz := ((le_max_right u p).trans (le_max_left _ (t j))).trans lz.le
    exact ⟨z,zb,((le_max_left u p).trans (le_max_left _ (t j))).trans_lt lz,
      (ev d t (fun _ => z)).mp ok ⟨(le_max_right _ _).trans_lt lz,
        R3FirstLaws.row_succ_respects h one_pos (by decide) (by decide) pz pr rz⟩⟩
  obtain ⟨_,_,_,dg,fix⟩ := cof p pb
  obtain ⟨g,ge,iso⟩ := finIso_of_diagOf_eq (N := 3) (fun _ h => h) dg.symm
  have img : Finset.univ.image w = S := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨by rintro ⟨i,rfl⟩; exact mem i, sur x⟩
  rw [img] at iso
  refine ⟨g,⟨?_, ⟨fun _ hi _ hj ij => (iso.lt_iff hi hj).mp ij,
    fun i hi j hj k _ kn ij => (iso.row_iff k kn i hi j hj).mp ij⟩⟩,?_⟩
  · intro x hx'
    obtain ⟨i,rfl⟩ := sur x (Finset.mem_union_left _ hx')
    exact (ge i).trans (by simpa only [if_pos (hx _ hx')] using (fix i).1)
  · intro y hy'
    obtain ⟨i,rfl⟩ := sur y (Finset.mem_union_right _ hy')
    rw [ge]
    refine ⟨by simpa only [if_neg (hy _ hy').1.not_gt] using (fix i).1,
      ht i,fun ri => Walls3GeneralCofinalReflection.rowOne_of_cofinal_rowOne h
        (by decide) (ht i) ?_, (fix i).2.2⟩
    intro u hu
    obtain ⟨z,hz,l,_,ok⟩ := cof u hu
    exact ⟨z,l,hz,(ok i).2.1 ri⟩

/-- The required row-three edge a to c and row-two edge w to z
strictly interleave. The spurious edge is a to b. -/
def Interleaved (R : Rows) (U : Finset O) (a b : O) : Prop :=
  ∃ w ∈ U, ∃ c ∈ U, ∃ z ∈ U, a < b ∧ b ≤ w ∧ w < c ∧ c < z ∧
    R 2 a b ∧ ¬ R 3 a b ∧ R 3 a c ∧ R 2 w z ∧ R 1 b z ∧ ¬ R 1 c z ∧ ¬ R 3 a w ∧
    ∃ v ∈ U, b < v ∧ R 2 b v

private theorem escape (m : Minimal R 3 U f) {a b D : O} (ha : a ∈ U) (hb : b ∈ U)
    (ab : a < b) (ab2 : R 2 a b) (nb : ¬ R 3 a b) (rb : R 3 (f a) (f b))
    (first : ∀ i ∈ U, i < b → R 3 (f a) (f i) → R 3 a i)
    (bd0 : f b < D) (aD : R 2 (f a) D)
    (early : ∀ j ∈ U, b < j → R 3 a j → D ≤ f j) :
    ∃ i ∈ U, ∃ j ∈ U, b ≤ i ∧ f i < D ∧ D ≤ f j ∧ R 1 b j ∧ R 2 i j := by
  have mon : StrictMonoOn f U := m.1.1
  let B := fun i => R 1 b i ∧ f i < D
  have start : ∀ i, B i → b ≤ i := fun _ t => presented_row_le h (by decide) t.1
  have bb : B b := ⟨RnHardWall.rows_refl_of_allowed h one_pos (by decide) _,bd0⟩
  have not3 : ∀ j ∈ U, B j → ¬ R 3 a j := by
    intro j hj bj r
    have lt := lt_of_le_of_ne (start _ bj) (fun e => nb (e.symm ▸ r))
    exact bj.2.not_ge (early j hj lt r)
  let L := U.filter fun i => i < b ∧ R 2 i b
  have ln : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,ab,ab2⟩⟩
  let p := L.max' ln
  obtain ⟨hp,pb,pr⟩ := Finset.mem_filter.mp (L.max'_mem ln)
  let X := (U.filter (· < a)).image f
  let Y := (U.filter B).image f
  have hx : ∀ t ∈ X, t < f a := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,ia⟩ := Finset.mem_filter.mp h
    exact mon hi ha ia
  have hy : ∀ t ∈ Y, f a ≤ t ∧ t < D := by
    intro t ht
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi,bi⟩ := Finset.mem_filter.mp h
    exact ⟨(mon ha hi (ab.trans_le (start i bi))).le,bi.2⟩
  have my : ∀ i ∈ U, B i → f i ∈ Y :=
    fun _ hi bi => Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hi,bi⟩)
  obtain ⟨q,qb,hiQ⟩ := bound (zero_le.trans_lt (mon ha hb ab))
    (X := (U.filter (· < b)).image f) (by
      intro t ht
      obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hi,l⟩ := Finset.mem_filter.mp h
      exact mon hi hb l)
  obtain ⟨g,cp,bd⟩ := fork h (mon ha hb ab) rb ((mon ha hb ab).trans bd0)
    aD (mon hp hb pb)
    (m.1.2 _ hp _ hb 2 (by decide) (by decide) pr) qb hx hy ⟨_,my b hb bb⟩
  by_contra no
  refine move h m a b B hb bb start (fun _ hi _ hj bi l u =>
    ⟨rowOne_between h (by decide) l u bi.1,(mon.monotoneOn hj hi u).trans_lt bi.2⟩)
    g ?_ (by convert cp using 1; ext; simp [Y])
    (fun i hi bi => (bd _ (my i hi bi)).2.1)
    (fun _ hi _ hj ib bj => (hiQ _ (Finset.mem_image_of_mem f
      (Finset.mem_filter.mpr ⟨hi,ib⟩))).trans_lt (bd _ (my _ hj bj)).1) ?_
  · intro i hi j hj ai ib bj k kp kn ij
    have ij2 := presented_row_down h (by decide : 2 ≤ 3) kn kp ij
    have ib2 : R 2 i b := R3FirstLaws.row_succ_respects h one_pos (by decide) (by decide)
      ib.le ij2 bj.1
    have ai3 := first i hi ib (R3FirstLaws.row_succ_respects h (i := 2)
      (by decide) (by decide) le_rfl (mon.monotoneOn ha hi ai) rb
        (m.1.2 _ hi _ hb 2 (by decide) (by decide) ib2))
    rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
    · have ip : i ≤ p := L.le_max' _ (Finset.mem_filter.mpr ⟨hi,ib,ib2⟩)
      have ip2 := R3FirstLaws.rowTwo_preds_related h (by decide) (by decide) ip ib2 pr
      have aj2 := presented_row_down h (by decide : 2 ≤ 3) le_rfl (by decide) ai3
      exact presented_row_trans h (by decide) (m.1.2 _ hi _ hp 2 (by decide) (by decide) ip2)
        ((bd _ (my j hj bj)).2.2.2 (m.1.2 _ ha _ hj 2 (by decide) (by decide)
          (presented_row_trans h (by decide) aj2 ij2)))
    · exact (not3 j hj bj (presented_row_trans h le_rfl ai3 ij)).elim
  · intro i hi j hj bi nj k kp kn ij
    have ij1 := presented_row_down h (by decide : 1 ≤ 3) kn kp ij
    have bj := presented_row_trans h (by decide) bi.1 ij1
    have cj := le_of_not_gt fun jc => nj ⟨bj,jc⟩
    rcases eq_or_lt_of_le kp with e|lt
    · subst k
      exact presented_row_trans h (by decide) ((bd _ (my i hi bi)).2.2.1
        (rowOne_between h (by decide) bi.2.le cj (m.1.2 _ hi _ hj 1 le_rfl (by decide) ij1)))
        (m.1.2 _ hb _ hj 1 le_rfl (by decide) bj)
    exact (no ⟨i,hi,j,hj,start i bi,bi.2,cj,bj,presented_row_down h (by decide) kn lt ij⟩).elim

theorem interleaved_of_upgrade (m : Minimal R 3 U f) (up : UpgradesRowK R 3 U f) :
    ∃ a ∈ U, ∃ b ∈ U, R 3 (f a) (f b) ∧ Interleaved R U a b := by
  obtain ⟨a,ha,b,hb,ab,ab2,nb,rb,cr,first⟩ := crossing_three h m up
  refine ⟨a,ha,b,hb,rb,?_⟩
  let S := U.filter fun i => b < i ∧ R 2 a i ∧ (¬ R 1 b i ∨ R 3 a i)
  have ne : S.Nonempty := by
    obtain ⟨i,hi,l,alt⟩ := cr
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,l,?_⟩⟩
    rcases alt with e|e
    · exact ⟨e.1,Or.inl e.2⟩
    · exact ⟨presented_row_down h (by decide) le_rfl (by decide) e.1,Or.inr e.1⟩
  let c := S.min' ne
  obtain ⟨hc,bc,ac2,alt⟩ := Finset.mem_filter.mp (S.min'_mem ne)
  have mon : StrictMonoOn f U := m.1.1
  have early : ∀ j ∈ U, b < j → R 3 a j → f c ≤ f j := by
    intro j hj bj r
    exact mon.monotoneOn hc hj (S.min'_le _ (Finset.mem_filter.mpr ⟨hj,bj,
      presented_row_down h (by decide) le_rfl (by decide) r, Or.inr r⟩))
  obtain ⟨i,hi,j,hj,bi,fic,fcj,bj,ij2⟩ := escape h m ha hb ab ab2 nb rb first
    (mon hb hc bc) (m.1.2 _ ha _ hc 2 (by decide) (by decide) ac2) early
  have ic := (mon.lt_iff_lt hi hc).mp fic
  have cj := (mon.le_iff_le hc hj).mp fcj
  have bc1 := rowOne_between h (by decide) bc.le cj bj
  have ac3 := alt.resolve_left (not_not.mpr bc1)
  have ncj : ¬ R 1 c j := by
    intro cj1
    have ic2 : R 2 i c := R3FirstLaws.row_succ_respects h one_pos (by decide) (by decide)
      ic.le ij2 cj1
    have ai3 := R3FirstLaws.row_succ_respects h (i := 2) (by decide) (by decide)
      le_rfl (ab.le.trans bi) ac3 ic2
    exact fic.not_ge (early i hi (lt_of_le_of_ne bi (fun e => nb (e.symm ▸ ai3))) ai3)
  have ltj := lt_of_le_of_ne cj (fun e => ncj (e ▸
    RnHardWall.rows_refl_of_allowed h one_pos (by decide) _))
  refine ⟨i,hi,c,hc,j,hj,ab,bi,ic,ltj,ab2,nb,ac3,ij2,bj,ncj,
    fun r => fic.not_ge (early i hi (lt_of_le_of_ne bi (fun e => nb (e.symm ▸ r))) r),?_⟩
  -- Now take the first actual target above the image of b, even if it
  -- has no preimage. Any escaping source strictly above b would reflect
  -- this target to a smaller one with the same parameter.
  let V : Set O := {t | f b < t ∧ R 3 (f a) t}
  have vn : V.Nonempty := ⟨f c,mon hb hc bc,m.1.2 _ ha _ hc 3 (by decide) le_rfl ac3⟩
  let D := Ordinal.lt_wf.min V vn
  have vd : f b < D ∧ R 3 (f a) D := Ordinal.lt_wf.min_mem V vn
  have least : ∀ t, f b < t → R 3 (f a) t → D ≤ t := fun t l u =>
    le_of_not_gt (Ordinal.lt_wf.not_lt_min V (show t ∈ V from ⟨l,u⟩))
  obtain ⟨u,hu,v,hv,bu,ud,dv,_,uv⟩ := escape h m ha hb ab ab2 nb rb first vd.1
    (presented_row_down h (by decide) le_rfl (by decide) vd.2)
    (fun t ht bt at3 => least _ (mon hb ht bt) (m.1.2 _ ha _ ht 3 (by decide) le_rfl at3))
  have ult := (mon.lt_iff_lt hu hv).mp (ud.trans_le dv)
  rcases bu.eq_or_lt with e|bl
  · subst u
    exact ⟨v,hv,ult,uv⟩
  have lt : D < f v := by
    refine lt_of_le_of_ne dv ?_
    intro eq
    have au := R3FirstLaws.row_succ_respects h (i := 2) (by decide) (by decide) le_rfl
      (mon ha hu (ab.trans_le bu)).le (show R 3 (f a) (f v) from eq ▸ vd.2)
      (m.1.2 _ hu _ hv 2 (by decide) (by decide) uv)
    exact ud.not_ge (least _ (mon hb hu bl) au)
  have low := mon hb hu bl
  obtain ⟨g,cp,bd⟩ := down h (by decide) (mon hu hv ult)
    (m.1.2 _ hu _ hv 2 (by decide) (by decide) uv)
    (X := {f a}) (Y := {D}) (by simpa using mon ha hu (ab.trans bl))
    (by simpa using And.intro ud.le lt) low
  have links := cp.cov.2 (f a) (by simp) D (by simp) 3 (by decide) le_rfl vd.2
  rw [cp.fix _ (Finset.mem_singleton_self _)] at links
  have lowD := bd D (Finset.mem_singleton_self _)
  exact ((lowD.2.1.trans ud).not_ge (least _ lowD.1 links)).elim

theorem exact_unless_interleaved (m : Minimal R 3 U f) :
    IsIsoOnN R 3 U f ∨ ∃ a ∈ U, ∃ b ∈ U, R 3 (f a) (f b) ∧ Interleaved R U a b := by
  by_cases iso : IsIsoOnN R 3 U f
  · exact Or.inl iso
  obtain ⟨k,kp,kn,u⟩ := (not_isIsoOnN_iff_exists_upgradesRowK m.1).mp iso
  rcases kn.eq_or_lt with e|l
  · subst k
    exact Or.inr (interleaved_of_upgrade h m u)
  · obtain ⟨i,hi,j,hj,no,r⟩ := u
    exact (no (((exact_through_two h (by decide) m).2 i hi j hj k kp
      (by omega)).mp r)).elim
end Three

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

/-- A check on the method. The finite proof for level two does not
need a coordinate description of the order-two hierarchy. -/
theorem two_by_repair : HardWallConverseN 2 := by
  by_contra no
  obtain ⟨_,_,bad⟩ := exists_leastNonPosWall_of_not_hardWallConverseN (by decide) no
  obtain ⟨_,_,_,_,_,_,iso,niso⟩ := compressed_witness (presents_canon _ _) le_rfl bad
  exact niso iso

/-- A failure of WALLS3 forces a signed minimum with strictly interleaved
row-three and row-two edges, even after truncation to the absorbed band.
Every minimal compression into the root must add a third edge of this form. -/
theorem walls3_obstruction (no : ¬ HardWallConverseN 3) :
    let T := canon (· ≤ 3) false
    ∃ H < coreBoundN 3, IsLeastNonPosWall T 3 H ∧
      ∃ Y : Finset O, SignedTopMinimal T 3 Y H ∧
        (∀ y ∈ Y, prevWallSup T H * ω ≤ y) ∧
        (∃ g, Minimal T 3 Y g ∧ ∀ y ∈ Y, g y < prevWallSup T H) ∧
        ∀ g, Minimal T 3 Y g → g H < H → IsIsoOnN T 2 Y g ∧
          ∃ a ∈ Y, ∃ b ∈ Y, T 3 (g a) (g b) ∧ Interleaved T Y a b := by
  intro T
  have h : presents (· ≤ 3) false T := presents_canon _ _
  obtain ⟨H,lt,bad⟩ := exists_leastNonPosWall_of_not_hardWallConverseN (by decide) no
  obtain ⟨Y,top,lo,f,m,bd,_,_⟩ := compressed_witness h (by decide) bad
  refine ⟨H,lt,bad,Y,top,lo,⟨f,m,bd⟩,fun g mg gl =>
    ⟨exact_through_two h (by decide) mg,?_⟩⟩
  exact (exact_unless_interleaved h mg).resolve_left (fun iso => gl.not_ge (top.2.2 g iso))

end LogicUnity.CrossRepo.Walls3CoverRepair

#print axioms LogicUnity.CrossRepo.Walls3CoverRepair.exists_minimal_below
#print axioms LogicUnity.CrossRepo.Walls3CoverRepair.exact_through_two
#print axioms LogicUnity.CrossRepo.Walls3CoverRepair.interleaved_of_upgrade
#print axioms LogicUnity.CrossRepo.Walls3CoverRepair.two_by_repair
#print axioms LogicUnity.CrossRepo.Walls3CoverRepair.walls3_obstruction
