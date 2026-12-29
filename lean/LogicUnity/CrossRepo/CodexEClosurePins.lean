import LogicUnity.CrossRepo.CodexEClosureAbsorption
import LogicUnity.CrossRepo.CodexEClosureBarriers

/-! ## Short -/

/-!
# Reach in the first ω² points

A finite test through t+1 forces the lower bound t using only order and
width-zero rows. Those tests fix every proper coordinate in a row through
w+1 at a limit w and exclude a left roof below w with a right roof at or
above w. This permits copying w below itself. At ω² the copy may use an
earlier positive limit and its successor, giving reach through ω²+2.
-/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins
open JointPinsCoreHardWalls (reach_refl reach_le)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal

variable {t w p q a b : Point} {F : Finset Point} {f : Point → Point}

/-- A reach-only test for a point through at most its immediate successor. -/
private def ShortTest (t : Point) : Prop :=
  ∃ F : Finset Point, t ∈ F ∧ 0 ∈ F ∧ (∀ u ∈ F, u ≤ t+1) ∧
    ∀ f : Point → Point, (∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b) →
      (∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b)) → t ≤ f t

private theorem no_short_move {n i : ℕ} {x y : ℕ → Point} (e : E n x y)
    (test : ShortTest (x i)) (hi : i ≤ n) (room : x i + 1 < y n) :
    x i = y i := by
  classical
  obtain ⟨D,X,_,low,guard⟩ := test
  rcases hi.eq_or_lt with rfl|lt
  · obtain ⟨f,r⟩ := e.respond D fun a m => (low _ m).trans_lt room
    have gx := guard f r.mono fun a ha b hb H => r.keep 0 _ _ H fun _ _ => ⟨ha,hb⟩
    exact ((r.bound _ X).not_ge gx).elim
  by_contra ne
  let B := insert (y i) D
  have sub : D ⊆ B := Finset.subset_insert _ _
  have Y : y i ∈ B := Finset.mem_insert_self _ _
  obtain ⟨f,r⟩ := e.respond B (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    exacts [e.shape.right _ _ lt le_rfl,(low _ ha).trans_lt room])
  have gx := guard f (fun a ha b hb => r.mono _ (sub ha) _ (sub hb))
    (fun a ha b hb H => r.keep 0 _ _ H fun _ _ => ⟨sub ha,sub hb⟩)
  exact gx.not_gt ((r.mono _ (sub X) _ Y ((e.shape.le i hi).lt_of_ne ne)).trans_eq
    (r.pin i hi Y))

private theorem short_keep (hw : IsSuccLimit w) (G : ∀ t < w, ShortTest t)
    (low : ∀ a ∈ F, a ≤ w+1)
    (mono : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b)
    (fix : ∀ a ∈ F, a < w → f a = a)
    (high : ∀ a ∈ F, ∀ b ∈ F, w ≤ a → a < b → Reach (f a) (f b))
    (n : ℕ) (x y : ℕ → Point) (e : E n x y) (mem : ∀ i ≤ n, x i ∈ F ∧ y i ∈ F) :
    E n (f ∘ x) (f ∘ y) := by
  have Y := (mem n le_rfl).2
  rcases lt_or_ge (y n) w with yw|wy
  · have lt (i) (hi : i ≤ n) : y i < w := by
      rcases hi.eq_or_lt with rfl|h
      exacts [yw,(e.shape.right _ _ h le_rfl).trans yw]
    exact e.congr (fun i hi => (fix _ (mem i hi).1 ((e.shape.le i hi).trans_lt (lt i hi))).symm)
      (fun i hi => (fix _ (mem i hi).2 (lt i hi)).symm)
  have wx : w ≤ x n := by
    by_contra! lt
    have room : x n + 1 < w := by simpa only [Order.succ_eq_add_one] using hw.succ_lt lt
    exact lt.not_ge (wy.trans_eq (no_short_move e (G _ lt) le_rfl (room.trans_le wy)).symm)
  have same (i) (hi : i < n) : x i = y i := by
    rcases (e.shape.le i hi.le).eq_or_lt with eq|lt
    · exact eq
    have top := e.shape.right _ _ hi le_rfl
    have yi := (covBy_add_one w).le_of_lt (top.trans_le (low _ Y))
    exact no_short_move e (G _ (lt.trans_le yi)) hi.le
      (((covBy_add_one _).ge_of_gt lt).trans_lt top)
  have T : Reach (f (x n)) (f (y n)) := by
    rcases (e.shape.le n le_rfl).eq_or_lt with eq|lt
    · rw [eq]; exact reach_refl _
    exact high _ (mem n le_rfl).1 _ Y wx lt
  cases n with
  | zero =>
    refine E.congr T ?_ ?_ <;> intro i hi <;> obtain rfl := Nat.le_zero.mp hi <;> rfl
  | succ n =>
    have left (i j : ℕ) (ij : i < j) (hj : j ≤ n+1) :=
      mono _ (mem i (ij.le.trans hj)).1 _ (mem j hj).1 (e.shape.left i j ij hj)
    have sh : Shape (n+1) (f ∘ x) (f ∘ y) := by
      refine ⟨left,fun i j ij hj => mono _ (mem i (ij.le.trans hj)).2 _ (mem j hj).2
        (e.shape.right i j ij hj),?_⟩
      intro i hi
      rcases (e.shape.le i hi).eq_or_lt with eq|lt
      · exact (congrArg f eq).le
      exact (mono _ (mem i hi).1 _ (mem i hi).2 lt).le
    refine E_of_reach_between sh (fun i hi => congrArg f (same i (Nat.lt_succ_of_le hi)))
      ?_ le_rfl T
    change f (y n) < f (x (n+1))
    rw [← same n (Nat.lt_succ_self _)]
    exact left _ _ (Nat.lt_succ_self n) le_rfl

private theorem short_copy (hw : IsSuccLimit w) (G : ∀ t < w, ShortTest t)
    (wt : w < t) (tw : t ≤ w+1+1)
    (choose : ∀ a < w, ∃ p, a < p ∧ p < w ∧ (w+1 < t → Reach p (p+1))) :
    Reach w t := by
  classical
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => wt.le⟩,?_⟩
  intro F low
  change ∀ a ∈ F, a < t at low
  let D := insert 0 (F.filter (· < w))
  have ne : D.Nonempty := ⟨0,by simp [D]⟩
  have below : D.max' ne < w := by
    rcases Finset.mem_insert.mp (D.max'_mem ne) with eq|m
    · rw [eq]
      exact zero_le.lt_of_ne (Ordinal.isSuccLimit_iff.mp hw).1.symm
    exact (Finset.mem_filter.mp m).2
  obtain ⟨p,mp,pw,hp⟩ := choose _ below
  let g (a : Point) := if a < w then a else if a = w then p else p+1
  have fix (a) (_ : a ∈ F) (h : a < w) : g a = a := if_pos h
  have pre (a) (ha : a ∈ F) (aw : a < w) : a < p :=
    (D.le_max' a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,aw⟩))).trans_lt mp
  have high (a) (ha : a ∈ F) : a ≤ w+1 :=
    (covBy_add_one _).le_of_lt ((low _ ha).trans_le tw)
  have pair (a) (_ : a ∈ F) (b) (hb : b ∈ F) (wa : w ≤ a) (ab : a < b) :
      g a = p ∧ g b = p+1 ∧ w+1 < t := by
    have aw := ((covBy_add_one w).le_of_lt (ab.trans_le (high b hb))).antisymm wa
    have wb := wa.trans_lt ab
    exact ⟨by simp [g,aw],by simp [g,wb.not_gt,wb.ne'],
      ((covBy_add_one _).ge_of_gt wb).trans_lt (low b hb)⟩
  have mono (a) (ha : a ∈ F) (b) (hb : b ∈ F) (ab : a < b) : g a < g b := by
    rcases lt_or_ge a w with aw|wa
    · rw [fix a ha aw]
      rcases lt_or_ge b w with bw|wb
      · rwa [fix b hb bw]
      rw [show g b = if b = w then p else p+1 from if_neg wb.not_gt]
      split
      exacts [pre a ha aw,(pre a ha aw).trans (lt_add_one _)]
    obtain ⟨ga,gb,_⟩ := pair a ha b hb wa ab
    rw [ga,gb]
    exact lt_add_one _
  refine ⟨g,mono,fix,fun _ _ m => (lt_irrefl t (low _ m)).elim,?_,
    short_keep hw G high mono fix ?_⟩
  · intro a ha
    change g a < w
    unfold g
    split
    · assumption
    split
    · exact pw
    simpa only [Order.succ_eq_add_one] using hw.succ_lt pw
  intro a ha b hb wa ab
  obtain ⟨ga,gb,gt⟩ := pair a ha b hb wa ab
  rw [ga,gb]
  exact hp gt

private theorem short_limit_of_tests (hw : IsSuccLimit w) (G : ∀ t < w, ShortTest t) :
    Reach w (w+1) :=
  short_copy hw G (lt_add_one _) (lt_add_one _).le fun a aw =>
    ⟨a+1,lt_add_one _,by simpa only [Order.succ_eq_add_one] using hw.succ_lt aw,
      fun h => (lt_irrefl _ h).elim⟩

private theorem short_band (hw : IsSuccLimit w) (lt : w < ω ^ 2) :
    ∃ p < w, w = p + ω := by
  rw [sq] at lt
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_ne_zero).mp lt)
  obtain ⟨k,hk⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt w omega0_ne_zero)
  have d := Ordinal.div_add_mod w ω
  rw [hn,hk] at d
  cases k with
  | succ k =>
    rw [Nat.cast_succ,← add_assoc] at d
    have e := covBy_add_one (ω * (n : Point) + (k : Point))
    rw [d] at e
    exact (hw.isSuccPrelimit _ e).elim
  | zero =>
    rw [Nat.cast_zero,add_zero] at d
    cases n with
    | zero =>
      rw [Nat.cast_zero,mul_zero] at d
      exact ((Ordinal.isSuccLimit_iff.mp hw).1 d.symm).elim
    | succ n =>
      rw [Nat.cast_succ,mul_add,mul_one] at d
      exact ⟨_,(lt_add_of_pos_right _ omega0_pos).trans_eq d,d.symm⟩

private theorem short_separate (ab : a < b) (R : Reach a b) (pa : p < a) :
    p + ω ≤ a := by
  classical
  have all (k : ℕ) : p + (k : Point) < a := by
    induction k with
    | zero => simpa using pa
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      obtain ⟨g,r⟩ := R.respond {p + (k : Point),a} (by simp [ih.trans ab,ab])
      have same : g (p + (k : Point)) = p + (k : Point) := r.fix _ (by simp) ih
      have h := same.symm.trans_lt (r.mono _ (by simp) _ (by simp) ih)
      exact ((covBy_add_one _).ge_of_gt h).trans_lt (r.bound a (by simp))
  rw [← Ordinal.iSup_natCast,
    (Ordinal.isNormal_add_right p).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n => (all n).le

private theorem short_tests (ht : t < ω ^ 2) : ShortTest t := by
  classical
  induction t using Ordinal.limitRecOn with
  | zero =>
    exact ⟨{0},by simp,by simp,by simp,fun _ _ _ => zero_le⟩
  | add_one t ih =>
    obtain ⟨D,T,O,lo,guard⟩ := ih ((lt_add_one _).trans ht)
    let F := insert (t+1) D
    have sub : D ⊆ F := Finset.subset_insert _ _
    have A : t+1 ∈ F := Finset.mem_insert_self _ _
    refine ⟨F,A,sub O,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      exacts [(lt_add_one _).le,(lo _ hu).trans (lt_add_one _).le]
    intro f mono keep
    have g := guard f (fun _ h _ k => mono _ (sub h) _ (sub k))
      (fun _ h _ k => keep _ (sub h) _ (sub k))
    exact (covBy_add_one _).ge_of_gt (g.trans_lt (mono _ (sub T) _ A (lt_add_one _)))
  | limit w hw ih =>
    have G : ∀ u < w, ShortTest u := fun u uw => ih u uw (uw.trans ht)
    obtain ⟨p,pw,eq⟩ := short_band hw ht
    obtain ⟨D,P,O,lo,guard⟩ := G p pw
    let F := insert w (insert (w+1) D)
    have sub : D ⊆ F := by intro v hv; simp [F,hv]
    have W : w ∈ F := by simp [F]
    have A : w+1 ∈ F := by simp [F]
    refine ⟨F,W,sub O,?_,?_⟩
    · intro u hu
      simp only [F,Finset.mem_insert] at hu
      rcases hu with rfl|rfl|hu
      exacts [(lt_add_one _).le,le_rfl,(lo _ hu).trans
        (((covBy_add_one _).ge_of_gt pw).trans (lt_add_one _).le)]
    intro f mono keep
    have g := guard f (fun _ h _ k => mono _ (sub h) _ (sub k))
      (fun _ h _ k => keep _ (sub h) _ (sub k))
    exact eq.le.trans (short_separate (mono _ W _ A (lt_add_one _))
      (keep _ W _ A (short_limit_of_tests hw G)) (g.trans_lt (mono _ (sub P) _ W pw)))

private theorem short_square : IsSuccLimit (ω ^ 2 : Point) := by
  rw [sq]
  exact Ordinal.isSuccLimit_mul_right omega0_pos isSuccLimit_omega0

/-- A finite test for t below ω² that requires only order and reach. -/
theorem short_guard {t : Point} (ht : t < ω ^ 2) :
    ∃ F : Finset Point, t ∈ F ∧ 0 ∈ F ∧ (∀ u ∈ F, u < ω ^ 2) ∧
      ∀ f : Point → Point, (∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b) →
        (∀ a ∈ F, ∀ b ∈ F, Reach a b → Reach (f a) (f b)) → t ≤ f t := by
  obtain ⟨F,T,O,lo,H⟩ := short_tests ht
  have u : t+1 < ω ^ 2 := by simpa only [Order.succ_eq_add_one] using short_square.succ_lt ht
  exact ⟨F,T,O,fun _ h => (lo _ h).trans_lt u,H⟩

/-- Every positive limit below ω² reaches its successor. -/
theorem short_limit {w : Point} (hw : Order.IsSuccLimit w) (lt : w < ω ^ 2) :
    Reach w (w+1) :=
  short_limit_of_tests hw fun _ uw => short_tests (uw.trans lt)

/-- The limit of these limits reaches two steps farther. -/
theorem short_reach : Reach (ω ^ 2 : Point) (ω ^ 2 + 2) := by
  rw [show (2 : Point) = 1+1 by norm_num,← add_assoc]
  refine short_copy short_square (fun _ x => short_tests x)
    ((lt_add_one _).trans (lt_add_one _)) le_rfl ?_
  intro a ha
  rw [sq] at ha
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_ne_zero).mp ha)
  have ap : a < ω * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod a ω,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt a omega0_ne_zero) _
  have lim : IsSuccLimit (ω * ((n+1 : ℕ) : Point)) := by
    rw [Nat.cast_succ,mul_add,mul_one]
    exact Ordinal.isSuccLimit_add _ isSuccLimit_omega0
  have upper : ω * ((n+1 : ℕ) : Point) < ω ^ 2 := by
    rw [sq]
    exact (Ordinal.isNormal_mul_right omega0_pos).strictMono (Ordinal.natCast_lt_omega0 _)
  exact ⟨_,ap,upper,fun _ => short_limit lim upper⟩

#print axioms short_guard
#print axioms short_limit
#print axioms short_reach

end LogicUnity.CrossRepo.CodexEClosure

/-! ## ShortCut -/

/-!
# The short interval above a quiet root without a barrier

A test for a controlled left roof p fits below a right roof strictly
above p+1. Such a row cannot force the image of J to stay at or above J.
At a limit right roof this excludes every proper source at or above J.
-/

namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (Quiet Forces)
open scoped Ordinal

namespace UnblockedRoot
variable {L M y J : Point} (H : UnblockedRoot L M y J) (gl : Guard M L)
include H gl

/-- At an interior source a width-zero row has length at most one. -/
theorem short (p : Point) (jp : J < p) (ps : p < J+ω*ω)
    (q : Point) (r : Reach p q) : q ≤ p+1 := by
  classical
  by_contra! gap
  have pm := ps.trans_le ((H.interval gl).trans H.below.le)
  obtain ⟨V,lo,test⟩ := H.quiet.square H.pos p jp.le ps pm
  let F := insert J (insert p V)
  have sub : V ⊆ F := by intro a ha; simp [F,ha]
  have jf : J ∈ F := Finset.mem_insert_self _ _
  have pf : p ∈ F := by simp [F]
  obtain ⟨f,R⟩ := r.respond F (by
    intro a ha
    simp only [F,Finset.mem_insert] at ha
    rcases ha with rfl|rfl|ha
    exacts [jp.trans ((lt_add_one _).trans gap),(lt_add_one _).trans gap,
      (lo _ ha).trans_lt gap])
  have forced := test f ((posMap_of_response R).sub sub) (R.fix _ jf jp).ge
  exact forced.not_gt (R.bound p pf)

variable {n : ℕ} {u v : ℕ → Point}

/-- The controlled left roof cannot admit a test forcing the cut. -/
theorem not_forced (e : E n u v) (jb : J ≤ u n) (bs : u n < J+ω*ω)
    (gap : u n + 1 < v n) : ¬Forces J J n u v := by
  classical
  rintro ⟨D,dl,hold⟩
  have bm := bs.trans_le ((H.interval gl).trans H.below.le)
  obtain ⟨V,lo,test⟩ := H.quiet.square H.pos _ jb bs bm
  let F := insert (u n) (D ∪ V)
  have sub : V ⊆ F := by intro a ha; simp [F,ha]
  have inc : D ⊆ F := by intro a ha; simp [F,ha]
  have bf : u n ∈ F := Finset.mem_insert_self _ _
  obtain ⟨f,R⟩ := e.respond F (by
    intro a ha
    simp only [F,Finset.mem_insert,Finset.mem_union] at ha
    rcases ha with rfl|ha|ha
    exacts [(lt_add_one _).trans gap,dl _ ha,(lo _ ha).trans_lt gap])
  have forced := test f ((posMap_of_response R).sub sub) (hold F inc f R)
  exact forced.not_gt (R.bound _ bf)

/-- Any proper pin at or above J in a row crossing two steps past its left roof
must occur immediately before the right roof. -/
theorem high_last (e : E n u v) (bs : u n < J+ω*ω)
    (gap : u n + 1 < v n) (top : v n ≤ M)
    {i : ℕ} (hi : i < n) (ji : J ≤ u i) : v i + 1 = v n := by
  have h := e.shape.right i n hi le_rfl
  have jb := ji.trans (e.shape.left i n hi le_rfl).le
  exact (Order.add_one_le_of_lt h).eq_of_not_lt fun lt =>
    H.not_forced gl e jb bs gap (H.quiet.force H.pos e top hi ji lt)

/-- With distinct roofs ending at a limit, all proper pairs are fixed
below J. A left roof above J requires a nonempty prefix. -/
theorem flat_limit {z : Point} (jz : J < z) (zs : z ≤ J+ω*ω) (lim : IsSuccLimit z)
    (e : E n u v) (top : v n = z) (lt : u n < z) :
    (∀ i < n, u i < J ∧ u i = v i) ∧ (0 < n ∨ u n ≤ J) := by
  have step (a : Point) (az : a < z) : a+1 < z := by
    simpa only [Order.succ_eq_add_one] using lim.succ_lt az
  have hi := top.le.trans (zs.trans ((H.interval gl).trans H.below.le))
  have bs := lt.trans_le zs
  constructor
  · intro i hn
    have low : u i < J := by
      by_contra! ji
      have eq := H.high_last gl e bs ((step _ lt).trans_eq top.symm) hi hn ji
      exact (step _ ((e.shape.right i n hn le_rfl).trans_eq top)).ne (eq.trans top)
    exact ⟨low,H.quiet _ _ _ e (jz.le.trans_eq top.symm) hi i hn low⟩
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · right
    by_contra! jb
    have r : Reach (u 0) (v 0) := by
      refine e.congr ?_ ?_ <;> intro i hi <;> obtain rfl := Nat.le_zero.mp hi <;> rfl
    exact ((step _ lt).trans_eq top.symm).not_ge (H.short gl _ jb bs _ r)
  exact .inl pos

/-- The same-roof case at such a limit has no moving pair. -/
theorem same_limit {z : Point} (jz : J < z) (zs : z ≤ J+ω*ω) (lim : IsSuccLimit z)
    (e : E n u v) (top : v n = z) (eq : u n = z) : ∀ i ≤ n, u i = v i := by
  have hi := top.le.trans (zs.trans ((H.interval gl).trans H.below.le))
  intro i hn
  rcases hn.eq_or_lt with rfl|h
  · exact eq.trans top.symm
  rcases lt_or_ge (u i) J with l|l
  · exact H.quiet _ _ _ e (jz.le.trans_eq top.symm) hi i h l
  have vz := (e.shape.right _ _ h le_rfl).trans_eq top
  have step : v i + 1 < z := by simpa only [Order.succ_eq_add_one] using lim.succ_lt vz
  have low := (e.shape.le i h.le).trans_lt vz
  exact H.quiet.fixed H.pos e hi h l (step.trans_eq top.symm)
    (H.quiet.square H.pos _ l (low.trans_le zs)
      (low.trans_le (zs.trans ((H.interval gl).trans H.below.le))))

end UnblockedRoot

#print axioms UnblockedRoot.short
#print axioms UnblockedRoot.high_last
#print axioms UnblockedRoot.flat_limit
#print axioms UnblockedRoot.same_limit

end LogicUnity.CrossRepo.CodexEClosure

/-! ## Prefix -/

/-! At a quiet root without a barrier, every finite test below its square can be
realized entirely below the root, with the image root reaching it. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsCoreHardWalls (reach_le)
open JointPinsClosureSelfGuardedWalls (flatPin)
open scoped Ordinal

namespace UnblockedRoot

variable {L M y J : Point} (H : UnblockedRoot L M y J)
include H

theorem moved_bound {F : Finset Point} {f : Point → Point} (P : PosMap F f)
    (jf : J ∈ F) (r : Reach (f J) J) (z : Point) (hz : z ∈ F) (zm : z ≤ M) :
    f z ≤ M := by
  have jm := (reach_le r).trans H.jm.le
  rcases lt_or_ge z J with lt|lo
  · exact (P.mono _ hz _ jf lt).le.trans jm
  have lf := H.base.cof.source_roof r H.lower
  have a : Reach (f J) (f z) := P.keep 0 _ _ (H.root.lower lo zm) (fun _ _ => ⟨jf,hz⟩)
  exact le_of_not_gt fun lt => H.base.stop_at H.end_reach lf jm
    (a.lower (jm.trans (lt_add_one _).le) (Order.add_one_le_of_lt lt))

/-- Induct on the greatest address required to land below J, allowing
arbitrary finite extensions still in the square. -/
theorem prefix_to (gl : Guard M L) (t : Point) (jt : J ≤ t) (ts : t < J+ω*ω)
    (D : Finset Point) (dl : ∀ z ∈ D, z < J+ω*ω) :
    ∃ f, PosMap (insert J D) f ∧ Reach (f J) J ∧
      ∀ z ∈ insert J D, z ≤ t → f z < J := by
  classical
  have sm := (H.interval gl).trans H.below.le
  induction t using WellFoundedLT.induction generalizing D with
  | ind t ih =>
    rcases jt.eq_or_lt with rfl|jt
    · obtain ⟨f,P,drop,r⟩ := finite_escape_insert H.quiet H.root H.pos sm H.none D dl
      refine ⟨f,P,r,?_⟩
      intro z hz zj
      rcases zj.eq_or_lt with rfl|lt
      exacts [drop,(P.mono _ hz _ (Finset.mem_insert_self _ _) lt).trans drop]
    by_contra bad
    have compress (G : Finset Point) (low : ∀ z ∈ G, z < J+ω*ω) :
        ∃ f, PosMap G f ∧ J ≤ f t ∧ (∀ z ∈ G, f z ≤ M) ∧
          ∀ z ∈ G, z < t → f z < J := by
      let F := insert t (D ∪ G)
      let A := insert J F
      have fl : ∀ z ∈ F, z < J+ω*ω := by
        intro z hz
        simp only [F,Finset.mem_insert,Finset.mem_union] at hz
        rcases hz with rfl|h|h
        exacts [ts,dl _ h,low _ h]
      have ja : J ∈ A := Finset.mem_insert_self _ _
      have ta : t ∈ A := by simp [A,F]
      have da : insert J D ⊆ A := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|h
        exacts [ja,by simp [A,F,h]]
      have ga : G ⊆ A := by intro z hz; simp [A,F,hz]
      let B := A.filter (· < t)
      have jb : J ∈ B := Finset.mem_filter.mpr ⟨ja,jt⟩
      have ne : B.Nonempty := ⟨_,jb⟩
      let u := B.max' ne
      have ju : J ≤ u := B.le_max' _ jb
      have ut : u < t := (Finset.mem_filter.mp (B.max'_mem ne)).2
      obtain ⟨f,P,r,down⟩ := ih u ut ju (ut.trans ts) F fl
      have old (z) (hz : z ∈ A) (zt : z < t) : f z < J :=
        down z hz (B.le_max' _ (Finset.mem_filter.mpr ⟨hz,zt⟩))
      have up : J ≤ f t := by
        by_contra! ft
        apply bad
        refine ⟨f,P.sub da,r,?_⟩
        intro z hz zt
        rcases zt.eq_or_lt with rfl|lt
        exacts [ft,old _ (da hz) lt]
      exact ⟨f,P.sub ga,up,
        fun z hz => H.moved_bound P ja r _ (ga hz) ((low _ hz).le.trans sm),
        fun z hz => old _ (ga hz)⟩
    have mark := H.quiet.marker H.pos jt (by
      intro G bound
      let A := insert t G
      have al : ∀ z ∈ A, z < J+ω*ω := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|h
        exacts [ts,(bound _ h).trans_lt ts]
      obtain ⟨f,P,up,bd,old⟩ := compress A al
      have sub : G ⊆ A := Finset.subset_insert _ _
      exact ⟨f,P.sub sub,up,bd _ (Finset.mem_insert_self _ _),fun z hz => old _ (sub hz)⟩)
    let A : Finset Point := {0,J,J+1,t,t+1}
    have al : ∀ z ∈ A, z < J+ω*ω := by
      simp [A,H.pos.trans (jt.trans ts),jt.trans ts,(Order.add_one_le_of_lt jt).trans_lt ts,
        ts,succ_below_square ts]
    obtain ⟨f,P,up,bd,old⟩ := compress A al
    have row := P.keep _ _ _ mark (by
      intro i hi
      interval_cases i <;> simp [A,flatPin,cons])
    have inc := P.mono t (by simp [A]) (t+1) (by simp [A]) (lt_add_one _)
    have drop := old J (by simp [A]) jt
    have eq : f J = f t := H.quiet 2 _ _ row (up.trans inc.le)
      (bd (t+1) (by simp [A])) 1 (by decide) drop
    exact drop.not_ge (up.trans_eq eq.symm)

theorem «prefix» (gl : Guard M L) (D : Finset Point) (lo : ∀ z ∈ D, z < J+ω*ω) :
    ∃ f, PosMap (insert J D) f ∧ Reach (f J) J ∧ ∀ z ∈ insert J D, f z < J := by
  classical
  let A := insert J D
  have ja : J ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,ja⟩
  have low : A.max' ne < J+ω*ω := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with eq|h
    · exact eq.trans_lt (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos))
    exact lo _ h
  obtain ⟨f,P,r,down⟩ := H.prefix_to gl _ (A.le_max' _ ja) low D lo
  exact ⟨f,P,r,fun z hz => down _ hz (A.le_max' _ hz)⟩

#print axioms UnblockedRoot.prefix

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Marked -/

/-! Extending the compressed prefix through the limit roof. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (flatPin)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal

namespace UnblockedRoot

variable {L M y J : Point} (H : UnblockedRoot L M y J)
include H

/-- A finite copy of the strict prefix extends over t by mapping t to J.
Low left roofs first weaken to J before applying the finite copy, and the
reach of its root then raises the right roof back to J. -/
theorem prefix_extend (gl : Guard M L) {t : Point} (jt : J < t) (ts : t ≤ J+ω*ω)
    (same : ∀ {n : ℕ} {u v : ℕ → Point}, E n u v → v n = t → u n = t →
      ∀ i ≤ n, u i = v i)
    (flat : ∀ {n : ℕ} {u v : ℕ → Point}, E n u v → v n = t → u n < t →
      (∀ i < n, u i < J ∧ u i = v i) ∧ (0 < n ∨ u n ≤ J))
    (G : Finset Point) (low : ∀ z ∈ G, z ≤ t) :
    ∃ g, PosMap G g ∧ g t = J ∧ ∀ z ∈ G, z < t → g z < J := by
  classical
  let D := G.filter (· < t)
  obtain ⟨f,P,r,down⟩ := H.prefix gl D
    (fun z hz => (Finset.mem_filter.mp hz).2.trans_le ts)
  let A := insert J D
  have ja : J ∈ A := Finset.mem_insert_self _ _
  have mem {z} (hz : z ∈ G) (zt : z < t) : z ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,zt⟩)
  let g := Function.update f t J
  have eq {z} (zt : z < t) : g z = f z := Function.update_of_ne zt.ne _ _
  have gt : g t = J := Function.update_self ..
  have sm (z) (hz : z ∈ G) (zt : z < t) : g z < J :=
    (eq zt).trans_lt (down z (mem hz zt))
  have ord : ∀ z ∈ G, ∀ w ∈ G, z < w → g z < g w := by
    intro z hz w hw zw
    have zt := zw.trans_le (low _ hw)
    rcases (low _ hw).eq_or_lt with e|lt
    · rw [e,gt]; exact sm _ hz zt
    rw [eq zt,eq lt]
    exact P.mono _ (mem hz zt) _ (mem hw lt) zw
  refine ⟨g,⟨ord,?_⟩,gt,sm⟩
  intro n u v e onG
  have sh := shape_map ord e.shape onG
  rcases (low _ (onG n le_rfl).2).eq_or_lt with top|lo
  · rcases ((e.shape.le n le_rfl).trans_eq top).eq_or_lt with ut|ut
    · exact (E.refl sh.left).congr (fun _ _ => rfl)
        (fun i h => congrArg g (same e top ut i h))
    obtain ⟨early,nonempty⟩ := flat e top ut
    have ua (i) (h : i ≤ n) : u i < t := by
      rcases h.eq_or_lt with rfl|l
      exacts [ut,(early _ l).1.trans jt]
    have va (i) (h : i < n) : v i < J := (early _ h).2.symm.trans_lt (early _ h).1
    rcases le_or_gt (u n) J with uj|ju
    · have a := e.weaken (e := u n) (c := J) le_rfl uj (jt.le.trans_eq top.symm)
        va (.inr rfl)
      have b := P.keep _ _ _ a (by
        intro i hi
        rcases hi.eq_or_lt with rfl|h
        · rw [Function.update_self,Function.update_self]
          exact ⟨mem (onG _ le_rfl).1 ut,ja⟩
        · rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
          exact ⟨mem (onG _ h.le).1 (ua _ h.le),mem (onG _ h.le).2 ((va _ h).trans jt)⟩)
      have rr : Reach ((f ∘ Function.update v n J) n) J := by simpa using r
      refine (b.lift rr).congr ?_ ?_
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · simp only [Function.comp_apply,Function.update_self]; exact (eq ut).symm
        · simp only [Function.comp_apply,Function.update_of_ne h.ne]
          exact (eq (ua _ h.le)).symm
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · simp only [Function.comp_apply,Function.update_self,top,gt]
        · simp only [Function.comp_apply,Function.update_of_ne h.ne]
          exact (eq ((va _ h).trans jt)).symm
    have hn := nonempty.resolve_right ju.not_ge
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have lk : k < k+1 := Nat.lt_succ_self _
    have mid : f J ≤ g (u (k+1)) := by
      rw [eq ut]
      exact (P.mono _ ja _ (mem (onG _ le_rfl).1 ut) ju).le
    have vk := va k lk
    have pk : g (v k) < f J := by
      rw [eq (vk.trans jt)]
      exact P.mono _ (mem (onG _ lk.le).2 (vk.trans jt)) _ ja vk
    refine E_of_reach_between sh (fun i h => congrArg g (early _ (h.trans_lt lk)).2)
      pk mid ?_
    change Reach (f J) (g (v (k+1)))
    rw [top,gt]
    exact r
  · have va (i) (h : i ≤ n) : v i < t := by
      rcases h.eq_or_lt with rfl|lt
      exacts [lo,(e.shape.right _ _ lt le_rfl).trans lo]
    have ua (i) (h : i ≤ n) := (e.shape.le i h).trans_lt (va _ h)
    have b := P.keep n _ _ e (fun i h =>
      ⟨mem (onG _ h).1 (ua i h),mem (onG _ h).2 (va i h)⟩)
    exact b.congr (fun i h => (eq (ua i h)).symm) (fun i h => (eq (va i h)).symm)

/-- Every limit in the first square above a quiet root without a barrier carries
the canonical moving pin based at the root. -/
theorem marked (gl : Guard M L) {t : Point} (jt : J < t) (ts : t ≤ J+ω*ω)
    (lim : Order.IsSuccLimit t) :
    E 2 (flatPin 0 J (J+1)) (flatPin 0 t (t+1)) := by
  apply H.quiet.marker H.pos jt
  intro G low
  obtain ⟨g,P,gt,sm⟩ := H.prefix_extend gl jt ts
    (fun e top eq => H.same_limit gl jt ts lim e top eq)
    (fun e top lt => H.flat_limit gl jt ts lim e top lt) G low
  exact ⟨g,P,gt.ge,gt.le.trans H.jm.le,sm⟩

#print axioms prefix_extend
#print axioms marked

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Direct -/

/-! Moving the initial fixed parameter through a cofinal family of barriers
turns a flat marker into a direct unit pin. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (flatPin)
open scoped Ordinal

namespace UnblockedRoot

variable {L M y J : Point} (H : UnblockedRoot L M y J)
include H

theorem direct_of_marker
    (cof : ∀ e < J, ∃ p d, e < d ∧ d < J ∧ Barrier p d M ∧ d+J=J)
    (t : Point) (jt : J < t) (tm : t < M)
    (mark : E 2 (flatPin 0 J (J+1)) (flatPin 0 t (t+1))) : UnitPin J t := by
  classical
  unfold UnitPin
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,fun F low => ?_⟩
  · intro i j ij hj
    interval_cases j <;> interval_cases i
    simp [cons]
  · intro i j ij hj
    interval_cases j <;> interval_cases i
    simp [cons]
  · intro i hi
    interval_cases i
    exacts [jt.le,add_le_add_left jt.le _]
  let D := insert (0 : Point) (F.filter (· < J))
  have ne : D.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have mx : D.max' ne < J := by
    rcases Finset.mem_insert.mp (D.max'_mem ne) with eq|h
    exacts [eq.trans_lt H.pos,(Finset.mem_filter.mp h).2]
  obtain ⟨p,d,hd,dj,B,add⟩ := cof _ mx
  have earlier (z) (hz : z ∈ F) (zj : z < J) : z < d :=
    (D.le_max' _ (by simp [D,hz,zj])).trans_lt hd
  have dt : d+t = t := by
    have eq := Ordinal.add_sub_cancel_of_le jt.le
    calc
      d+t = d+(J+(t-J)) := congrArg (d+·) eq.symm
      _ = t := by rw [← add_assoc,add,eq]
  have high : d+(t+1) ≤ M := by
    rw [← add_assoc,dt]; exact Order.add_one_le_of_lt tm
  have shifted := (B.offset (k := 2) (u := flatPin 0 J (J+1))
    (v := flatPin 0 t (t+1)) high (by omega)).mpr mark
  have row : E 2 (flatPin d J (J+1)) (flatPin d t (t+1)) := by
    refine shifted.congr ?_ ?_ <;> intro i hi <;> interval_cases i <;>
      simp [flatPin,cons,← add_assoc,add,dt]
  obtain ⟨f,r⟩ := row.respond F low
  refine ⟨f,r.mono,fun z hz h => r.fix z hz (earlier _ hz h),?_,r.bound,r.keep⟩
  intro i hi h
  interval_cases i
  · exact r.pin 1 (by decide) h
  exact ((lt_irrefl _) (low _ h)).elim

theorem direct (gl : Guard M L)
    (cof : ∀ e < J, ∃ p d, e < d ∧ d < J ∧ Barrier p d M ∧ d+J=J)
    (t : Point) (jt : J < t) (ts : t ≤ J+ω*ω) (lim : IsSuccLimit t) :
    UnitPin J t :=
  H.direct_of_marker cof t jt ((ts.trans (H.interval gl)).trans_lt H.below)
    (H.marked gl jt ts lim)

#print axioms direct_of_marker
#print axioms direct

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## LiftPin -/

/-! Raising the image of a unit pin above a quiet cut. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (Quiet)

private theorem keep_raise {J s : Point} {k : ℕ} {u v : ℕ → Point} {g : Point → Point}
    (js : J ≤ s) (r : Reach J s)
    (fix : ∀ a < J, g a = a) (gj : g J = s)
    (e : E k u v) (b : v k ≤ J) : E k (g ∘ u) (g ∘ v) := by
  have vb (i) (hi : i < k) := (e.shape.right i k hi le_rfl).trans_le b
  have ub (i) (hi : i < k) := (e.shape.le i hi.le).trans_lt (vb _ hi)
  rcases b.eq_or_lt with top|lt
  · rcases ((e.shape.le k le_rfl).trans_eq top).eq_or_lt with same|lt
    · rcases Nat.eq_zero_or_pos k with rfl|pos
      · refine (E.refl (x := g ∘ u) (n := 0) (by omega)).congr (fun _ _ => rfl) ?_
        intro i hi
        obtain rfl := Nat.le_zero.mp hi
        exact congrArg g (same.trans top.symm)
      have R : Reach (v k) s := top.symm ▸ r
      have A := (e.lift R).weaken (e := s) (c := s) (same.le.trans js) le_rfl
        (by rw [Function.update_self]) (fun i hi => by
          rw [Function.update_of_ne hi.ne]
          exact (vb _ hi).trans_le js) (.inl pos)
      refine A.congr ?_ ?_
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · rw [Function.update_self]
          exact (congrArg g same |>.trans gj).symm
        rw [Function.update_of_ne h.ne]
        exact (fix _ (ub _ h)).symm
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · rw [Function.update_self]
          exact (congrArg g top |>.trans gj).symm
        rw [Function.update_of_ne h.ne, Function.update_of_ne h.ne]
        exact (fix _ (vb _ h)).symm
    · have R : Reach (v k) s := top.symm ▸ r
      refine (e.lift R).congr ?_ ?_
      · intro i hi
        apply Eq.symm
        apply fix
        rcases hi.eq_or_lt with rfl|h
        exacts [lt,ub _ h]
      intro i hi
      rcases hi.eq_or_lt with rfl|h
      · rw [Function.update_self]
        exact (congrArg g top |>.trans gj).symm
      rw [Function.update_of_ne h.ne]
      exact (fix _ (vb _ h)).symm
  have less (i) (hi : i ≤ k) : v i < J := by
    rcases hi.eq_or_lt with rfl|h
    exacts [lt,vb _ h]
  exact e.congr (fun i hi => (fix _ ((e.shape.le _ hi).trans_lt (less _ hi))).symm)
    (fun i hi => (fix _ (less _ hi)).symm)

/-- An arbitrary nonempty fixed prefix below J may precede a raised unit pin. -/
theorem unit_raise_of_reach {J q s : Point} {n : ℕ} {x y : ℕ → Point}
    (pin : UnitPin J q) (js : J ≤ s)
    (_sq : s < q) (r : Reach J s) (hn : 0 < n ∨ J = s) (sh : Shape (n+1) x y)
    (low : ∀ i < n, x i = y i ∧ x i < J) (xs : x n = s) (yq : y n = q)
    (top : y (n+1) = q+1) : E (n+1) x y := by
  classical
  unfold UnitPin at pin
  refine unfold_E.mpr ⟨sh,fun F hF => ?_⟩
  obtain ⟨f,h⟩ := pin.respond F (fun p hp => (hF p hp).trans_eq top)
  let g := Function.update id J s
  have fix (a) (ha : a < J) : g a = a := Function.update_of_ne ha.ne _ _
  have gj : g J = s := Function.update_self ..
  have ord (a b) (ab : a < b) (bj : b ≤ J) : g a < g b := by
    rw [fix a (ab.trans_le bj)]
    rcases bj.eq_or_lt with rfl|l
    · rw [gj]; exact ab.trans_le js
    rw [fix b l]; exact ab
  have bd (p) (hp : p ∈ F) : f p ≤ J := Order.le_of_lt_add_one (h.bound p hp)
  have fixed (p) (hp : p ∈ F) (pj : p < J) : (g ∘ f) p = p := by
    change g (f p) = p
    rw [h.fix p hp pj,fix p pj]
  have base : x 0 ≤ J := by
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · exact (xs.trans (hn.resolve_left (by decide)).symm).le
    exact (low 0 pos).2.le
  refine ⟨g ∘ f,fun a ha b hb ab => ord _ _ (h.mono _ ha _ hb ab) (bd b hb),
    fun p hp lp => fixed _ hp (lp.trans_le base),?_,?_,?_⟩
  · intro i hi mem
    rcases hi.eq_or_lt with rfl|hi
    · exact False.elim ((lt_irrefl _) (hF _ mem))
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|l
    · have fq : f q = J := h.pin 0 (Nat.zero_le _) (yq ▸ mem)
      change g (f (y i)) = x i
      rw [yq,fq,gj,xs]
    obtain ⟨eq,lt⟩ := low _ l
    exact (fixed _ mem (eq.symm.trans_lt lt)).trans eq.symm
  · intro p hp
    change g (f p) < x (n+1)
    have sx := xs.symm.trans_lt (sh.left n (n+1) (Nat.lt_succ_self n) le_rfl)
    rcases (bd p hp).eq_or_lt with eq|l
    · rw [eq,gj]; exact sx
    rw [fix _ l]
    exact l.trans_le (js.trans sx.le)
  intro k u v e mem
  exact keep_raise (u := f ∘ u) (v := f ∘ v)
    js r fix gj (h.keep k u v e mem) (bd _ (mem k le_rfl).2)

/-- An arbitrary nonempty fixed prefix below J may precede a raised unit pin. -/
theorem unit_raise {J M q s : Point} {n : ℕ} {x y : ℕ → Point}
    (_Q : Quiet J M) (_jm : J ≤ M) (pin : UnitPin J q) (js : J ≤ s)
    (_sq : s < q) (r : Reach J s) (hn : 0 < n) (sh : Shape (n+1) x y)
    (low : ∀ i < n, x i = y i ∧ x i < J) (xs : x n = s) (yq : y n = q)
    (top : y (n+1) = q+1) : E (n+1) x y :=
  unit_raise_of_reach pin js _sq r (.inl hn) sh low xs yq top

#print axioms unit_raise_of_reach
#print axioms unit_raise
end LogicUnity.CrossRepo.CodexEClosure

/-! ## DoubleFree -/

/-!
# Two reach steps without direct pins

For a finite test through z+1 with z = J+ω², select an earlier limit t
above all points of the test below z. A moved proper pair in a row using
z or z+1 has target z and source s in [J,t). Every required test below
t can be compressed below J by a response to the original row, preserving
its actual low pins. Transporting reach from J to z gives reach from
the image of J to s. Hence the compressed test can be extended by t ↦ s.

The extension adapts UnblockedRoot.prefix_extend to an arbitrary endpoint s.
The fixed-pair and finite-test arguments follow the two-step construction.
-/

namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsCoreHardWalls (reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open CodexEClosureCut (Control Forces)
open DotEAdjacentSplice (fixed_pins_of_reach roof_only)
open scoped Ordinal

namespace UnblockedRoot

variable {L M y J z t : Point} {n : ℕ} {u v : ℕ → Point}
  {F : Finset Point} {f : Point → Point}

private theorem extend_to (H : UnblockedRoot L M y J) (gl : Guard M L)
    {s : Point} (jt : J < t) (ts : t ≤ J+ω*ω) (lim : IsSuccLimit t)
    (js : J ≤ s) (D : Finset Point) (low : ∀ z ∈ D, z ≤ t)
    (P : PosMap (insert J (D.filter (· < t))) f)
    (r : Reach (f J) s) (down : ∀ z ∈ insert J (D.filter (· < t)), f z < J) :
    PosMap D (Function.update f t s) := by
  classical
  let A := insert J (D.filter (· < t))
  have ja : J ∈ A := Finset.mem_insert_self _ _
  have mem {z} (hz : z ∈ D) (zt : z < t) : z ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,zt⟩)
  let g := Function.update f t s
  have eq {z} (zt : z < t) : g z = f z := Function.update_of_ne zt.ne _ _
  have gt : g t = s := Function.update_self ..
  have sm (z) (hz : z ∈ D) (zt : z < t) : g z < s :=
    (eq zt).trans_lt ((down z (mem hz zt)).trans_le js)
  have ord : ∀ z ∈ D, ∀ w ∈ D, z < w → g z < g w := by
    intro z hz w hw zw
    have zt := zw.trans_le (low _ hw)
    rcases (low _ hw).eq_or_lt with e|lt
    · rw [e,gt]; exact sm _ hz zt
    rw [eq zt,eq lt]
    exact P.mono _ (mem hz zt) _ (mem hw lt) zw
  change PosMap D g
  refine ⟨ord,?_⟩
  intro n u v e onG
  have sh := shape_map ord e.shape onG
  rcases (low _ (onG n le_rfl).2).eq_or_lt with top|lo
  · rcases ((e.shape.le n le_rfl).trans_eq top).eq_or_lt with ut|ut
    · exact (E.refl sh.left).congr (fun _ _ => rfl)
        (fun i h => congrArg g (H.same_limit gl jt ts lim e top ut i h))
    obtain ⟨early,nonempty⟩ := H.flat_limit gl jt ts lim e top ut
    have ua (i) (h : i ≤ n) : u i < t := by
      rcases h.eq_or_lt with rfl|l
      exacts [ut,(early _ l).1.trans jt]
    have va (i) (h : i < n) : v i < J := (early _ h).2.symm.trans_lt (early _ h).1
    rcases le_or_gt (u n) J with uj|ju
    · have a := e.weaken (e := u n) (c := J) le_rfl uj (jt.le.trans_eq top.symm)
        va (.inr rfl)
      have b := P.keep _ _ _ a (by
        intro i hi
        rcases hi.eq_or_lt with rfl|h
        · rw [Function.update_self,Function.update_self]
          exact ⟨mem (onG _ le_rfl).1 ut,ja⟩
        · rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
          exact ⟨mem (onG _ h.le).1 (ua _ h.le),mem (onG _ h.le).2 ((va _ h).trans jt)⟩)
      have rr : Reach ((f ∘ Function.update v n J) n) s := by simpa using r
      refine (b.lift rr).congr ?_ ?_
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · simp only [Function.comp_apply,Function.update_self]; exact (eq ut).symm
        · simp only [Function.comp_apply,Function.update_of_ne h.ne]
          exact (eq (ua _ h.le)).symm
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · simp only [Function.comp_apply,Function.update_self,top,gt]
        · simp only [Function.comp_apply,Function.update_of_ne h.ne]
          exact (eq ((va _ h).trans jt)).symm
    have hn := nonempty.resolve_right ju.not_ge
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have lk : k < k+1 := Nat.lt_succ_self _
    have mid : f J ≤ g (u (k+1)) := by
      rw [eq ut]
      exact (P.mono _ ja _ (mem (onG _ le_rfl).1 ut) ju).le
    have vk := va k lk
    have pk : g (v k) < f J := by
      rw [eq (vk.trans jt)]
      exact P.mono _ (mem (onG _ lk.le).2 (vk.trans jt)) _ ja vk
    refine E_of_reach_between sh (fun i h => congrArg g (early _ (h.trans_lt lk)).2)
      pk mid ?_
    change Reach (f J) (g (v (k+1)))
    rw [top,gt]
    exact r
  · have va (i) (h : i ≤ n) : v i < t := by
      rcases h.eq_or_lt with rfl|lt
      exacts [lo,(e.shape.right _ _ lt le_rfl).trans lo]
    have ua (i) (h : i ≤ n) := (e.shape.le i h).trans_lt (va _ h)
    have b := P.keep n _ _ e (fun i h =>
      ⟨mem (onG _ h).1 (ua i h),mem (onG _ h).2 (va i h)⟩)
    exact b.congr (fun i h => (eq (ua i h)).symm) (fun i h => (eq (va i h)).symm)

private theorem retarget (H : UnblockedRoot L M y J) (gl : Guard M L)
    (jt : J < t) (tz : t < z) (zs : z = J+ω*ω) (lim : IsSuccLimit t)
    (e : E (n+1) u v) (sh : Shape (n+1) (f ∘ u) (f ∘ v))
    (fix : ∀ a < z, f a = a) (fz : f z = t) (fs : f (z+1) = t+1)
    (ju : J ≤ u n) (ut : u n < t) (vz : v n = z) (top : v (n+1) = z+1)
    (low : ∀ i < n, u i < J) : E (n+1) (f ∘ u) (f ∘ v) := by
  classical
  have jz := jt.trans tz
  have zm := (zs.trans_le (H.interval gl)).trans_lt H.below
  have vm := top.le.trans (Order.add_one_le_of_lt zm)
  have um := ut.trans (tz.trans zm)
  have C := H.quiet.square H.pos _ ju ((ut.trans tz).trans_eq zs) um
  have no : ¬Forces J J (n+1) u v := fun h =>
    ((ut.trans tz).trans_eq vz.symm).ne (Control.fixed e (Nat.lt_succ_self n) h C)
  have vlarge := (lt_add_one z).trans_eq top.symm
  have notest : ¬Forces J t (n+1) u v := fun h =>
    no (H.quiet.force_of H.pos e vm jt.le ((Order.add_one_le_of_lt tz).trans_lt vlarge) h)
  have u0 : u 0 ≤ J := by
    by_contra! h
    exact no ⟨{J},by simp [jz.trans vlarge],
      fun _ sub _ r => (r.fix _ (sub (by simp)) h).ge⟩
  have eq (i) (hi : i < n) := H.quiet (n+1) u v e (jz.trans vlarge).le vm i
    (hi.trans (Nat.lt_succ_self n)) (low i hi)
  have rhs : (f ∘ v) (n+1) = t+1 := (congrArg f top).trans fs
  refine unfold_E.mpr ⟨sh,?_⟩
  intro D dl
  have le (a) (ha : a ∈ D) : a ≤ t := Order.le_of_lt_add_one ((dl _ ha).trans_eq rhs)
  let A := insert J (D.filter (· < t))
  have sublow (a) (ha : a ∈ A) : a < t := by
    rcases Finset.mem_insert.mp ha with e|mem
    exacts [e.trans_lt jt,(Finset.mem_filter.mp mem).2]
  let V := insert z (insert t A)
  have vl (a) (ha : a ∈ V) : a < v (n+1) := by
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact vlarge
    rcases Finset.mem_insert.mp ha with rfl|ha
    exacts [tz.trans vlarge,(sublow _ ha).trans (tz.trans vlarge)]

  unfold Forces at notest
  push Not at notest
  obtain ⟨W,sub,g,r,gt⟩ := notest V vl
  have aw : A ⊆ W := by intro a ha; exact sub (by simp [V,ha])
  have tw : t ∈ W := sub (by simp [V])
  have zw : z ∈ W := sub (by simp [V])
  have jw : J ∈ W := aw (Finset.mem_insert_self _ _)
  have gz : g z = u n := (congrArg g vz.symm).trans
    (r.pin n (Nat.le_succ n) (by rwa [vz]))
  have sm (a) (ha : a ∈ A) := (r.mono a (aw ha) _ tw (sublow a ha)).trans gt
  have rr : Reach (g J) (g z) :=
    r.keep _ _ _ (H.root.lower jz.le zm.le) (fun _ _ => ⟨jw,zw⟩)
  rw [gz] at rr
  let h := Function.update g t (u n)
  have P : PosMap D h := H.extend_to gl jt (tz.le.trans_eq zs) lim ju D le
    ((posMap_of_response r).sub aw) rr sm
  have ta (a) (ha : a ∈ D) (at' : a < t) : a ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,at'⟩)
  have before (a) (at' : a < t) : h a = g a := Function.update_of_ne at'.ne _ _
  have ht : h t = u n := Function.update_self ..
  have left : (f ∘ u) n = u n := fix _ (ut.trans tz)
  refine ⟨h,P.mono,?_,?_,?_,P.keep⟩
  · intro a ha lt
    have l := lt.trans_eq (fix _ (u0.trans_lt jz))
    have at' := (l.trans_le u0).trans jt
    exact (before _ at').trans (r.fix _ (aw (ta _ ha at')) l)
  · intro i hi mem
    rcases hi.eq_or_lt with rfl|hi
    · exact absurd (dl _ mem) (lt_irrefl _)
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · change h (f (v i)) = f (u i)
      rw [vz,fz,ht,fix _ (ut.trans tz)]
    have vt := (eq _ lt).symm.trans_lt ((low _ lt).trans jt)
    have fv : (f ∘ v) i = v i := fix _ (vt.trans tz)
    rw [fv] at mem ⊢
    exact (before _ vt).trans ((r.pin i hi.le (aw (ta _ mem vt))).trans
      (fix _ ((low _ lt).trans jz)).symm)
  intro a ha
  have bound := left.symm.trans_lt (sh.left n (n+1) (Nat.lt_succ_self n) le_rfl)
  rcases (le _ ha).eq_or_lt with eq|lt
  · rw [eq,ht]; exact bound
  exact (before _ lt).trans_lt ((sm _ (ta _ ha lt)).trans_le (ju.trans bound.le))

/-- If all proper pairs are fixed, only the two roof coordinates matter. -/
private theorem double_fixed_free (e : E n u v) (sh : Shape n (f ∘ u) (f ∘ v))
    (top : v n ≤ z+1) (eq : ∀ i < n, u i = v i)
    (fix : ∀ a < z, f a = a) (down : f (v n) ≤ v n)
    (fz : f z = t) (fs : f (z+1) = t+1) (r : Reach t (t+1)) :
    E n (f ∘ u) (f ∘ v) := by
  rcases lt_or_ge (u n) z with lt|zu
  · apply roof_only e sh _ _ down
    · intro i hi
      have h := fix _ ((e.shape.left _ _ hi le_rfl).trans lt)
      exact ⟨h,by rwa [← eq _ hi]⟩
    rw [fix _ lt]
    exact reach_refl _
  apply fixed_pins_of_reach sh _ (fun i hi => congrArg f (eq i hi))
  change Reach (f (u n)) (f (v n))
  rcases (e.shape.le n le_rfl).eq_or_lt with same|lt
  · rw [same]; exact reach_refl _
  have low := (Order.le_of_lt_add_one (lt.trans_le top)).antisymm zu
  have high := top.antisymm (Order.add_one_le_of_lt (zu.trans_lt lt))
  rw [low,high,fz,fs]
  exact r

variable (H : UnblockedRoot L M y J) (gl : Guard M L)
include H gl

private theorem double_move_free (jz : J < z) (zs : z = J+ω*ω)
    (lim : IsSuccLimit z) (jt : J < t) (tz : t < z) (tl : IsSuccLimit t)
    (e : E n u v) (sh : Shape n (f ∘ u) (f ∘ v))
    (hi : z ≤ v n) (top : v n ≤ z+1)
    (fix : ∀ a < z, f a = a) (fz : f z = t) (fs : f (z+1) = t+1)
    (early : ∀ i ≤ n, u i < z → u i < t)
    (i : ℕ) (hn : i < n) (move : u i < v i) :
    E n (f ∘ u) (f ∘ v) := by
  have zm := zs.trans_le (H.interval gl) |>.trans_lt H.below
  have vm := top.trans (Order.add_one_le_of_lt zm)
  have jv := jz.le.trans hi
  have ju : J ≤ u i := le_of_not_gt fun lt =>
    move.ne (H.quiet _ _ _ e jv vm i hn lt)
  have vz := Order.le_of_lt_add_one ((e.shape.right _ _ hn le_rfl).trans_le top)
  have uz := move.trans_le vz
  have sm := uz.trans_eq zs
  have C := H.quiet.square H.pos _ ju sm (uz.trans zm)
  obtain ⟨last,low,_⟩ := H.quiet.movement H.pos e vm hn ju move C
  have eq : v i = z := vz.eq_of_not_lt (fun lt => by
    have h : v i + 1 < z := by simpa only [Order.succ_eq_add_one] using lim.succ_lt lt
    exact h.not_ge (hi.trans_eq last.symm))
  have roof : v n = z+1 := last.symm.trans (congrArg (· + 1) eq)
  have size : n = i+1 := by
    by_contra no
    have j : i+1 < n := by omega
    have a := e.shape.right i (i+1) (Nat.lt_succ_self _) j.le
    have b := e.shape.right (i+1) n j le_rfl
    exact (Order.add_one_le_of_lt a).not_gt (b.trans_eq last.symm)
  subst n
  have ut := early i hn.le uz
  exact H.retarget gl jt tz zs tl e sh fix fz fs ju ut eq roof low

omit H gl in
/-- Positive limits occur cofinally in the short interval. -/
private theorem double_limit_free {a : Point} (ja : J ≤ a) (asq : a < J+ω*ω) :
    ∃ t, a < t ∧ t < J+ω*ω ∧ IsSuccLimit t := by
  have e := Ordinal.add_sub_cancel_of_le ja
  have gap := (add_lt_add_iff_left J).mp (e.trans_lt asq)
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt omega0_pos.ne').mp gap)
  have lt : a-J < ω * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod (a-J) ω,hn,Nat.cast_succ,mul_add,mul_one]
    exact add_lt_add_right (Ordinal.mod_lt _ omega0_pos.ne') _
  refine ⟨J+ω*((n+1 : ℕ) : Point),e.symm.trans_lt (add_lt_add_right lt J),
    add_lt_add_right ((Ordinal.isNormal_mul_right omega0_pos).strictMono
      (Ordinal.natCast_lt_omega0 _)) J,?_⟩
  rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
  exact Ordinal.isSuccLimit_add _ isSuccLimit_omega0

/-- A quiet root without a barrier forces two steps at the square without any direct pin hypothesis. -/
theorem double_free :
    Reach (J+ω*ω) (J+ω*ω+1+1) := by
  classical
  let z := J+ω*ω
  have jz : J < z := lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)
  have zm : z < M := (H.interval gl).trans_lt H.below
  have lim : IsSuccLimit z := Ordinal.isSuccLimit_add _
    (Ordinal.isSuccLimit_mul_right omega0_pos isSuccLimit_omega0)
  have top : z < z+1+1 := (lt_add_one _).trans (lt_add_one _)
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => top.le⟩,?_⟩
  intro D lo
  have low (a) (ha : a ∈ D) : a ≤ z+1 := Order.le_of_lt_add_one (lo a ha)
  let A := insert J (D.filter (· < z))
  have jm : J ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,jm⟩
  have lt : A.max' ne < z := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with e|h
    exacts [e.trans_lt jz,(Finset.mem_filter.mp h).2]
  have ja := A.le_max' _ jm
  obtain ⟨t,at',tz,tl⟩ := double_limit_free ja lt
  have jt := ja.trans_lt at'
  have r := H.quiet.limit H.pos jt.le (tz.trans zm).le
    (fun a h => by simpa only [Order.succ_eq_add_one] using tl.succ_lt h)
    (fun a k h => H.quiet.square H.pos _ k (h.trans tz))
  have early (a) (ha : a ∈ D) (az : a < z) : a < t :=
    (A.le_max' a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,az⟩))).trans_lt at'
  let g (a : Point) := if a < z then a else if a = z then t else t+1
  have fix (a) (h : a < z) : g a = a := if_pos h
  have fz : g z = t := by simp [g]
  have fs : g (z+1) = t+1 := by simp [g,(lt_add_one z).not_gt,(lt_add_one z).ne']
  have mono (a) (ha : a ∈ D) (b) (hb : b ∈ D) (ab : a < b) : g a < g b := by
    rcases lt_or_ge a z with az|za
    · rw [fix _ az]
      rcases lt_or_ge b z with bz|zb
      · rwa [fix _ bz]
      rw [show g b = if b = z then t else t+1 from if_neg zb.not_gt]
      split
      exacts [early _ ha az,(early _ ha az).trans (lt_add_one _)]
    have az := (Order.le_of_lt_add_one (ab.trans_le (low b hb))).antisymm za
    have bz := (low b hb).antisymm (Order.add_one_le_of_lt (za.trans_lt ab))
    rw [az,bz,fz,fs]
    exact lt_add_one _
  have bound (a) (ha : a ∈ D) : g a < z := by
    unfold g
    split
    · assumption
    split
    · exact tz
    simpa only [Order.succ_eq_add_one] using lim.succ_lt tz
  refine ⟨g,mono,fun _ _ h => fix _ h,fun i _ h => (lt_irrefl _ (lo _ h)).elim,bound,?_⟩
  intro n u v e mem
  have sh := shape_map mono e.shape mem
  have roof := low _ (mem n le_rfl).2
  rcases lt_or_ge (v n) z with vz|zv
  · have low' (i) (hi : i ≤ n) : v i < z := by
      rcases hi.eq_or_lt with rfl|h
      exacts [vz,(e.shape.right _ _ h le_rfl).trans vz]
    exact e.congr (fun i h => (fix _ ((e.shape.le _ h).trans_lt (low' i h))).symm)
      (fun i h => (fix _ (low' i h)).symm)
  by_cases eq : ∀ i < n, u i = v i
  · exact double_fixed_free e sh roof eq fix ((bound _ (mem _ le_rfl).2).le.trans zv) fz fs r
  push Not at eq
  obtain ⟨i,hi,ne⟩ := eq
  exact H.double_move_free gl jz rfl lim jt tz tl e sh zv roof fix fz fs
    (fun i h => early _ (mem i h).1) i hi ((e.shape.le i hi.le).lt_of_ne ne)

#print axioms double_free

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Beyond -/

/-! A two-step reach at the square makes the entire next finite
successor block guarded in the terminal roof. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (Control)
open scoped Ordinal

namespace UnblockedRoot
variable {L M y J : Point} (H : UnblockedRoot L M y J)
include H

/-- Once the root is guarded, any two-step reach tests the square endpoint.
A smaller image would admit a reach prohibited by the short interval bound. -/
theorem guarded_square (gl : Guard M L)
    (double : Reach (J+ω*ω) (J+ω*ω+1+1)) : Guard M (J+ω*ω) := by
  classical
  let z := J+ω*ω
  have jz : J < z := lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)
  have zy : z ≤ y := H.interval gl
  have zm := zy.trans_lt H.below
  have cap : z+1+1 ≤ M := by
    by_contra! tooHigh
    exact H.base.stop_at H.end_reach (H.lower.trans jz.le) zm.le
      (double.lower (zm.le.trans (lt_add_one _).le) (Order.add_one_le_of_lt tooHigh))
  obtain ⟨V,jv,vl,g⟩ := H.first J (jz.trans_le zy)
  let F := insert z (insert (z+1) (insert (z+1+1) V))
  have sub : V ⊆ F := by intro x hx; simp [F,hx]
  have a : z ∈ F := by simp [F]
  have b : z+1 ∈ F := by simp [F]
  have c : z+1+1 ∈ F := by simp [F]
  refine ⟨F,a,?_,fun f P => ?_⟩
  · intro x hx
    simp only [F,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|rfl|h
    exacts [zm.le,Order.add_one_le_of_lt zm,cap,vl _ h]
  · have fj := g f (P.sub sub)
    have lo := fj.trans_lt (P.mono J (sub jv) z a jz)
    have r : Reach (f z) (f (z+1+1)) := P.keep 0 _ _ double (fun _ _ => ⟨a,c⟩)
    have one := P.mono z a (z+1) b (lt_add_one _)
    have two := P.mono (z+1) b (z+1+1) c (lt_add_one _)
    exact le_of_not_gt fun lt =>
      ((Order.add_one_le_of_lt one).trans_lt two).not_ge (H.short gl _ lo lt _ r)

theorem beyond (gl : Guard M L)
    (double : Reach (J+ω*ω) (J+ω*ω+1+1)) : J+ω*ω+ω ≤ y := by
  have c : Control (J+ω*ω) (J+ω*ω) := ⟨∅,by simp,fun _ _ k => k⟩
  exact le_of_not_gt fun lt => H.bad
    ((c.extend y (H.interval gl) lt).guard (H.guarded_square gl double) H.below)

#print axioms guarded_square
#print axioms beyond

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Pair -/

/-! A second unit pin from finite earlier copies with a linked root. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsCoreHardWalls (reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open CodexEClosureCut (Control Forces)
open DotEAdjacentSplice (fixed_pins_of_reach roof_only)
open scoped Ordinal

namespace UnblockedRoot

variable {L M y J z q : Point} {n : ℕ} {u v : ℕ → Point}
  {F : Finset Point} {f : Point → Point}

variable (H : UnblockedRoot L M y J) (gl : Guard M L)
include H gl

/-- The first unit pin forces the image of J above the cut on a test
containing z+1 pinned to a high source. That source cannot be z, since
the image of z would then be a strict interior point reaching z. -/
private theorem pair_last (jz : J < z) (zs : z = J+ω*ω) (pin : UnitPin J z)
    (e : E n u v) (vm : v n ≤ M) {i : ℕ} (hi : i < n)
    (ju : J ≤ u i) (mv : u i < v i) (vi : v i = z+1) : False := by
  classical
  let D : Finset Point := {J,J+1,z,z+1}
  have zv := vi.symm.trans_lt (e.shape.right i n hi le_rfl)
  have dl : ∀ a ∈ D, a < v n := by
    simp [D,jz.trans ((lt_add_one _).trans zv),(Order.add_one_le_of_lt jz).trans_lt
      ((lt_add_one _).trans zv),(lt_add_one _).trans zv,zv]
  have forced : Forces J J n u v := by
    refine ⟨D,dl,?_⟩
    intro A sub g r
    have h : E 1 _ _ := r.keep 1 _ _ pin (by
      intro k hk
      interval_cases k <;> constructor <;> apply sub <;> simp [D,cons])
    have eq : g (z+1) = u i := by
      rw [← vi]
      exact r.pin i hi.le (sub (by simp [D,vi]))
    by_contra! lt
    have fixed : g J = g z := H.quiet 1 _ _ h (ju.trans_eq eq.symm)
      (eq.le.trans ((mv.trans (e.shape.right i n hi le_rfl)).le.trans vm)) 0 (by decide) lt
    exact (r.mono J (sub (by simp [D])) z (sub (by simp [D])) jz).ne fixed
  rcases (Order.le_of_lt_add_one (mv.trans_eq vi)).eq_or_lt with eq|lt
  · obtain ⟨A,al,test⟩ := forced
    obtain ⟨g,r⟩ := e.respond (A ∪ D) (by
      intro a ha
      exact (Finset.mem_union.mp ha).elim (al a) (dl a))
    have up := test _ Finset.subset_union_left g r
    have high := up.trans_lt (r.mono J (by simp [D]) z (by simp [D]) jz)
    have gz : g (z+1) = z := by
      rw [← vi]
      exact (r.pin i hi.le (by simp [vi,D])).trans eq
    have low := (r.mono z (by simp [D]) (z+1) (by simp [D]) (lt_add_one _)).trans_eq gz
    have R := H.quiet.limit H.pos jz.le (((lt_add_one _).trans zv).le.trans vm)
      (fun _ h => (succ_below_square (h.trans_eq zs)).trans_eq zs.symm)
      (by rw [zs]; exact H.quiet.square H.pos)
    have S : Reach (g z) (g (z+1)) := r.keep 0 _ _ R
      (fun _ _ => ⟨by simp [D],by simp [D]⟩)
    exact (succ_below_square (low.trans_eq zs)).not_ge
      (zs.symm.le.trans (gz.ge.trans (H.short gl _ high (low.trans_eq zs) _ S)))
  have C := H.quiet.square H.pos _ ju (lt.trans_eq zs)
    ((mv.trans (e.shape.right i n hi le_rfl)).trans_le vm)
  exact mv.ne (Control.fixed e hi forced C)

/-- The only nontrivial proper pin at any of the three final roofs
lands at z. Any earlier proper pins lie strictly below J. -/
private theorem pair_move (jz : J < z) (zs : z = J+ω*ω)
    (pin : UnitPin J z) (pq : UnitPin (f J) q) (r : Reach (f J) J)
    (e : E n u v) (sh : Shape n (f ∘ u) (f ∘ v))
    (zv : z ≤ v n) (top : v n ≤ z+1+1) (vm : v n ≤ M)
    (fz : f z = q) (fs : f (z+1) = q+1) (qj : q < J)
    (early : ∀ i ≤ n, u i < z → f (u i) < q)
    (pre : ∀ i ≤ n, u i < J → f (u i) < f J)
    (high : ∀ i ≤ n, J ≤ u i → f J ≤ f (u i))
    (i : ℕ) (hn : i < n) (mv : u i < v i) :
    E n (f ∘ u) (f ∘ v) := by
  have jv := jz.le.trans zv
  have ju : J ≤ u i := le_of_not_gt fun lt => mv.ne (H.quiet _ _ _ e jv vm i hn lt)
  have vz : v i ≤ z := by
    rcases (Order.le_of_lt_add_one ((e.shape.right i n hn le_rfl).trans_le top)).eq_or_lt with h|h
    · exact (H.pair_last gl jz zs pin e vm hn ju mv h).elim
    exact Order.le_of_lt_add_one h
  have uz := mv.trans_le vz
  have C := H.quiet.square H.pos _ ju (uz.trans_eq zs) (uz.trans_le (zv.trans vm))
  obtain ⟨last,low,_⟩ := H.quiet.movement H.pos e vm hn ju mv C
  have eq := vz.eq_of_not_lt fun lt =>
    (succ_below_square (lt.trans_eq zs)).not_ge (zs.ge.trans (zv.trans_eq last.symm))
  have roof : v n = z+1 := last.symm.trans (congrArg (· + 1) eq)
  have size : n = i+1 := by
    by_contra no
    have j : i+1 < n := by omega
    have a := e.shape.right i (i+1) (Nat.lt_succ_self _) j.le
    have b := e.shape.right (i+1) n j le_rfl
    exact (Order.add_one_le_of_lt a).not_gt (b.trans_eq last.symm)
  subst n
  have fu := early _ hn.le uz
  have ju' := high _ hn.le ju
  have pos : 0 < i ∨ f J = f (u i) := by
    rcases Nat.eq_zero_or_pos i with rfl|h
    · right
      rcases ju.eq_or_lt with eq'|lt
      · exact congrArg f eq'
      have force : Forces J J 1 u v :=
        ⟨{J},by simp [jz.trans_le zv],fun _ sub _ h => (h.fix J (sub (by simp)) lt).ge⟩
      exact (mv.ne (Control.fixed e hn force C)).elim
    exact .inl h
  apply unit_raise_of_reach pq ju' fu (r.lower ju' (fu.trans qj).le) pos sh _ rfl
    ((congrArg f eq).trans fz) ((congrArg f roof).trans fs)
  intro j hj
  have h := low j hj
  exact ⟨congrArg f (H.quiet _ _ _ e jv vm _ (hj.trans hn) h),pre j (hj.trans hn).le h⟩

omit H gl in
/-- A jump from z+1 fixes neither a last proper z nor an empty prefix. -/
private theorem pair_gap (e : E n u v) (left : u n = z+1) (right : v n = z+1+1)
    (eq : ∀ i < n, u i = v i) : 0 < n ∧ ∀ i < n, v i < z := by
  classical
  obtain ⟨h,r⟩ := e.respond {z,z+1} (by
    simp [right])
  have hz := (Order.le_of_lt_add_one
    (((r.bound (z+1) (by simp)).trans_eq left)))
  have drop := (r.mono z (by simp) (z+1) (by simp) (lt_add_one _)).trans_le hz
  constructor
  · rcases Nat.eq_zero_or_pos n with rfl|h
    · exact (drop.ne (r.fix z (by simp) ((lt_add_one _).trans_eq left.symm))).elim
    exact h
  intro i hi
  have b := ((eq _ hi).symm.trans_lt (e.shape.left _ _ hi le_rfl)).trans_eq left
  refine (Order.le_of_lt_add_one b).lt_of_ne ?_
  intro h'
  have zpin := r.pin i hi.le (by simp [h'])
  rw [h',eq _ hi,h'] at zpin
  exact drop.ne zpin

/-- Transport rows with fixed proper pins. Two different cuts supply
the automatic cases, according to the location of the left roof. -/
private theorem pair_fixed (zs : z = J+ω*ω)
    (e : E n u v) (sh : Shape n (f ∘ u) (f ∘ v))
    (zv : z ≤ v n) (top : v n ≤ z+1+1) (vm : v n ≤ M)
    (eq : ∀ i < n, u i = v i)
    (fix : ∀ i ≤ n, u i < J → f (u i) = u i)
    (pre : ∀ i ≤ n, u i < J → f (u i) < f J)
    (high : ∀ i ≤ n, J ≤ u i → f J ≤ f (u i))
    (early : ∀ i ≤ n, u i < z → f (u i) < q)
    (fz : f z = q) (fs : f (z+1) = q+1)
    (r : Reach (f J) J) (rq : Reach q J) (down : f (v n) ≤ J) :
    E n (f ∘ u) (f ∘ v) := by
  have same (i) (hi : i < n) : (f ∘ u) i = (f ∘ v) i := congrArg f (eq _ hi)
  rcases (e.shape.le n le_rfl).eq_or_lt with sameTop|lt
  · exact fixed_pins_of_reach sh (by
      change Reach (f (u n)) (f (v n))
      rw [sameTop]
      exact reach_refl _) same
  rcases lt_or_ge (u n) z with lo|hi
  · have jz : J < z := (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_eq zs.symm
    rcases lt_or_ge (u n) J with low|high'
    · apply roof_only e sh _ _ (down.trans (jz.le.trans zv))
      · intro i hi
        have h := fix i hi.le ((e.shape.left _ _ hi le_rfl).trans low)
        exact ⟨h,by rwa [← eq i hi]⟩
      rw [fix _ le_rfl low]
      exact reach_refl _
    have h := high n le_rfl high'
    have R := r.lower (h.trans (sh.le _ le_rfl)) down
    have gap := (succ_below_square (lo.trans_eq zs)).trans_le (zs.ge.trans zv)
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · have U : u 0 = J := high'.eq_of_not_lt (fun hu => by
        have rv : Reach (u 0) (v 0) := by
          refine e.congr ?_ ?_ <;> intro i hi <;> obtain rfl := Nat.le_zero.mp hi <;> rfl
        exact gap.not_ge (H.short gl _ hu (lo.trans_eq zs) _ rv)) |>.symm
      apply fixed_pins_of_reach sh _ same
      change Reach (f (u 0)) (f (v 0))
      rwa [U]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hk := Nat.lt_succ_self k
    have uk : u k < J := by
      by_contra! jk
      have A := H.high_last gl e (lo.trans_eq zs) gap vm hk jk
      have B := (e.shape.left k _ hk le_rfl).trans lo
      have C := succ_below_square (((eq _ hk).symm.trans_lt B).trans_eq zs)
      exact C.not_ge (zs.ge.trans (zv.trans_eq A.symm))
    refine E_of_reach_between sh (fun i hi => same i (Nat.lt_succ_of_le hi)) ?_ h R
    change f (v k) < f J
    rw [← eq _ hk]
    exact pre _ hk.le uk
  rcases hi.eq_or_lt with a|a
  · have fq : f (u n) = q := (congrArg f a.symm).trans fz
    apply fixed_pins_of_reach sh _ same
    change Reach (f (u n)) (f (v n))
    rw [fq]
    exact rq.lower (fq.ge.trans (sh.le _ le_rfl)) down
  have left := (Order.le_of_lt_add_one (lt.trans_le top)).antisymm (Order.add_one_le_of_lt a)
  have right := top.antisymm (Order.add_one_le_of_lt (left.symm.trans_lt lt))
  obtain ⟨hn,small⟩ := pair_gap e left right eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hk := Nat.lt_succ_self k
  have a' : q ≤ f (u (k+1)) := by
    rw [left,fs]
    exact (lt_add_one _).le
  refine E_of_reach_between sh (fun i hi => same i (Nat.lt_succ_of_le hi))
    ?_ a' (rq.lower (a'.trans (sh.le _ le_rfl)) down)
  change f (v k) < q
  rw [← eq _ hk]
  exact early _ hk.le ((eq _ hk).trans_lt (small k hk))

/-- A finite copy of the strict prefix with a marked target reaching J
extends by mapping z, z+1, z+2 to q, q+1, J respectively. -/
theorem second_pin (hz : z = J+ω*ω) (pin : UnitPin J z) (top : z+1+1 ≤ M)
    (copy : ∀ D : Finset Point, (∀ a ∈ D, a < z) →
      ∃ (g : Point → Point) (q : Point), PosMap (insert J D) g ∧
        (∀ a ∈ D, a < J → g a = a) ∧ (∀ a ∈ insert J D, J ≤ a → g a < q) ∧
        q+1 < J ∧ Reach q J ∧ Reach (g J) J ∧ UnitPin (g J) q) :
    UnitPin J (z+1+1) := by
  classical
  have jz : J < z := (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_eq hz.symm
  have zz := lt_add_one z
  have zz' := lt_add_one (z+1)
  have jt := jz.trans (zz.trans zz')
  unfold UnitPin
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,fun F low => ?_⟩
  · intro i j ij hj
    interval_cases j <;> interval_cases i
    simp [cons]
  · intro i j ij hj
    interval_cases j <;> interval_cases i
    simp [cons]
  · intro i hi
    interval_cases i
    exacts [jt.le,add_le_add_left jt.le (1 : Point)]
  let D := F.filter (· < z)
  let A := insert J D
  have ja : J ∈ A := Finset.mem_insert_self _ _
  obtain ⟨g,q,P,fix,below,qj,rq,r,pq⟩ := copy D (fun a ha => (Finset.mem_filter.mp ha).2)
  have qj' := (lt_add_one q).trans qj
  have gj : g J < q := below _ ja le_rfl
  have mem (a) (ha : a ∈ F) (az : a < z) : a ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,az⟩)
  have bound (a) (ha : a ∈ F) : a ≤ z+1+1 := Order.le_of_lt_add_one (low a ha)
  let f (a : Point) := if a < z then g a else if a = z then q else
    if a = z+1 then q+1 else J
  have eq (a) (az : a < z) : f a = g a := if_pos az
  have fj := eq J jz
  have fz : f z = q := by simp [f]
  have fs : f (z+1) = q+1 := by simp [f,zz.not_gt,zz.ne']
  have ft : f (z+1+1) = J := by simp [f,(zz.trans zz').not_gt,(zz.trans zz').ne',zz'.ne']
  have fixed (a) (ha : a ∈ F) (aj : a < J) : f a = a :=
    (eq a (aj.trans jz)).trans (fix _ (Finset.mem_filter.mpr ⟨ha,aj.trans jz⟩) aj)
  have pre (a) (ha : a ∈ F) (aj : a < J) : f a < f J := by
    rw [eq _ (aj.trans jz),fj]
    exact P.mono _ (mem a ha (aj.trans jz)) _ ja aj
  have early (a) (ha : a ∈ F) (az : a < z) : f a < q := by
    rcases lt_or_ge a J with aj|aj
    · exact (pre _ ha aj).trans (fj.trans_lt gj)
    exact (eq a az).trans_lt (below _ (mem _ ha az) aj)
  have upper (a) (ha : a ∈ F) (za : z ≤ a) : a = z ∨ a = z+1 ∨ a = z+1+1 := by
    rcases za.eq_or_lt with h|h
    · exact .inl h.symm
    rcases (Order.add_one_le_of_lt h).eq_or_lt with b|b
    · exact .inr (.inl b.symm)
    exact .inr (.inr ((bound a ha).antisymm (Order.add_one_le_of_lt b)))
  have high (a) (ha : a ∈ F) (za : z ≤ a) : q ≤ f a := by
    rcases upper _ ha za with rfl|rfl|rfl
    · exact fz.ge
    · exact (lt_add_one _).le.trans_eq fs.symm
    exact qj'.le.trans_eq ft.symm
  have down (a) (ha : a ∈ F) : f a ≤ J := by
    rcases lt_or_ge a z with az|az
    · exact ((early _ ha az).trans qj').le
    rcases upper _ ha az with rfl|rfl|rfl
    exacts [fz.le.trans qj'.le,fs.le.trans qj.le,ft.le]
  have mid (a) (ha : a ∈ F) (ja' : J ≤ a) : f J ≤ f a := by
    rcases lt_or_ge a z with az|az
    · rcases ja'.eq_or_lt with h|h
      · exact (congrArg f h).le
      rw [fj,eq _ az]
      exact (P.mono _ ja _ (mem _ ha az) h).le
    exact (fj.trans_lt gj).le.trans (high _ ha az)
  have mono (a) (ha : a ∈ F) (b) (hb : b ∈ F) (ab : a < b) : f a < f b := by
    rcases lt_or_ge a z with az|za
    · rcases lt_or_ge b z with bz|zb
      · rw [eq _ az,eq _ bz]
        exact P.mono _ (mem _ ha az) _ (mem _ hb bz) ab
      exact (early _ ha az).trans_le (high _ hb zb)
    have a' := Order.le_of_lt_add_one (ab.trans_le (bound _ hb))
    have b' := Order.add_one_le_of_lt (za.trans_lt ab)
    rcases a'.eq_or_lt with a'|a'
    · have b'' := (bound _ hb).antisymm (Order.add_one_le_of_lt (a'.symm.trans_lt ab))
      rw [a',b'',fs,ft]
      exact qj
    have a'' := (Order.le_of_lt_add_one a').antisymm za
    rw [a'',fz]
    rcases b'.eq_or_lt with b'|b'
    · rw [← b',fs]
      exact lt_add_one _
    rw [(bound _ hb).antisymm (Order.add_one_le_of_lt b'),ft]
    exact qj'
  refine ⟨f,mono,fixed,?_,fun a ha => (down _ ha).trans_lt (lt_add_one _),?_⟩
  · intro i hi h
    interval_cases i
    · exact ft
    exact ((lt_irrefl _) (low _ h)).elim
  intro n u v e onF
  rcases lt_or_ge (v n) z with vz|zv
  · have small (i) (hi : i ≤ n) : v i < z := by
      rcases hi.eq_or_lt with rfl|h
      exacts [vz,(e.shape.right _ _ h le_rfl).trans vz]
    have left (i) (hi : i ≤ n) := (e.shape.le _ hi).trans_lt (small _ hi)
    have E' := P.keep n _ _ e (fun i hi =>
      ⟨mem _ (onF i hi).1 (left _ hi),mem _ (onF i hi).2 (small _ hi)⟩)
    exact E'.congr (fun i h => (eq _ (left i h)).symm) (fun i h => (eq _ (small i h)).symm)
  have sh := shape_map mono e.shape onF
  have roof := bound _ (onF n le_rfl).2
  have rr : Reach (f J) J := fj.symm ▸ r
  have pp : UnitPin (f J) q := fj.symm ▸ pq
  have early' (i) (hi : i ≤ n) := early _ (onF i hi).1
  have pre' (i) (hi : i ≤ n) := pre _ (onF i hi).1
  have mid' (i) (hi : i ≤ n) := mid _ (onF i hi).1
  by_cases same : ∀ i < n, u i = v i
  · exact H.pair_fixed gl hz e sh zv roof (roof.trans top) same
      (fun i hi => fixed _ (onF i hi).1) pre' mid' early' fz fs rr rq (down _ (onF n le_rfl).2)
  push Not at same
  obtain ⟨i,hi,ne⟩ := same
  exact H.pair_move gl jz hz pin pp rr e sh zv roof (roof.trans top) fz fs qj'
    early' pre' mid' i hi ((e.shape.le i hi.le).lt_of_ne ne)

#print axioms second_pin

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Exact -/

/-! The first two-step point, and the exact content of the second pin. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open scoped Ordinal
set_option linter.unusedSectionVars false
variable {J L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open DotEClosurePrincipalDesert (S C)

theorem stop_after_two {z : Point} (jz : J < z)
    (short : ∀ p, J < p → p < z → ∀ q, Reach p q → q ≤ p+1)
    (r : Reach z (z+1+1)) :
    ∀ q, Reach z q → q ≤ z+1+1 := by
  classical
  intro q e
  by_contra! high
  let F : Finset Point := {J,z,z+1,z+1+1}
  have a := lt_add_one z
  have b := lt_add_one (z+1)
  have j : J ∈ F := by simp [F]
  have x : z ∈ F := by simp [F]
  have y : z+1 ∈ F := by simp [F]
  have w : z+1+1 ∈ F := by simp [F]
  obtain ⟨f,P⟩ := e.respond F (by
    simp [F,jz.trans (a.trans (b.trans high)),a.trans (b.trans high),b.trans high,high])
  have h : Reach (f z) (f (z+1+1)) := P.keep 0 _ _ r (fun _ _ => ⟨x,w⟩)
  have lo := (P.fix _ j jz).symm.trans_lt (P.mono _ j _ x jz)
  exact ((Order.add_one_le_of_lt (P.mono _ x _ y a)).trans_lt (P.mono _ y _ w b)).not_ge
    (short _ lo (P.bound _ x) _ h)

def Cofinal (J M : Point) : Prop :=
  ∀ e < J, ∃ p d, e < d ∧ d < J ∧ Barrier p d M ∧ d+J=J

def CopyToRoot (J z : Point) : Prop :=
  ∀ D : Finset Point, (∀ a ∈ D, a < z) →
    ∃ (g : Point → Point) (q : Point), PosMap (insert J D) g ∧
      (∀ a ∈ D, a < J → g a = a) ∧ (∀ a ∈ insert J D, J ≤ a → g a < q) ∧
      q+1 < J ∧ Reach q J ∧ Reach (g J) J ∧ UnitPin (g J) q

namespace UnblockedRoot
variable {y z : Point} (H : UnblockedRoot L M y J) (gl : Guard M L)
include H gl

theorem exact_two :
    ∀ q, Reach (J+ω*ω) q → q ≤ J+ω*ω+1+1 :=
  stop_after_two (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos))
    (H.short gl) (H.double_free gl)

theorem pin_at_square (cof : Cofinal J M) : UnitPin J (J+ω*ω) :=
  H.direct gl cof _ (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)) le_rfl
    (Ordinal.isSuccLimit_add _ (Ordinal.isSuccLimit_mul_right omega0_pos isSuccLimit_omega0))

theorem copy_iff (cof : Cofinal J M) (hz : z = J+ω*ω) :
    CopyToRoot J z ↔ UnitPin J (z+1+1) := by
  classical
  have jz : J < z := (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_eq hz.symm
  have pin : UnitPin J z := hz.symm ▸ H.pin_at_square gl cof
  have double : Reach z (z+1+1) := hz.symm ▸ H.double_free gl
  have zm : z+1+1 ≤ M := by
    have e : z+1+1 < z+ω := by
      rw [add_assoc]
      exact add_lt_add_right (by simpa only [Nat.cast_add,Nat.cast_one] using Ordinal.natCast_lt_omega0 (1+1)) _
    exact e.le.trans ((by rw [hz]; exact H.beyond gl (H.double_free gl) : z+ω ≤ y).trans H.below.le)
  refine ⟨H.second_pin gl hz pin zm,?_⟩
  intro second D lo
  let F := insert (J+1) (insert z (insert (z+1) (insert (z+1+1) (insert J D))))
  have sub : insert J D ⊆ F := by intro a ha; simp [F,ha]
  have hj : J ∈ F := by simp [F]
  have ha : J+1 ∈ F := by simp [F]
  have b : z ∈ F := by simp [F]
  have c : z+1 ∈ F := by simp [F]
  have d : z+1+1 ∈ F := by simp [F]
  have s := lt_add_one z
  have t := lt_add_one (z+1)
  have u := lt_add_one (z+1+1)
  have low : ∀ a ∈ F, a < z+1+1+1 := by
    intro a h
    simp only [F,Finset.mem_insert] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|h
    exacts [(Order.add_one_le_of_lt jz).trans_lt (s.trans (t.trans u)),s.trans (t.trans u),
      t.trans u,u,jz.trans (s.trans (t.trans u)),(lo _ h).trans (s.trans (t.trans u))]
  obtain ⟨g,P⟩ := second.respond F low
  have endp : g (z+1+1) = J := P.pin 0 (by decide) d
  have r : Reach (g z) (g (z+1+1)) := P.keep 0 _ _ double (fun _ _ => ⟨b,d⟩)
  have l : Reach (g J) (g (z+1+1)) :=
    P.keep 0 _ _ (H.root.lower (jz.trans (s.trans t)).le zm) (fun _ _ => ⟨hj,d⟩)
  rw [endp] at r l
  refine ⟨g,g z,(posMap_of_response P).sub sub,
    fun a h aj => P.fix _ (sub (Finset.mem_insert_of_mem h)) aj,?_,
    (Order.add_one_le_of_lt (P.mono _ b _ c s)).trans_lt ((P.mono _ c _ d t).trans_eq endp),r,l,
    (pin.map jz (posMap_of_response P) hj ha b c).unit⟩
  intro a h _
  apply P.mono a (sub h) z b
  rcases Finset.mem_insert.mp h with rfl|h
  exacts [jz,lo _ h]

#print axioms exact_two
#print axioms copy_iff
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Extension -/

/-!
# Escape and finite copies through the first block past the square

The two-step reach controls the endpoint once a test controls the root.
Finite successors inherit that control. Thus every finite diagram through
the block admits a copy lowering the root. Including one later point makes
all earlier images strictly below M. Reflecting these images along the
reach from J to M fixes the lowered root and puts the whole diagram below J.
-/

namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open CodexEClosureCut (succ_below)
open scoped Ordinal

variable {J M d z : Point}

/-- Relative tests extend from a point through its finite successors. -/
theorem Relative.finite_tail (U : Relative J d M z) (t : Point) (zt : z ≤ t)
    (th : t < z+ω) (td : t ≤ d) : Relative J d M t := by
  have e := Ordinal.add_sub_cancel_of_le zt
  have gap := (add_lt_add_iff_left z).mp (e.trans_lt th)
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp gap
  rw [hn] at e
  suffices V : ∀ k : ℕ, z + (k : Point) ≤ d → Relative J d M (z + (k : Point)) by
    exact e ▸ V n (e.le.trans td)
  intro k
  induction k with
  | zero => intro _; simpa using U
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    intro hd
    have h := (lt_add_one _).trans_le hd
    exact (ih h.le).next h

namespace UnblockedRoot
variable {L y : Point} (H : UnblockedRoot L M y J)
include H

/-- The endpoint of the square inherits relative control by its two-step reach. -/
theorem relative_square (gl : Guard M L) (cap : J+ω*ω+1+1 ≤ d)
    (test : Relative J d M J) : Relative J d M (J+ω*ω) := by
  classical
  let z := J+ω*ω
  have jz : J < z := lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)
  obtain ⟨V,jv,_,vl,g⟩ := test
  let G := insert z (insert (z+1) (insert (z+1+1) V))
  have inc : V ⊆ G := by intro x hx; simp [G,hx]
  have a : z ∈ G := by simp [G]
  have b : z+1 ∈ G := by simp [G]
  have c : z+1+1 ∈ G := by simp [G]
  refine ⟨G,inc jv,a,?_,?_⟩
  · intro x hx
    simp only [G,Finset.mem_insert] at hx
    have u : z+1 < d := (lt_add_one _).trans_le cap
    rcases hx with rfl|rfl|rfl|h
    exacts [((lt_add_one _).trans u).le,u.le,cap,vl _ h]
  intro F f sub P t ht jt tm out
  have fj := (g F f (inc.trans sub) P t ht jt tm out).1
  have lo := fj.trans_lt (P.mono J (sub (inc jv)) z (sub a) jz)
  have r : Reach (f z) (f (z+1+1)) :=
    P.keep 0 _ _ (H.double_free gl) (fun _ _ => ⟨sub a,sub c⟩)
  have one := P.mono z (sub a) (z+1) (sub b) (lt_add_one _)
  have two := P.mono (z+1) (sub b) (z+1+1) (sub c) (lt_add_one _)
  exact ⟨fj,le_of_not_gt fun lt =>
    ((Order.add_one_le_of_lt one).trans_lt two).not_ge (H.short gl _ lo lt _ r)⟩

theorem no_relative_tail (gl : Guard M L) (cap : J+ω*ω+1+1 ≤ d)
    (small : d < J+ω*ω+ω) : ¬ Relative J d M J := by
  intro test
  have z : J+ω*ω < d := ((lt_add_one _).trans (lt_add_one _)).trans_le cap
  have jd := (le_self_add : J ≤ J+ω*ω).trans_lt z
  have dm := small.trans_le ((H.beyond gl (H.double_free gl)).trans H.below.le)
  apply H.none d
  refine ⟨jd,dm.le,H.root,H.quiet,?_⟩
  intro t jt td
  rcases lt_or_ge t (J+ω*ω) with lt|ge
  · exact test.of_control (lt.trans z) (H.quiet.square H.pos t jt lt (td.trans_lt dm))
  exact (H.relative_square gl cap test).finite_tail t ge (td.trans_lt small) td

/-- With no relative test through d, every diagram through d escapes. -/
theorem escape_of_not_relative (jd : J ≤ d) (no : ¬ Relative J d M J)
    (D : Finset Point) (lo : ∀ z ∈ D, z ≤ d) :
    ∃ f, PosMap (insert J D) f ∧ f J < J ∧ Reach (f J) J := by
  classical
  let A := insert J D
  have ja : J ∈ A := Finset.mem_insert_self _ _
  by_contra bad
  apply no
  refine ⟨A,ja,ja,?_,?_⟩
  · intro z hz
    exact (Finset.mem_insert.mp hz).elim (fun e => e.le.trans jd) (lo z)
  intro F f sub P b hb jb bm out
  have fj : J ≤ f J := by
    by_contra! drop
    have r : Reach (f J) (f b) :=
      P.keep 0 _ _ (H.root.lower jb bm) (fun _ _ => ⟨sub ja,hb⟩)
    exact bad ⟨f,P.sub sub,drop,r.lower drop.le out⟩
  exact ⟨fj,fj⟩

theorem extended_escape (gl : Guard M L) (D : Finset Point)
    (lo : ∀ z ∈ D, z < J+ω*ω+ω) :
    ∃ f, PosMap (insert J D) f ∧ f J < J ∧ Reach (f J) J := by
  classical
  let z := J+ω*ω
  let A := insert (z+1+1) D
  have a : z+1+1 ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,a⟩
  have h := A.le_max' _ a
  have high : z+1+1 < z+ω := succ_below (succ_below (lt_add_of_pos_right _ omega0_pos))
  have low : A.max' ne < z+ω := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with eq|hm
    exacts [eq.trans_lt high,lo _ hm]
  have jd : J ≤ A.max' ne :=
    (le_self_add : J ≤ z).trans (((lt_add_one _).trans (lt_add_one _)).le.trans h)
  exact H.escape_of_not_relative jd (H.no_relative_tail gl h low)
    D (fun _ hz => A.le_max' _ (Finset.mem_insert_of_mem hz))

/-- One extra test point suffices for the second reflection along J reaching M. -/
theorem prefix_of_escape {T : Point} (jt : J < T) (tm : T ≤ M)
    (lim : ∀ t < T, t+1 < T)
    (escape : ∀ D : Finset Point, (∀ z ∈ D, z < T) →
      ∃ f, PosMap (insert J D) f ∧ f J < J ∧ Reach (f J) J)
    (D : Finset Point) (lo : ∀ z ∈ D, z < T) :
    ∃ f, PosMap (insert J D) f ∧ Reach (f J) J ∧ ∀ z ∈ insert J D, f z < J := by
  classical
  let A := insert J D
  have ja : J ∈ A := Finset.mem_insert_self _ _
  have ne : A.Nonempty := ⟨_,ja⟩
  let p := A.max' ne + 1
  have lt : p < T := by
    apply lim
    rcases Finset.mem_insert.mp (A.max'_mem ne) with eq|hz
    exacts [eq.trans_lt jt,lo _ hz]
  have al (z) (hz : z ∈ A) : z < p := (A.le_max' _ hz).trans_lt (lt_add_one _)
  let G := insert p D
  have gl : ∀ z ∈ G, z < T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    exacts [lt,lo _ hz]
  obtain ⟨f,P,drop,r⟩ := escape G gl
  have sub : A ⊆ insert J G := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|h
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have pg : p ∈ insert J G := by simp [G]
  have fp := H.moved_bound P (sub ja) r p pg (lt.le.trans tm)
  have im (z) (hz : z ∈ A) : f z ∈ A.image f := Finset.mem_image_of_mem _ hz
  obtain ⟨g,R⟩ := H.root.respond (A.image f) (by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact (P.mono _ (sub ha) _ pg (al a ha)).trans_le fp)
  refine ⟨g ∘ f,⟨?_,?_⟩,?_,fun z hz => R.bound _ (im z hz)⟩
  · intro a ha b hb ab
    exact R.mono _ (im _ ha) _ (im _ hb) (P.mono _ (sub ha) _ (sub hb) ab)
  · intro n x y e mem
    exact R.keep _ _ _ ((P.sub sub).keep _ _ _ e mem)
      (fun i h => ⟨im _ (mem i h).1,im _ (mem i h).2⟩)
  change Reach (g (f J)) J
  rwa [R.fix _ (im _ ja) drop]

theorem extended_prefix (gl : Guard M L) (D : Finset Point) (lo : ∀ z ∈ D, z < J+ω*ω+ω) :
    ∃ f, PosMap (insert J D) f ∧ Reach (f J) J ∧ ∀ z ∈ insert J D, f z < J :=
  H.prefix_of_escape ((le_self_add : J ≤ J+ω*ω).trans_lt (lt_add_of_pos_right _ omega0_pos))
    ((H.beyond gl (H.double_free gl)).trans H.below.le) (fun _ => succ_below)
    (H.extended_escape gl) D lo

#print axioms no_relative_tail
#print axioms extended_escape
#print axioms prefix_of_escape
#print axioms extended_prefix
end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Third -/

/-! The first three steps after the short interval. At the third roof,
tests through the second roof suffice to detect every moved source
provided the second unit pin is absent. -/
namespace LogicUnity.CrossRepo.CodexEClosure
open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (flatPin)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open CodexEClosureCut (Quiet Forces)
open scoped Ordinal

namespace UnblockedRoot
variable {L M y J t z : Point}

/-- Tests strictly below the roof bound all lower coordinates from the cut. -/
def BelowTests (J t : Point) : Prop := ∀ a, J ≤ a → a < t →
  ∃ V : Finset Point, (∀ x ∈ V, x < t) ∧ ∀ f, PosMap V f → J ≤ f J → a ≤ f a

/-- The compression argument for a last pin uses absence of a forcing
test, even when the controlling test for its source needs a later point. -/
private theorem free_marker {K m : Point} {n i : ℕ} {x y : ℕ → Point}
     (Q : Quiet K m) (pos : 0 < K) (e : E n x y) (ym : y n ≤ m)
    (hi : i < n) (kx : K ≤ x i) (lt : x i < y i) (no : ¬ Forces K K n x y) :
    E 2 (flatPin 0 K (K+1)) (flatPin 0 (y i) (y i+1)) := by
  classical
  have yn := e.shape.right _ _ hi le_rfl
  have ky := kx.trans_lt lt
  apply Q.marker pos ky
  intro G gl
  let H := insert K (G.filter (· < y i))
  have kh : K ∈ H := Finset.mem_insert_self _ _
  have ne : H.Nonempty := ⟨_,kh⟩
  let t := H.max' ne
  have kt : K ≤ t := H.le_max' _ kh
  have ty : t < y i := by
    have tm : t ∈ H := H.max'_mem ne
    rcases Finset.mem_insert.mp tm with eq|mem
    exacts [eq.trans_lt ky,(Finset.mem_filter.mp mem).2]
  have ng : ¬ Forces K t n x y := fun h =>
    no (Q.force_of pos e ym kt ((Order.add_one_le_of_lt ty).trans_lt yn) h)
  let V := insert t (insert (y i) G)
  have vl : ∀ z ∈ V, z < y n := by
    intro z hz
    simp only [V,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|h
    exacts [ty.trans yn,yn,(gl _ h).trans_lt yn]
  unfold Forces at ng
  push Not at ng
  obtain ⟨W,sub,f,r,ft⟩ := ng V vl
  have gg : G ⊆ W := fun z hz => sub (by simp [V,hz])
  have tw : t ∈ W := sub (Finset.mem_insert_self _ _)
  have pin := r.pin i hi.le (sub (by simp [V]))
  refine ⟨f,(posMap_of_response r).sub gg,kx.trans_eq pin.symm,
    pin.le.trans ((lt.trans yn).le.trans ym),?_⟩
  intro z hz zp
  have zt : z ≤ t := H.le_max' _ (by simp [H,hz,zp])
  rcases zt.eq_or_lt with rfl|lt
  exacts [ft,(r.mono _ (gg hz) _ tw lt).trans ft]

/-- The prefix extension argument uses only the copies of the strict
prefix and the two indicated classifications at the roof. -/
private theorem extend_copies {t : Point} (jt : J < t)
    (escape : ∀ D : Finset Point, (∀ x ∈ D, x < t) →
      ∃ f, PosMap (insert J D) f ∧ Reach (f J) J ∧ ∀ x ∈ insert J D, f x < J)
    (same : ∀ {n : ℕ} {u v : ℕ → Point}, E n u v → v n = t → u n = t →
      ∀ i ≤ n, u i = v i)
    (flat : ∀ {n : ℕ} {u v : ℕ → Point}, E n u v → v n = t → u n < t →
      (∀ i < n, u i < J ∧ u i = v i) ∧ (0 < n ∨ u n ≤ J))
    (G : Finset Point) (low : ∀ z ∈ G, z ≤ t) :
    ∃ g, PosMap G g ∧ g t = J ∧ ∀ z ∈ G, z < t → g z < J := by
  classical
  let D := G.filter (· < t)
  obtain ⟨f,P,r,down⟩ := escape D
    (fun z hz => (Finset.mem_filter.mp hz).2)
  let A := insert J D
  have ja : J ∈ A := Finset.mem_insert_self _ _
  have mem {z} (hz : z ∈ G) (zt : z < t) : z ∈ A :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,zt⟩)
  let g := Function.update f t J
  have eq {z} (zt : z < t) : g z = f z := Function.update_of_ne zt.ne _ _
  have gt : g t = J := Function.update_self ..
  have sm (z) (hz : z ∈ G) (zt : z < t) : g z < J :=
    (eq zt).trans_lt (down z (mem hz zt))
  have ord : ∀ z ∈ G, ∀ w ∈ G, z < w → g z < g w := by
    intro z hz w hw zw
    have zt := zw.trans_le (low _ hw)
    rcases (low _ hw).eq_or_lt with e|lt
    · rw [e,gt]; exact sm _ hz zt
    rw [eq zt,eq lt]
    exact P.mono _ (mem hz zt) _ (mem hw lt) zw
  refine ⟨g,⟨ord,?_⟩,gt,sm⟩
  intro n u v e onG
  have sh := shape_map ord e.shape onG
  rcases (low _ (onG n le_rfl).2).eq_or_lt with top|lo
  · rcases ((e.shape.le n le_rfl).trans_eq top).eq_or_lt with ut|ut
    · exact (E.refl sh.left).congr (fun _ _ => rfl)
        (fun i h => congrArg g (same e top ut i h))
    obtain ⟨early,nonempty⟩ := flat e top ut
    have ua (i) (h : i ≤ n) : u i < t := by
      rcases h.eq_or_lt with rfl|l
      exacts [ut,(early _ l).1.trans jt]
    have va (i) (h : i < n) : v i < J := (early _ h).2.symm.trans_lt (early _ h).1
    rcases le_or_gt (u n) J with uj|ju
    · have a := e.weaken (e := u n) (c := J) le_rfl uj (jt.le.trans_eq top.symm)
        va (.inr rfl)
      have b := P.keep _ _ _ a (by
        intro i hi
        rcases hi.eq_or_lt with rfl|h
        · rw [Function.update_self,Function.update_self]
          exact ⟨mem (onG _ le_rfl).1 ut,ja⟩
        · rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
          exact ⟨mem (onG _ h.le).1 (ua _ h.le),mem (onG _ h.le).2 ((va _ h).trans jt)⟩)
      have rr : Reach ((f ∘ Function.update v n J) n) J := by simpa using r
      refine (b.lift rr).congr ?_ ?_
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · simp only [Function.comp_apply,Function.update_self]; exact (eq ut).symm
        · simp only [Function.comp_apply,Function.update_of_ne h.ne]
          exact (eq (ua _ h.le)).symm
      · intro i hi
        rcases hi.eq_or_lt with rfl|h
        · simp only [Function.comp_apply,Function.update_self,top,gt]
        · simp only [Function.comp_apply,Function.update_of_ne h.ne]
          exact (eq ((va _ h).trans jt)).symm
    have hn := nonempty.resolve_right ju.not_ge
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have lk : k < k+1 := Nat.lt_succ_self _
    have mid : f J ≤ g (u (k+1)) := by
      rw [eq ut]
      exact (P.mono _ ja _ (mem (onG _ le_rfl).1 ut) ju).le
    have vk := va k lk
    have pk : g (v k) < f J := by
      rw [eq (vk.trans jt)]
      exact P.mono _ (mem (onG _ lk.le).2 (vk.trans jt)) _ ja vk
    refine E_of_reach_between sh (fun i h => congrArg g (early _ (h.trans_lt lk)).2)
      pk mid ?_
    change Reach (f J) (g (v (k+1)))
    rw [top,gt]
    exact r
  · have va (i) (h : i ≤ n) : v i < t := by
      rcases h.eq_or_lt with rfl|lt
      exacts [lo,(e.shape.right _ _ lt le_rfl).trans lo]
    have ua (i) (h : i ≤ n) := (e.shape.le i h).trans_lt (va _ h)
    have b := P.keep n _ _ e (fun i h =>
      ⟨mem (onG _ h).1 (ua i h),mem (onG _ h).2 (va i h)⟩)
    exact b.congr (fun i h => (eq (ua i h)).symm) (fun i h => (eq (va i h)).symm)

variable (H : UnblockedRoot L M y J)
include H

theorem third_tests (gl : Guard M L) (hz : z = J+ω*ω) :
    BelowTests J (z+1+1+1) := by
  classical
  have R : Reach z (z+1+1) := by rw [hz]; exact H.double_free gl
  have jz : J < z := (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_eq hz.symm
  have zt := (lt_add_one z).trans ((lt_add_one _).trans (lt_add_one _))
  intro a ja at'
  rcases lt_or_ge a z with az|za
  · have sm := az.trans_eq hz
    obtain ⟨D,dl,C⟩ := H.quiet.square H.pos _ ja sm
      (sm.trans_le ((H.interval gl).trans H.below.le))
    exact ⟨D,fun u hu => ((dl _ hu).trans (Order.add_one_le_of_lt az)).trans_lt zt,C⟩
  let V : Finset Point := {J,z,z+1,z+1+1}
  have js : J ∈ V := by simp [V]
  have b : z ∈ V := by simp [V]
  have c : z+1 ∈ V := by simp [V]
  have d : z+1+1 ∈ V := by simp [V]
  refine ⟨V,?_,?_⟩
  · intro u hu
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl
    exacts [jz.trans zt,zt,(lt_add_one _).trans (lt_add_one _),lt_add_one _]
  intro f P high
  have one := P.mono _ b _ c (lt_add_one _)
  have two := P.mono _ c _ d (lt_add_one _)
  have fz : z ≤ f z := by
    by_contra! lt
    have rr : Reach (f z) (f (z+1+1)) := P.keep 0 _ _ R (fun _ _ => ⟨b,d⟩)
    exact ((Order.add_one_le_of_lt one).trans_lt two).not_ge
      (H.short gl _ (high.trans_lt (P.mono _ js _ b jz)) (lt.trans_eq hz) _ rr)
  have fs := Order.add_one_le_of_lt (fz.trans_lt one)
  have ft := Order.add_one_le_of_lt (fs.trans_lt two)
  rcases za.eq_or_lt with e|e
  · rwa [← e]
  rcases (Order.add_one_le_of_lt e).eq_or_lt with s|s
  · rwa [← s]
  rw [(Order.le_of_lt_add_one at').antisymm (Order.add_one_le_of_lt s)]
  exact ft

variable {n : ℕ} {u v : ℕ → Point}

omit H in
private theorem force_lower (tests : BelowTests J t)
    (e : E n u v) (top : v n = t) (force : Forces J J n u v)
    (a : Point) (ja : J ≤ a) (at' : a < t) (D : Finset Point) (dl : ∀ b ∈ D, b < t) :
    ∃ (F : Finset Point) (f : Point → Point), D ⊆ F ∧ a ∈ F ∧
      Response n u v E E F f ∧ a ≤ f a := by
  classical
  obtain ⟨V,vl,test⟩ := tests a ja at'
  obtain ⟨W,wl,up⟩ := force
  let F := insert a (D ∪ V ∪ W)
  have sub : V ⊆ F := by intro b hb; simp [F,hb]
  have incl : W ⊆ F := by intro b hb; simp [F,hb]
  obtain ⟨f,r⟩ := e.respond F (by
    intro b hb
    simp only [F,Finset.mem_insert,Finset.mem_union] at hb
    rcases hb with rfl|(h|h)|h
    exacts [at'.trans_eq top.symm,(dl _ h).trans_eq top.symm,(vl _ h).trans_eq top.symm,wl _ h])
  exact ⟨F,f,by intro b hb; simp [F,hb],Finset.mem_insert_self _ _,r,
    test f ((posMap_of_response r).sub sub) (up F incl f r)⟩

private theorem tested_fixed
    (cof : ∀ e < J, ∃ p d, e < d ∧ d < J ∧ Barrier p d M ∧ d+J=J)
    (jt : J < t) (tm : t < M) (tests : BelowTests J t)
    (no : ∀ a, J < a → a+1 = t → ¬UnitPin J a)
    (e : E n u v) (top : v n = t) (i : ℕ) (hi : i < n) : u i = v i := by
  classical
  have vm := top.le.trans tm.le
  rcases lt_or_ge (u i) J with low|ju
  · exact H.quiet n u v e (jt.le.trans_eq top.symm) vm i hi low
  rcases (e.shape.le _ hi.le).eq_or_lt with eq|mv
  · exact eq
  have vt := (e.shape.right _ _ hi le_rfl).trans_eq top
  have free : ¬ Forces J J n u v := by
    intro h
    obtain ⟨F,f,sub,mem,r,up⟩ := force_lower tests e top h _ ju (mv.trans vt)
      {v i} (by simp [vt])
    have m := sub (Finset.mem_singleton_self _)
    exact (up.trans_lt (r.mono _ mem _ m mv)).ne (r.pin i hi.le m).symm
  have roof := (Order.add_one_le_of_lt vt).eq_of_not_lt fun h =>
    free (H.quiet.force H.pos e vm hi ju (h.trans_eq top.symm))
  exact (no _ (ju.trans_lt mv) roof (H.direct_of_marker cof _ (ju.trans_lt mv) (vt.trans tm)
    (free_marker H.quiet H.pos e vm hi ju mv free))).elim

/-- A strictly controlled interval with a compressible strict prefix has
a direct pin at its roof whenever its predecessor has no direct pin. -/
theorem pin_after_gap
    (cof : ∀ e < J, ∃ p d, e < d ∧ d < J ∧ Barrier p d M ∧ d+J=J)
    (jt : J < t) (tm : t < M) (tests : BelowTests J t)
    (no : ∀ a, J < a → a+1 = t → ¬UnitPin J a)
    (escape : ∀ D : Finset Point, (∀ x ∈ D, x < t) →
      ∃ f, PosMap (insert J D) f ∧ Reach (f J) J ∧ ∀ x ∈ insert J D, f x < J) :
    UnitPin J t := by
  classical
  have same {n : ℕ} {u v : ℕ → Point} (e : E n u v) (top : v n = t) (ut : u n = t)
      (i : ℕ) (hi : i ≤ n) : u i = v i := by
    rcases hi.eq_or_lt with rfl|h
    · exact ut.trans top.symm
    exact H.tested_fixed cof jt tm tests no e top i h
  have flat {n : ℕ} {u v : ℕ → Point} (e : E n u v) (top : v n = t) (ut : u n < t) :
      (∀ i < n, u i < J ∧ u i = v i) ∧ (0 < n ∨ u n ≤ J) := by
    have free (ju : J ≤ u n) (force : Forces J J n u v) : False := by
      obtain ⟨F,f,_,mem,r,up⟩ := force_lower tests e top force _ ju ut ∅ (by simp)
      exact (r.bound _ mem).not_ge up
    constructor
    · intro i hi
      have h := H.tested_fixed cof jt tm tests no e top i hi
      refine ⟨?_,h⟩
      by_contra! ju
      have lt := e.shape.left i n hi le_rfl
      apply free (ju.trans lt.le)
      exact H.quiet.force H.pos e (top.le.trans tm.le) hi ju
        ((Order.add_one_le_of_lt (h.symm.trans_lt lt)).trans_lt (ut.trans_eq top.symm))
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · right
      by_contra! ju
      exact free ju.le ⟨{J},by simp [jt.trans_eq top.symm],
        fun _ sub _ r => (r.fix J (sub (by simp)) ju).ge⟩
    exact .inl pos
  apply H.direct_of_marker cof t jt tm
  apply H.quiet.marker H.pos jt
  intro G low
  obtain ⟨g,P,gt,sm⟩ := extend_copies jt escape same flat G low
  exact ⟨g,P,gt.ge,gt.le.trans H.jm.le,sm⟩

theorem third_pin (gl : Guard M L)
    (cof : ∀ e < J, ∃ p d, e < d ∧ d < J ∧ Barrier p d M ∧ d+J=J)
    {z : Point} (hz : z = J+ω*ω) (no : ¬UnitPin J (z+1+1))
    (escape : ∀ D : Finset Point, (∀ x ∈ D, x < z+1+1+1) →
      ∃ f, PosMap (insert J D) f ∧ Reach (f J) J ∧ ∀ x ∈ insert J D, f x < J) :
    UnitPin J (z+1+1+1) := by
  have jz : J < z := (lt_add_of_pos_right _ (mul_pos omega0_pos omega0_pos)).trans_eq hz.symm
  have jt := jz.trans ((lt_add_one _).trans ((lt_add_one _).trans (lt_add_one _)))
  have small : z+1+1+1 < z+ω := CodexEClosureCut.succ_below
    (CodexEClosureCut.succ_below (CodexEClosureCut.succ_below
      (lt_add_of_pos_right _ omega0_pos)))
  have top : z+ω ≤ y := by rw [hz]; exact H.beyond gl (H.double_free gl)
  refine H.pin_after_gap cof jt (small.trans (top.trans_lt H.below)) (H.third_tests gl hz)
    ?_ escape
  intro a _ h
  have eq : a = z+1+1 := le_antisymm
    (Order.le_of_lt_add_one ((lt_add_one _).trans_eq h))
    (Order.le_of_lt_add_one ((lt_add_one _).trans_eq h.symm))
  rwa [eq]

#print axioms third_tests
#print axioms pin_after_gap
#print axioms third_pin

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure

/-! ## Reset -/

/-! Resetting entries below a root fixed by a bounded positive map.
Choose a barrier after the low entries of the test. At an active row its
exchange property restores the low coordinates. At an inactive row the
reach from the root supplies the new right roof. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsEps0StageOneClosure (E_of_reach_between)

namespace UnblockedRoot
variable {L M y J : Point}

theorem reset_below (H : UnblockedRoot L M y J) (cof : Cofinal J M)
    {F : Finset Point} {f : Point → Point} (P : PosMap F f) (jf : J ∈ F)
    (eq : f J = J) (lo : ∀ z ∈ F, z ≤ M) (cap : ∀ z ∈ F, f z ≤ M) :
    PosMap F (fun a => if a < J then a else f a) := by
  classical
  let A := insert 0 (F.filter (· < J))
  have ne : A.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have small : A.max' ne < J := by
    rcases Finset.mem_insert.mp (A.max'_mem ne) with h|m
    exacts [h.trans_lt H.pos,(Finset.mem_filter.mp m).2]
  obtain ⟨p,d,h,dj,B,_⟩ := cof _ small
  have low (a) (ha : a ∈ F) (aj : a < J) : a ≤ d :=
    (A.le_max' a (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ha,aj⟩))).trans h.le
  let g (a : Point) := if a < J then a else f a
  have gl {a} (aj : a < J) : g a = a := if_pos aj
  have gh {a} (ja : J ≤ a) : g a = f a := if_neg ja.not_gt
  have gj {a} (aj : a ≤ J) : g a = a := by
    rcases aj.eq_or_lt with rfl|lt
    exacts [(gh le_rfl).trans eq,gl lt]
  have up (a) (ha : a ∈ F) (ja : J ≤ a) : J ≤ f a := by
    rcases ja.eq_or_lt with rfl|lt
    exacts [eq.ge,eq.ge.trans (P.mono _ jf _ ha lt).le]
  have ord : ∀ a ∈ F, ∀ b ∈ F, a < b → g a < g b := by
    intro a ha b hb ab
    rcases lt_or_ge b J with l|l
    · rw [gl l,gl (ab.trans l)]
      exact ab
    rw [gh l]
    rcases lt_or_ge a J with k|k
    · rw [gl k]
      exact k.trans_le (up b hb l)
    rw [gh k]
    exact P.mono _ ha _ hb ab
  change PosMap F g
  refine ⟨ord,?_⟩
  intro n x v e mem
  have sh := shape_map ord e.shape mem
  rcases lt_or_ge (v n) J with vj|jv
  · have low' (i) (hi : i ≤ n) : v i < J := by
      rcases hi.eq_or_lt with rfl|lt
      exacts [vj,(e.shape.right _ _ lt le_rfl).trans vj]
    exact e.congr (fun i hi => (gl ((e.shape.le i hi).trans_lt (low' i hi))).symm)
      (fun i hi => (gl (low' i hi)).symm)
  have vm := lo _ (mem n le_rfl).2
  have fv := up _ (mem n le_rfl).2 jv
  have fm := cap _ (mem n le_rfl).2

  by_cases act : Active J n x
  · have xn : J ≤ x n := by
      rcases act with a|⟨i,hi,a⟩
      · rcases Nat.eq_zero_or_pos n with rfl|hn
        exacts [a.le,(a.trans (e.shape.left _ _ hn le_rfl)).le]
      exact a.trans (e.shape.left i n hi le_rfl).le
    have fa : Active p n (f ∘ x) := by
      have pj := B.lt.trans dj
      rcases act with a|⟨i,hi,a⟩
      · exact .inl (pj.trans_le (up _ (mem 0 (Nat.zero_le _)).1 a.le))
      exact .inr ⟨i,hi,pj.le.trans (up _ (mem i hi.le).1 a)⟩
    refine B.exchange _ rfl (P.keep n _ _ e mem) (dj.trans_le fv) fm fa
      sh (gh xn) (gh jv) ?_ ?_
    · rcases lt_or_ge (x 0) J with l|l
      · exact .inl ((gl l).le.trans (low _ (mem 0 (Nat.zero_le _)).1 l))
      exact .inr (gh l)
    intro i hi
    rcases lt_or_ge (x i) J with l|l
    · have k := hi.lt_of_ne (fun eq => l.not_ge (eq.symm ▸ xn))
      have fixed := H.quiet _ _ _ e jv vm i k l
      have vj := fixed.symm.trans_lt l
      exact .inl ⟨congrArg g fixed,(gl vj).le.trans (low _ (mem i hi).2 vj)⟩
    have jvi := l.trans (e.shape.le i hi)
    exact .inr ⟨i,hi,dj.trans_le (up _ (mem i hi).2 jvi),gh l,gh jvi⟩
  have lt (i) (hi : i < n) : x i < J := lt_of_not_ge fun h => act (.inr ⟨i,hi,h⟩)
  have fix (i) (hi : i < n) := H.quiet n x v e jv vm i hi (lt _ hi)
  have r : Reach J (g (v n)) := by rw [gh jv]; exact H.root.lower fv fm
  rcases le_or_gt (x n) J with m|m
  · have w := e.weaken (e := x n) (c := J) le_rfl m jv
      (fun i hi => (fix i hi).symm.trans_lt (lt i hi)) (.inr rfl)
    have R : Reach (Function.update v n J n) (g (v n)) := by simpa using r
    refine (w.lift R).congr ?_ ?_
    · intro i hi
      rcases hi.eq_or_lt with rfl|h
      · rw [Function.update_self]; exact (gj m).symm
      rw [Function.update_of_ne h.ne]; exact (gl (lt _ h)).symm
    intro i hi
    rcases hi.eq_or_lt with rfl|h
    · rw [Function.update_self]; rfl
    rw [Function.update_of_ne h.ne,Function.update_of_ne h.ne]
    exact (gl ((fix _ h).symm.trans_lt (lt _ h))).symm
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact (act (.inl m)).elim
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine E_of_reach_between sh (fun i h => congrArg g (fix _ (Nat.lt_succ_of_le h))) ?_ ?_ r
  · have vj := (fix i (Nat.lt_succ_self i)).symm.trans_lt (lt _ (Nat.lt_succ_self i))
    exact (gl vj).trans_lt vj
  exact (up _ (mem _ le_rfl).1 m.le).trans_eq (gh m.le).symm

#print axioms reset_below

end UnblockedRoot
end LogicUnity.CrossRepo.CodexEClosure
