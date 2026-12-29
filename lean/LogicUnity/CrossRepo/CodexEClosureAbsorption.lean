import LogicUnity.CrossRepo.JointPinsClosureSelfGuardedWalls
import LogicUnity.CrossRepo.DotERelativeGuardRows

/-! Subtracting a limit of walls on a reachable interval.
The sole exception to the unmarked row equivalence is a width-zero
row starting at the left endpoint.

Main results: Base.offset, Base.down_guard, Base.up_guard, Base.guard_period,
gap_absorbs and gap_lower_bound. These are necessary conditions for a gap.
They leave the closure equality itself open. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsStageOneParamThreshold (E_lower_param)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open DotERelativeGuard (WallCof)
open scoped Ordinal

set_option linter.unusedSectionVars false
abbrev Point := Ordinal.{0}
variable {L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}


@[simp] theorem offset_cancel (a b : Point) : a + b - a = b := by
  apply (add_right_inj a).mp
  exact Ordinal.add_sub_cancel_of_le le_self_add

structure Base (L M : Point) : Prop where
  pos : 0 < L
  cof : WallCof L
  toTop : Reach L M

theorem Base.up (B : Base L M) (P : PosMap F f) (hl : L ∈ F)
    (hb : b ∈ F) (lb : L ≤ b) (bm : b ≤ M) (out : L ≤ f b) : L ≤ f L := by
  by_contra! lo
  have h : Reach (f L) (f b) := P.keep 0 _ _ (B.toTop.lower lb bm) fun _ _ => ⟨hl,hb⟩
  obtain ⟨w,fw,wl,W⟩ := B.cof _ lo
  exact ((W.split h (wl.trans_le out)).1).not_ge fw

theorem Base.fixed (B : Base L M) (e : E n x y) (ym : y n ≤ M)
    {i : ℕ} (h : i < n) (xl : x i = L) : y i = L := by
  have ly := xl.ge.trans (e.shape.le i h.le)
  by_contra eq
  have lt := ly.lt_of_ne (Ne.symm eq)
  have yn := e.shape.right _ _ h le_rfl
  obtain ⟨f,R⟩ := e.respond {L,y i} (by simp [lt.trans yn,yn])
  have pin : f (y i) = L := (R.pin i h.le (by simp)).trans xl
  exact (R.mono _ (by simp) _ (by simp) lt).not_ge
    (pin.le.trans (B.up (posMap_of_response R) (by simp) (by simp) ly (yn.le.trans ym) pin.ge))

noncomputable def reset (f : Point → Point) (a : Point) := if a = 0 then 0 else f a

theorem reset_pos (P : PosMap F f) (mem : 0 ∈ F) : PosMap F (reset f) := by
  have W := strongWall_zero.wall
  have mono : ∀ a ∈ F, ∀ b ∈ F, a < b → reset f a < reset f b := by
    intro a ha b hb h
    have b0 := zero_le.trans_lt h
    rw [reset,reset,if_neg b0.ne']
    split
    · exact zero_le.trans_lt (P.mono _ ha _ hb h)
    exact P.mono _ ha _ hb h
  refine ⟨mono,fun k a b e t => ?_⟩
  have sh := shape_map mono e.shape t
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · by_cases a0 : a 0 = 0
    · have b0 : b 0 = 0 := by
        by_contra h
        exact ((W.split e (zero_le.lt_of_ne (Ne.symm h))).1).ne' a0
      exact (E.refl sh.left).congr (fun _ _ => rfl) (by
        intro i hi; obtain rfl : i = 0 := by omega
        simp [a0,b0])
    exact (P.keep _ _ _ e t).congr (by
      intro i hi; obtain rfl : i = 0 := by omega
      simp [reset,a0]) (by
      intro i hi; obtain rfl : i = 0 := by omega
      simp [reset,((zero_le.lt_of_ne (Ne.symm a0)).trans_le (e.shape.le 0 le_rfl)).ne'])
  have h0 := zero_le.trans_lt (e.shape.right 0 k hk le_rfl)
  have hi := (W.split e h0).1
  have ne (a : Point) (h : 0 < a) : reset f a = f a := if_neg h.ne'
  have up (p) (hp : p ∈ F) (h : 0 < p) := zero_le.trans_lt (P.mono _ mem _ hp h)
  refine W.exchange _ rfl (P.keep _ _ _ e t) (up _ (t k le_rfl).2 h0) sh
    (ne _ hi) (ne _ h0) ?_ ?_
  · rcases (zero_le : 0 ≤ a 0).eq_or_lt with z|z
    · left; simp [reset,←z]
    exact .inr (ne _ z)
  intro i h
  rcases (zero_le : 0 ≤ a i).eq_or_lt with z|z
  · have eq := (W.split e h0).2 i h z.ge
    left; simp [←eq,reset,←z]
  have yy := z.trans_le (e.shape.le _ h)
  exact .inr ⟨i,h,up _ (t i h).2 yy,ne _ z,ne _ yy⟩

def Local (L r : Point) : Prop :=
  ∀ k (u v : ℕ → Point), v k < r →
    (E k u v → E k (fun i => L + u i) (fun i => L + v i)) ∧
    (E k (fun i => L + u i) (fun i => L + v i) → (k = 0 → 0 < u 0) → E k u v)

theorem subtract_map (I : Local L r) (h : PosMap (F.image (L + ·)) f)
    (lf : L ≤ f L) (hf : 0 ∈ F) (lo : ∀ t ∈ F, t < r)
    (bd : ∀ t ∈ F, f (L+t) < L+r) :
    PosMap F (fun t => f (L+t) - L) := by
  have inn {z} (hz : z ∈ F) := Finset.mem_image_of_mem (L + ·) hz
  have up (z) (hz : z ∈ F) : L ≤ f (L+z) := by
    rcases (zero_le : 0 ≤ z).eq_or_lt with e|e
    · simpa [←e] using lf
    exact lf.trans (by simpa only [add_zero] using (h.mono _ (inn hf) _ (inn hz) (add_lt_add_right e L)).le)
  have fix {z} (hz : z ∈ F) := add_sub (up _ hz)
  have mono : ∀ z ∈ F, ∀ w ∈ F, z < w → f (L+z)-L < f (L+w)-L := by
    intro z hz w hw zw
    rw [←add_lt_add_iff_left L,fix hz,fix hw]
    exact h.mono _ (inn hz) _ (inn hw) (add_lt_add_right zw _)
  refine ⟨mono,?_⟩
  intro k a b e t
  have im := h.keep k _ _ ((I k _ _ (lo _ (t k le_rfl).2)).1 e)
    fun i hi => ⟨inn (t i hi).1,inn (t i hi).2⟩
  by_cases eq : a 0 = b 0 ∧ k = 0
  · obtain ⟨ab,rfl⟩ := eq
    have s := shape_map (G:=fun z => f (L+z)-L) mono e.shape t
    exact (E.refl s.left).congr (fun _ _ => rfl) (by
      intro i hi; obtain rfl : i = 0 := by omega
      simp [ab])
  apply (I k (fun i => f (L+a i)-L) (fun i => f (L+b i)-L)
    (sub_lt (up _ (t k le_rfl).2) (bd _ (t k le_rfl).2))).2
  · exact im.congr (fun i hi => (fix (t i hi).1).symm) (fun i hi => (fix (t i hi).2).symm)
  intro k0
  subst k
  have lt := (e.shape.le 0 le_rfl).lt_of_ne fun ab => eq ⟨ab,rfl⟩
  have z := (strongWall_zero.wall.split e (zero_le.trans_lt lt)).1
  exact zero_le.trans_lt (mono 0 hf _ (t 0 le_rfl).1 z)

/-- Reading an offset row out of a larger row. The image of L is
kept on the right either by the first parameter or by a tested pin. -/
theorem read_row (B : Base L M) (I : Local L (v k))
    (e : E n x y) (ym : y n ≤ M) (s : Shape k u v)
    (last : x n = L+u k) (roof : y n = L+v k)
    (start : 0 < u 0 → L+u 0 ≤ x 0)
    (anchor : L < x 0 ∨ ∃ j < n, L ≤ x j)
    (pairs : ∀ i < k, 0 < v i → ∃ j < n, x j = L+u i ∧ y j = L+v i) :
    E k u v := by
  classical
  have ex : 0 < u k := by
    rcases anchor with h|⟨j,hj,h⟩
    · have t : x 0 ≤ x n := (Nat.eq_zero_or_pos n).elim
        (fun a => a ▸ le_rfl) (fun a => (e.shape.left _ _ a le_rfl).le)
      exact (add_lt_add_iff_left L).mp (by simpa [←last] using h.trans_le t)
    exact (add_lt_add_iff_left L).mp (by
      simpa [←last] using h.trans_lt (e.shape.left _ _ hj le_rfl))
  have vl := ex.trans_le (s.le _ le_rfl)
  refine unfold_E.mpr ⟨s,fun F lo => ?_⟩
  let G := insert (0 : Point) F
  have G0 : 0 ∈ G := Finset.mem_insert_self _ _
  have inc : F ⊆ G := Finset.subset_insert _ _
  have gl : ∀ t ∈ G, t < v k := by
    intro t ht
    exact (Finset.mem_insert.mp ht).elim (fun a => a.trans_lt vl) (lo _)
  let H := G.image (L + ·)
  have gh : ∀ t ∈ H, t < y n := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    rw [roof]; exact add_lt_add_right (gl p hp) L
  have hl : L ∈ H := by simpa only [add_zero] using Finset.mem_image_of_mem (L + ·) G0
  have witness : ∃ g, Response n x y E E H g ∧ L ≤ g L := by
    rcases anchor with hi|⟨j,jn,hj⟩
    · obtain ⟨g,h⟩ := e.respond H gh
      exact ⟨g,h,(h.fix _ hl hi).ge⟩
    have lt := e.shape.right j n jn le_rfl
    obtain ⟨g,h⟩ := e.respond (insert (y j) H) (by
      intro z hz
      exact (Finset.mem_insert.mp hz).elim (fun a => a.trans_lt lt) (gh _))
    have sub : H ⊆ insert (y j) H := Finset.subset_insert _ _
    have p := posMap_of_response h
    have q := p.sub sub
    exact ⟨g,⟨q.mono,fun t ht => h.fix _ (sub ht),fun i hi t => h.pin _ hi (sub t),
      fun t ht => h.bound _ (sub ht),q.keep⟩, B.up p (sub hl) (Finset.mem_insert_self _ _)
        (hj.trans (e.shape.le _ jn.le)) (lt.le.trans ym)
        (hj.trans_eq (h.pin j jn.le (Finset.mem_insert_self _ _)).symm)⟩
  obtain ⟨g,R,lg⟩ := witness
  have inn {t} (h : t ∈ G) : L+t ∈ H := Finset.mem_image_of_mem _ h
  have bound (t) (h : t ∈ G) : g (L+t) < L+u k := (R.bound _ (inn h)).trans_eq last
  let p := fun t => g (L+t)-L
  have pm : PosMap G p := subtract_map I (posMap_of_response R) lg G0 gl
    fun t h => (bound t h).trans_le (add_le_add_right (s.le _ le_rfl) L)
  have h := (reset_pos pm G0).sub inc
  refine ⟨reset p,h.mono,?_,?_,?_,h.keep⟩
  · intro t ht lt
    by_cases tz : t = 0
    · simp [reset,tz]
    have a := R.fix _ (inn (inc ht)) ((add_lt_add_right lt L).trans_le (start (zero_le.trans_lt lt)))
    simp [reset,tz,p,a]
  · intro i hi hy
    have ik := hi.lt_of_ne fun a => (lo _ hy).ne (congrArg v a)
    rcases (zero_le : 0 ≤ v i).eq_or_lt with h0|hv
    · have ui := le_antisymm ((s.le i hi).trans h0.ge) zero_le
      simp [reset,←h0,ui]
    obtain ⟨j,jn,xx,yy⟩ := pairs i ik hv
    have vmem := inn (inc hy)
    rw [←yy] at vmem
    have a := R.pin _ jn.le vmem
    rw [xx,yy] at a
    simp [reset,hv.ne',p,a]
  · intro t ht
    by_cases tz : t = 0
    · simpa [reset,tz] using ex
    have up : L ≤ g (L+t) := lg.trans (R.mono _ hl _ (inn (inc ht))
      (lt_add_of_pos_right _ (zero_le.lt_of_ne (Ne.symm tz)))).le
    rw [reset,if_neg tz]
    exact sub_lt up (bound _ (inc ht))

theorem read_high (B : Base L M) (I : Local L (v k)) (ym : L+v k ≤ M)
    (e : E k (fun i => L+u i) (fun i => L+v i)) (nz : k = 0 → 0 < u 0) :
    E k u v := by
  have s : Shape k u v := ⟨fun i j h l => (add_lt_add_iff_left L).mp (e.shape.left _ _ h l),
    fun i j h l => (add_lt_add_iff_left L).mp (e.shape.right _ _ h l),
    fun i h => (add_le_add_iff_left L).mp (e.shape.le _ h)⟩
  refine read_row B I e ym s rfl rfl (fun _ => le_rfl) ?_ (fun i h _ => ⟨i,h,rfl,rfl⟩)
  rcases Nat.eq_zero_or_pos k with rfl|h
  · exact .inl (lt_add_of_pos_right _ (nz rfl))
  exact .inr ⟨0,h,le_self_add⟩

end LogicUnity.CrossRepo.CodexEClosure


/-! Restoring the part below L. A mixed row needs just one bottom
marker if it has a proper pair in the upper interval. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsStageOneParamThreshold (E_lower_param)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open DotERelativeGuard (WallCof)
open scoped Ordinal

set_option linter.unusedSectionVars false
variable {L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

noncomputable def part (L : Point) (F : Finset Point) := (F.filter (L ≤ ·)).image (· - L)
noncomputable def glueAt (L : Point) (f : Point → Point) (t : Point) :=
  if t < L then t else L+f (t-L)

theorem mem_part (ht : a ∈ F) (ha : L ≤ a) : a-L ∈ part L F :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht,ha⟩)
theorem glue_hi (ha : L ≤ a) : glueAt L f a = L+f (a-L) := if_neg ha.not_gt
theorem glue_lo (ha : a ≤ L) (h : f 0 = 0) : glueAt L f a = a := by
  rcases ha.eq_or_lt with rfl|l
  · simp [glueAt,h]
  exact if_pos l

theorem glue_mono (P : PosMap (part L F) f) :
    ∀ z ∈ F, ∀ w ∈ F, z < w → glueAt L f z < glueAt L f w := by
  intro z hz w hw zw
  rcases lt_or_ge w L with t|t
  · simpa [glueAt,t,zw.trans t] using zw
  rw [glue_hi t]
  rcases lt_or_ge z L with u|u
  · rw [glueAt,if_pos u]
    exact u.trans_le le_self_add
  rw [glue_hi u,add_lt_add_iff_left]
  apply P.mono _ (mem_part hz u) _ (mem_part hw t)
  rwa [←add_lt_add_iff_left L,add_sub u,add_sub t]

theorem Local.lt (I : Local L r) (h : a ≤ r) : Local L a :=
  fun k u v l => I k u v (l.trans_le h)

theorem glue_pos (B : Base L M) (I : Local L r) (bound : ∀ t ∈ F, t < L+r)
    (top : ∀ t ∈ F, t ≤ M) (mem : L ∈ F)
    (P : PosMap (part L F) f) (zero : f 0 = 0)
    (range : ∀ t ∈ part L F, f t < r)
    (out : ∀ t ∈ part L F, L+f t ≤ M) :
    PosMap F (glueAt L f) := by
  classical
  let g := glueAt L f
  have mono := glue_mono P
  have zmem : (0 : Point) ∈ part L F := by simpa using mem_part mem (le_refl L)
  have same : g L = L := glue_lo le_rfl zero
  have small {t} (h : t ≤ L) : g t = t := glue_lo h zero
  have high {t} (h : t ∈ F) (l : L < t) : L < g t :=
    same.ge.trans_lt (mono _ mem _ h l)
  refine ⟨mono,?_⟩
  intro n x y e t
  have s : Shape n (g ∘ x) (g ∘ y) := shape_map mono e.shape t
  have ym := top _ (t n le_rfl).2
  have yn := bound _ (t n le_rfl).2
  have yb (i) (h : i ≤ n) : y i ≤ y n :=
    h.eq_or_lt.elim (fun a => a ▸ le_rfl) (fun l => (e.shape.right _ _ l le_rfl).le)
  rcases le_or_gt (y n) L with yl|ly
  · exact e.congr (fun i h => (small ((e.shape.le _ h).trans ((yb i h).trans yl))).symm)
      fun i h => (small ((yb i h).trans yl)).symm
  have xl := B.cof.source_roof e ly.le
  have fix (i) (h : i < n) (l : x i ≤ L) : x i = y i := by
    rcases l.eq_or_lt with a|a
    · exact a.trans (B.fixed e ym h a).symm
    exact B.cof.fixed_below e ly.le h.le a
  have gy := high (t n le_rfl).2 ly
  have ry := B.toTop.lower gy.le (by
    rw [show g (y n) = L + f (y n-L) from glue_hi ly.le]
    exact out _ (mem_part (t n le_rfl).2 ly.le))
  have full (a b : ℕ → Point) (k : ℕ) (old : E k a b)
      (hi : ∀ i ≤ k, L ≤ a i ∧ a i ∈ F ∧ b i ∈ F)
      (pos : k = 0 → L < a 0) : E k (g ∘ a) (g ∘ b) := by
    have hb (i) (h : i ≤ k) := (hi i h).1.trans (old.shape.le _ h)
    have low := sub_lt (hb _ le_rfl) (bound _ (hi _ le_rfl).2.2)
    have raw := (I k (fun i => a i-L) (fun i => b i-L) low).2
      (old.congr (fun i h => (add_sub (hi i h).1).symm) (fun i h => (add_sub (hb i h)).symm))
      (fun eq => (add_lt_add_iff_left L).mp (by rw [add_zero,add_sub (hi 0 (Nat.zero_le k)).1]; exact pos eq))
    have image := P.keep k _ _ raw (fun i h => ⟨mem_part (hi i h).2.1 (hi i h).1,
      mem_part (hi i h).2.2 (hb i h)⟩)
    exact ((I k _ _ (range _ (mem_part (hi k le_rfl).2.2 (hb _ le_rfl)))).1 image).congr
      (fun i h => (glue_hi (f:=f) (hi i h).1).symm) (fun i h => (glue_hi (f:=f) (hb i h)).symm)
  rcases lt_or_ge L (x 0) with h0|h0
  · refine full x y n e (fun i h => ⟨?_,t i h⟩) (fun _ => h0)
    rcases Nat.eq_zero_or_pos i with rfl|l
    exacts [h0.le,h0.le.trans (e.shape.left _ _ l h).le]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have eq := le_antisymm h0 xl
    exact E.congr ry (by
      intro i hi; obtain rfl : i = 0 := by omega
      exact eq.symm.trans (small h0).symm) (by
      intro i hi; obtain rfl : i = 0 := by omega
      rfl)
  by_cases anchor : ∃ j < n, L ≤ x j
  · have gt : L < x n := by
      obtain ⟨j,jn,l⟩ := anchor
      exact l.trans_lt (e.shape.left j n jn le_rfl)
    have ex : ∃ j, L < x j := ⟨n,gt⟩
    let j := Nat.find ex
    have jn : j ≤ n := Nat.find_min' ex gt
    have jx : L < x j := Nat.find_spec ex
    have j0 : 0 < j := Nat.pos_of_ne_zero (fun a => h0.not_gt (a ▸ jx))
    have pre (i) (h : i < j) : x i ≤ L := le_of_not_gt (Nat.find_min ex h)
    have post (i) (ji : j ≤ i) (h : i ≤ n) : L < x i :=
      ji.eq_or_lt.elim (fun a => a ▸ jx) (fun a => jx.trans (e.shape.left _ _ a h))
    let X := cons L (fun i => x (j+i))
    let Y := cons L (fun i => y (j+i))
    let k := n-j+1
    have last : j + (n-j) = n := by omega
    have xk : X k = x n := congrArg x last
    have yk : Y k = y n := congrArg y last
    have lx : ∀ i ≤ k, L ≤ X i ∧ X i ∈ F ∧ Y i ∈ F := by
      rintro (_|i) h
      · exact ⟨le_rfl,mem,mem⟩
      exact ⟨(post (j+i) (by omega) (by omega)).le,t (j+i) (by omega)⟩
    have ly' (i) (h : i ≤ k) : L ≤ Y i := by
      cases i with
      | zero => exact le_rfl
      | succ i => exact (post (j+i) (by omega) (by omega)).le.trans (e.shape.le _ (by omega))
    have shape : Shape k X Y := by
      refine ⟨?_,?_,?_⟩
      · rintro (_|i) (_|p) h l
        · omega
        · exact post _ (by omega) (by omega)
        · omega
        exact e.shape.left (j+i) (j+p) (by omega) (by omega)
      · rintro (_|i) (_|p) h l
        · omega
        · exact (post (j+p) (by omega) (by omega)).trans_le (e.shape.le _ (by omega))
        · omega
        exact e.shape.right (j+i) (j+p) (by omega) (by omega)
      · rintro (_|i) h
        · exact le_rfl
        exact e.shape.le (j+i) (by omega)
    have subshape : Shape k (fun i => X i-L) (fun i => Y i-L) := by
      refine ⟨fun i q h b => ?_,fun i q h b => ?_,fun i h => ?_⟩
      · rw [←add_lt_add_iff_left L,add_sub (lx i (h.le.trans b)).1,add_sub (lx q b).1]
        exact shape.left _ _ h b
      · rw [←add_lt_add_iff_left L,add_sub (ly' i (h.le.trans b)),add_sub (ly' q b)]
        exact shape.right _ _ h b
      · rw [←add_le_add_iff_left L,add_sub (lx i h).1,add_sub (ly' i h)]
        exact shape.le i h
    have pr := sub_lt (ly' k le_rfl) (yk.trans_lt yn)
    have raw := read_row B (I.lt pr.le) e ym subshape
      (xk.symm.trans (add_sub (lx _ le_rfl).1).symm) (yk.symm.trans (add_sub (ly' _ le_rfl)).symm)
      (by simp [X,cons]) (.inr anchor) (by
        rintro (_|i) h a
        · simp [Y,cons] at a
        exact ⟨j+i,by omega,(add_sub (lx (i+1) h.le).1).symm,(add_sub (ly' (i+1) h.le)).symm⟩)
    have shifted : E k X Y := ((I k _ _ pr).1 raw).congr
      (fun i h => add_sub (lx i h).1) (fun i h => add_sub (ly' i h))
    have image := full X Y k shifted lx (by omega)

    let D := insert 0 (F.filter (· < L))
    have ne : D.Nonempty := Finset.insert_nonempty _ _
    have dl : D.max' ne < L := by
      rcases Finset.mem_insert.mp (D.max'_mem ne) with a|a
      exacts [a.trans_lt B.pos,(Finset.mem_filter.mp a).2]
    obtain ⟨w,dw,wl,W⟩ := B.cof _ dl
    have low (z) (hz : z ∈ F) (l : z < L) : g z ≤ w := by
      rw [small l.le]
      exact (D.le_max' z (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,l⟩))).trans dw
    refine W.exchange _ rfl image ?_ s ?_ ?_ ?_ ?_
    · exact wl.trans (yk.symm ▸ gy : L < g (Y k))
    · exact congrArg g xk.symm
    · exact congrArg g yk.symm
    · rcases h0.eq_or_lt with e0|l
      · exact .inr (congrArg g e0)
      exact .inl (low _ (t 0 (Nat.zero_le _)).1 l)
    intro i h
    rcases lt_or_ge i j with a|a
    · have l := pre i a
      have eq := fix i (a.trans_le jn) l
      rcases l.eq_or_lt with p|p
      · exact .inr ⟨0,Nat.zero_le _,wl.trans_eq same.symm,congrArg g p,congrArg g (eq.symm.trans p)⟩
      exact .inl ⟨congrArg g eq,low _ (t i h).2 (eq.symm.trans_lt p)⟩
    have a' : j + (i-j) = i := by omega
    refine .inr ⟨i-j+1,by omega,?_,?_,?_⟩
    · change w < g (y (j+(i-j)))
      rw [a']
      exact wl.trans (high (t i h).2 ((post i a h).trans_le (e.shape.le i h)))
    · exact congrArg g (congrArg x a'.symm)
    exact congrArg g (congrArg y a'.symm)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have pre (i) (h : i ≤ j) : x i < L := lt_of_not_ge fun a => anchor ⟨i,by omega,a⟩
  have eq (i) (h : i ≤ j) := fix i (by omega) (pre i h).le
  refine E_of_reach_between s (fun i h => congrArg g (eq i h)) ?_ ?_ ry
  · change g (y j) < L
    rw [←eq j le_rfl,small (pre _ le_rfl).le]
    exact pre _ le_rfl
  rcases xl.eq_or_lt with hh|hh
  · exact hh.trans_le (small hh.ge).ge
  exact (high (t _ le_rfl).1 hh).le

theorem lift_high (B : Base L M) (I : Local L (v k)) (ym : L+v k ≤ M)
    (e : E k u v) : E k (fun i => L+u i) (fun i => L+v i) := by
  classical
  have s : Shape k (fun i => L+u i) (fun i => L+v i) :=
    ⟨fun i j h l => add_lt_add_right (e.shape.left _ _ h l) L,
     fun i j h l => add_lt_add_right (e.shape.right _ _ h l) L,
     fun i h => add_le_add_right (e.shape.le _ h) L⟩
  rcases (zero_le : 0 ≤ v k).eq_or_lt with z|z
  · have k0 : k = 0 := by
      by_contra no
      exact (e.shape.right 0 k (Nat.pos_of_ne_zero no) le_rfl).not_ge (z.ge.trans zero_le)
    subst k
    have eq := le_antisymm (e.shape.le 0 le_rfl) (z.ge.trans zero_le)
    exact (E.refl s.left).congr (fun _ _ => rfl) (by
      intro i hi; obtain rfl : i = 0 := by omega
      exact congrArg (L+·) eq)
  refine unfold_E.mpr ⟨s,fun F lo => ?_⟩
  let D := insert L F
  have inc : F ⊆ D := Finset.subset_insert _ _
  have hL : L ∈ D := Finset.mem_insert_self _ _
  have h0 : 0 ∈ part L D := by simpa using mem_part hL (le_refl L)
  have low : ∀ t ∈ D, t < L+v k := by
    intro t ht
    exact (Finset.mem_insert.mp ht).elim (fun a => a.trans_lt (lt_add_of_pos_right L z)) (lo _)
  have lim : ∀ t ∈ part L D, t < v k := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,al⟩ := Finset.mem_filter.mp ha
    exact sub_lt al (low _ ha)
  obtain ⟨f,R⟩ := e.respond (part L D) lim
  have f0 : f 0 = 0 := by
    rcases (zero_le : 0 ≤ u 0).eq_or_lt with p|p
    · have v0 : v 0 = 0 := by
        by_contra h
        have h' : 0 < v k := z
        exact h (((strongWall_zero.wall.split e h').2 0 (Nat.zero_le _) p.ge).symm.trans p.symm)
      have a := R.pin 0 (Nat.zero_le _) (by rwa [v0])
      rwa [v0,←p] at a
    exact R.fix 0 h0 p
  have bd (t) (ht : t ∈ part L D) := (R.bound _ ht).trans_le (e.shape.le _ le_rfl)
  have pos := (glue_pos B I low (fun a ha => (low _ ha).le.trans ym) hL
    (posMap_of_response R) f0 bd (fun t ht => (add_lt_add_right (bd t ht) L).le.trans ym)).sub inc
  refine ⟨glueAt L f,pos.mono,?_,?_,?_,pos.keep⟩
  · intro t ht lt
    rcases lt_or_ge t L with a|a
    · exact glue_lo a.le f0
    rw [glue_hi a,R.fix _ (mem_part (inc ht) a) (sub_lt a lt),add_sub a]
  · intro i hi hy
    have h := mem_part (inc hy) (show L ≤ L+v i from le_self_add)
    rw [offset_cancel] at h
    change glueAt L f (L+v i) = L+u i
    rw [glue_hi le_self_add,offset_cancel,R.pin _ hi h]
  intro t ht
  change glueAt L f t < L+u k
  rcases lt_or_ge t L with a|a
  · rw [glue_lo a.le f0]
    exact a.trans_le le_self_add
  rw [glue_hi a]
  exact add_lt_add_right (R.bound _ (mem_part (inc ht) a)) L

theorem Base.local_rows (B : Base L M) (rm : ∀ a < r, L+a ≤ M) : Local L r := by
  suffices T : ∀ b : Point, L+b ≤ M → Local L b ∧
      ∀ k (u v : ℕ → Point), v k = b →
      (E k u v → E k (fun i => L + u i) (fun i => L + v i)) ∧
      (E k (fun i => L + u i) (fun i => L + v i) → (k = 0 → 0 < u 0) → E k u v) from
    fun k u v h => (T _ (rm _ h)).2 k u v rfl
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro h
    have i : Local L b := fun k u v a => (ih _ a ((add_lt_add_right a L).le.trans h)).2 k u v rfl
    refine ⟨i,?_⟩
    rintro k u v rfl
    exact ⟨lift_high B i h,read_high B i h⟩

theorem Base.offset (B : Base L M) (vm : L+v k ≤ M) (h : k = 0 → 0 < u 0) :
    E k (fun i => L + u i) (fun i => L + v i) ↔ E k u v := by
  have I : Local L (v k) := B.local_rows (fun a ha => (add_lt_add_right ha L).le.trans vm)
  exact ⟨fun e => read_high B I vm e h, lift_high B I vm⟩

#print axioms Base.offset
end LogicUnity.CrossRepo.CodexEClosure


/-! Relating guards through an arbitrary reachable roof to those on the offsets. -/
namespace LogicUnity.CrossRepo.CodexEClosure

open Ordinal Order JointPins RoadELeast RoadClosureETwoPins RoadClosureEWalls
open JointPinsClosureSelfGuardedWalls (StrongWall strongWall_zero guard_mono_top)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsStageOneParamThreshold (E_lower_param)
open JointPinsEps0StageOneClosure (E_of_reach_between)
open DotERelativeGuard (WallCof)
open scoped Ordinal

set_option linter.unusedSectionVars false
variable {L M r a b : Point} {n k : ℕ} {x y u v : ℕ → Point}
variable {F : Finset Point} {f : Point → Point}

open JointPinsClosureSelfGuardedWalls (first_self_guarded_non_strongWall_desert)
open JointPinsClosureWallLimit (guard_of_first_unreached)
open DotEClosurePrincipalDesert (S C)

theorem Base.through (B : Base L (L+r)) : Local L (r+1) :=
  B.local_rows (fun _ h => add_le_add_right (Order.le_of_lt_add_one h) L)

theorem Base.down_guard (B : Base L (L+r)) (G : Guard (L+r) (L+r)) :
    Guard r r := by
  classical
  obtain ⟨V,hv,lo,gd⟩ := G
  let D := insert L V
  have incl : V ⊆ D := Finset.subset_insert _ _
  have ld : L ∈ D := Finset.mem_insert_self _ _
  have top : ∀ t ∈ D, t ≤ L+r := by
    intro t ht
    exact (Finset.mem_insert.mp ht).elim (fun e => e.le.trans le_self_add) (lo _)
  have hl : ∀ t ∈ part L D, t ≤ r := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact Ordinal.sub_le.mpr (top _ (Finset.mem_filter.mp hp).1)
  have m0 : 0 ∈ part L D := by simpa using mem_part ld (le_refl L)
  have ha : r ∈ part L D := by
    simpa using mem_part (incl hv) (show L ≤ L+r from le_self_add)
  refine ⟨_,ha,hl,fun f p => ?_⟩
  by_contra! lt
  have q := reset_pos p m0
  have bd : ∀ t ∈ part L D, reset f t ≤ r := by
    intro t ht
    have u : reset f r ≤ r := by unfold reset; split; exact zero_le; exact lt.le
    rcases (hl t ht).eq_or_lt with rfl|h
    exacts [u,(q.mono _ ht _ ha h).le.trans u]
  have pos := glue_pos B B.through
    (fun t ht => (top _ ht).trans_lt (add_lt_add_right (lt_add_one _) L)) top ld q
    (by simp [reset]) (fun t ht => (bd _ ht).trans_lt (lt_add_one _))
    (fun t ht => add_le_add_right (bd _ ht) L)
  have ng := gd _ (pos.sub incl)
  rw [glue_hi le_self_add,offset_cancel,add_le_add_iff_left] at ng
  rw [reset,if_neg (zero_le.trans_lt lt).ne'] at ng
  exact lt.not_ge ng

theorem Base.up_guard (B : Base L (L+r)) (stop : ¬Reach L (L+r+1))
    (G : Guard (L+r) L) (g : Guard r a) : Guard (L+r) (L+a) := by
  classical
  obtain ⟨V,hv,lo,gd⟩ := g
  obtain ⟨H,hl,lw,fix⟩ := G
  let D := insert (0 : Point) (insert r V)
  have inc : V ⊆ D := by intro t ht; simp [D,ht]
  have dr : r ∈ D := by simp [D]
  have dz : 0 ∈ D := by simp [D]
  have low : ∀ t ∈ D, t ≤ r := by
    intro t ht
    simp only [D,Finset.mem_insert] at ht
    rcases ht with rfl|rfl|ht
    exacts [zero_le,le_rfl,lo _ ht]
  let F := D.image (L+·) ∪ H
  have mem {t} (h : t ∈ D) : L+t ∈ F := Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have h0 : L ∈ F := Finset.mem_union_right _ hl
  have ha := mem (inc hv)
  refine ⟨F,ha,?_,fun f p => ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
      exact add_le_add_right (low _ ht) L
    exact lw _ h
  by_contra! down
  have lf := fix _ (p.sub Finset.subset_union_right)
  have up (t) (ht : t ∈ D) : L ≤ f (L+t) := by
    rcases (zero_le : 0 ≤ t).eq_or_lt with e|e
    · simpa [←e] using lf
    exact lf.trans (p.mono _ h0 _ (mem ht) (lt_add_of_pos_right L e)).le
  have fm : f L ≤ L+r := by
    have lu : f L ≤ f (L+a) := by
      rcases (le_self_add : L ≤ L+a).eq_or_lt with h|h
      exacts [(congrArg f h).le,(p.mono _ h0 _ ha h).le]
    exact lu.trans (down.le.trans (add_le_add_right (lo _ hv) L))
  have im : Reach (f L) (f (L+r)) :=
    p.keep 0 _ _ B.toTop (fun _ _ => ⟨h0,mem dr⟩)
  have htop : f (L+r) ≤ L+r := by
    by_contra! lt
    exact stop ((reach_trans (B.toTop.lower lf fm) im).lower
      (le_self_add.trans (lt_add_one _).le) (Order.add_one_le_of_lt lt))
  have bd (t) (ht : t ∈ D) : f (L+t) < L+(r+1) := by
    apply lt_of_le_of_lt _ (add_lt_add_right (lt_add_one r) L)
    rcases (low t ht).eq_or_lt with e|e
    · simpa [e] using htop
    exact (p.mono _ (mem ht) _ (mem dr) (add_lt_add_right e L)).le.trans htop
  have q := subtract_map B.through (p.sub Finset.subset_union_left) lf dz
    (fun _ h => (low _ h).trans_lt (lt_add_one _)) bd
  have ng : a ≤ f (L+a)-L := gd _ (q.sub inc)
  exact down.not_ge ((add_le_add_right ng L).trans_eq (add_sub (up _ (inc hv))))

/-- Once the terminal roof absorbs L, translation by L preserves and
reflects guarding at every point of the entire closed interval. -/
theorem Base.guard_period (B : Base L M) (stop : ¬Reach L (M+1))
    (absorb : L + M = M) (gm : Guard M M) (low : ∀ t ≤ L, Guard M t)
    {t : Point} (tm : t ≤ M) : Guard M (L+t) ↔ Guard M t := by
  classical
  have gl := low L le_rfl
  have B' : Base L (L+M) := by rwa [absorb]
  constructor
  · intro G
    rcases le_or_gt t L with h|lt
    · exact low _ h
    rcases tm.eq_or_lt with h|sm
    · rwa [h]
    by_contra bad
    obtain ⟨V,hv,lo,gd⟩ := G
    let D := insert L V
    have incl : V ⊆ D := Finset.subset_insert _ _
    have ld : L ∈ D := Finset.mem_insert_self _ _
    have top : ∀ z ∈ D, z ≤ L+M := by
      intro z hz
      rw [absorb]
      exact (Finset.mem_insert.mp hz).elim (fun e => e.le.trans (reach_le B.toTop)) (lo _)
    have hl : ∀ z ∈ part L D, z ≤ M := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact Ordinal.sub_le.mpr (top _ (Finset.mem_filter.mp hp).1)
    have m0 : 0 ∈ part L D := by simpa using mem_part ld (le_refl L)
    obtain ⟨f,P,down⟩ := JointPinsClosureSelfGuardedWalls.unguarded_bounded
      B.toTop stop gl gm lt sm bad hl
    have bd : ∀ z ∈ part L D, reset f z ≤ M := by
      intro z hz
      unfold reset
      split
      · exact zero_le
      exact P.bound z hz
    have pos := glue_pos B' B'.through
      (fun z hz => (top _ hz).trans_lt (add_lt_add_right (lt_add_one _) L)) top ld
      (reset_pos P.pos m0) (by simp [reset]) (fun z hz => (bd _ hz).trans_lt (lt_add_one _))
      (fun z hz => add_le_add_right (bd _ hz) L)
    have ng := gd _ (pos.sub incl)
    rw [glue_hi le_self_add,offset_cancel,add_le_add_iff_left,reset,if_neg
      (zero_le.trans_lt lt).ne'] at ng
    exact down.not_ge ng
  intro g
  have h := B'.up_guard (by rwa [absorb]) (by rwa [absorb]) g
  rwa [absorb] at h

#print axioms Base.guard_period

/-- A least failure of strong guarding absorbs the entire initial block.
Its first unguarded point absorbs the same block. -/
theorem gap_absorbs (gap : S < C) :
    ∃ L m y : Point, 0 < L ∧ L < y ∧ y < m ∧ m < S ∧ Base L m ∧ Guard m m ∧
      ¬Guard m y ∧ (∀ t < y, Guard m t) ∧ L+y = y ∧ L+m = m ∧
      ¬ Reach L (m+1) ∧ (∀ t < m, Guard t t → StrongWall t) ∧
      (∀ e < L, ∃ w, e ≤ w ∧ w < L ∧ StrongWall w) ∧
      (∀ t ≤ m, Guard m (L+t) ↔ Guard m t) := by
  obtain ⟨L,γ,y,m,pos,_,ly,ym,ms,gm,ns,early,cof,_,rm,stop,_,ny,g⟩ :=
    first_self_guarded_non_strongWall_desert gap
  have lm := (ly.trans ym).le
  have wc : WallCof L := by
    intro t ht
    obtain ⟨w,h,k,W⟩ := cof t ht
    exact ⟨w,h,k,W.wall⟩
  have no : ¬Wall L := fun w => JointPinsClosureWallLimit.not_guard_of_reach_lt rm le_rfl
    (ly.trans ym) w.top
  have gl := (guard_of_first_unreached wc no lm (Order.covBy_add_one m) rm stop).2.1
  have B : Base L m := ⟨pos,wc,rm⟩
  have eq := add_sub lm
  have B' : Base L (L+(m-L)) := by rw [eq]; exact B
  have gm' : Guard (L+(m-L)) (L+(m-L)) := by rw [eq]; exact gm
  have raw := B'.down_guard gm'
  have sm : m-L = m := by
    have le : m-L ≤ m := Ordinal.sub_le.mpr le_add_self
    refine le.eq_or_lt.resolve_right (fun lt => ?_)
    have sw := (early _ lt).2.mp ((early _ lt).1.mp raw)
    apply ny
    have yr : y-L ≤ m-L := Ordinal.sub_le.mpr (ym.le.trans_eq eq.symm)
    have image := B'.up_guard (by rwa [eq]) (by rwa [eq]) (sw _ yr)
    rwa [eq,add_sub ly.le] at image
  have idm : L+m=m := by simpa only [sm] using eq
  have sy : y-L = y := by
    have le : y-L ≤ y := Ordinal.sub_le.mpr le_add_self
    refine le.eq_or_lt.resolve_right (fun lt => ?_)
    apply ny
    have image := B'.up_guard (by rwa [eq]) (by rwa [eq]) (show Guard (m-L) (y-L) from
      by rw [sm]; exact g _ lt)
    rwa [eq,add_sub ly.le] at image
  exact ⟨L,m,y,pos,ly,ym,ms,B,gm,ny,g,by simpa only [sy] using add_sub ly.le,idm,stop,
    fun t ht gt => (early t ht).2.mp ((early t ht).1.mp gt),cof,
    fun t ht => B.guard_period stop idm gm (fun z hz => g z (hz.trans_lt ly)) ht⟩

#print axioms Base.down_guard
#print axioms Base.up_guard
#print axioms gap_absorbs

/-- Every finite multiple of a nonzero left summand absorbed by y is at most y. -/
theorem omega_mul_bound {y : Point} (pos : 0 < L) (add : L+y = y) : L * ω ≤ y := by
  have all (n : ℕ) : L * (n : Point) + y = y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_assoc, add, ih]
  by_contra! h
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt pos.ne').mp h)
  have hy : y < L * ((n+1 : ℕ) : Point) := by
    rw [← Ordinal.div_add_mod y L, hn, Nat.cast_succ, mul_add, mul_one]
    exact add_lt_add_right (Ordinal.mod_lt y pos.ne') _
  exact hy.not_ge (le_self_add.trans_eq (all (n+1)))

/-- In the least self-guarded failure, the initial limit of strong walls fits
arbitrarily many finite times below the first point missing a guard. -/
theorem gap_lower_bound (gap : S < C) :
    ∃ L m y : Point, 0 < L ∧ L * ω ≤ y ∧ y < m ∧ m < S ∧ Base L m ∧
      Guard m m ∧ ¬Guard m y ∧ (∀ t < y, Guard m t) ∧ L+y = y ∧ L+m = m ∧
      ¬ Reach L (m+1) ∧ (∀ t < m, Guard t t → StrongWall t) ∧
      (∀ e < L, ∃ w, e ≤ w ∧ w < L ∧ StrongWall w) ∧
      (∀ t ≤ m, Guard m (L+t) ↔ Guard m t) := by
  obtain ⟨L,m,y,pos,_,ym,ms,B,gm,ny,lo,ay,am,rest⟩ := gap_absorbs gap
  exact ⟨L,m,y,pos,omega_mul_bound pos ay,ym,ms,B,gm,ny,lo,ay,am,rest⟩

#print axioms gap_lower_bound

end LogicUnity.CrossRepo.CodexEClosure

