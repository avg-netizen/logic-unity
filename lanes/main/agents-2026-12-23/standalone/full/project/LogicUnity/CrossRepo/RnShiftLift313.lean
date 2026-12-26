-- Origin: logic-unity, module LogicUnity.CrossRepo.RnShiftLift313; 286 of 303 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Alexander313.Carlson.PatternLifting
import LogicUnity.CrossRepo.RnShift313

/-! # RnShiftLift313

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnShift313:
`Shift.lift`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnShift313

open Alexander313.Carlson Alexander313.Carlson.Str

variable {P Q T V : Str O} {a b : O} {d : O → ℕ} {h cut : O → O} {i j : O → O}

theorem Frame.pull (f : Frame a b T d h) (L : PatternLifting P Q T V i j) :
    Frame a b P (d ∘ i) (h ∘ i) := by
  have mem := L.arithmetic.base_mem
  refine ⟨f.pos,f.ab,f.two,?_,fun x hx => f.lo _ (mem x hx),fun x hx => f.mid _ (mem x hx),
    fun x hx => f.high _ (mem x hx),?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy le
    rcases le.lt_or_eq with e|rfl
    · exact f.mono _ (mem x hx) _ (mem y hy) (L.arithmetic.base_mono _ hx _ hy e).le
    · exact le_rfl
  · exact fun x hx y hy z xy => f.ord _ (mem x hx) _ (mem y hy) z (L.arithmetic.base_mono _ hx _ hy xy)
  · exact fun x hx y hy r => f.one _ (mem x hx) _ (mem y hy) ((L.base_relations hx hy).1.mp r)
  · exact fun x hx y hy z r => f.rel _ (mem x hx) _ (mem y hy) z ((L.base_relations hx hy).2.mp r)
  · exact fun x hx y hy z w r => f.stop _ (mem x hx) _ (mem y hy) z w ((L.base_relations hx hy).2.mp r)
  · exact fun x hx y hy z r => f.reach _ (mem x hx) _ (mem y hy) z ((L.base_relations hx hy).1.mp r)
  · intro ξ l
    obtain ⟨g,cg,fg,lg,hg,ag⟩ := f.family ξ l
    exact ⟨g ∘ i,⟨fun x hx y hy t => cg.1 _ (mem x hx) _ (mem y hy) (L.arithmetic.base_mono _ hx _ hy t),
      fun x hx y hy r => cg.2.1 _ (mem x hx) _ (mem y hy) ((L.base_relations hx hy).1.mp r),
      fun x hx y hy r => cg.2.2 _ (mem x hx) _ (mem y hy) ((L.base_relations hx hy).2.mp r)⟩,
      fun x hx => fg _ (mem x hx),fun x hx => lg _ (mem x hx),
      fun x hx => hg _ (mem x hx),fun x hx => ag _ (mem x hx)⟩

/-- Intersect with the positive constraints on the bounded part. The
unrestricted high tail is invisible to the second comparison. -/
def trim (V : Str O) (D : O → ℕ) (t : O → O) : Str O :=
  ⟨V.U,fun x y => V.r₁ x y ∧ R1 (t x) (t y),
    fun x y => V.r₂ x y ∧ R1 (t x) (t y) ∧ (D y ≤ 2 → R2 (t x) (t y))⟩

theorem trim_pattern {D : O → ℕ} {t : O → O}
    (q : V.IsPattern) (mono : ∀ x ∈ V.U, ∀ y ∈ V.U, x ≤ y → D x ≤ D y)
    (ord : ∀ x ∈ V.U, ∀ y ∈ V.U, x ≤ y → t x ≤ t y)
    (low : ∀ x ∈ V.U, ∀ y ∈ V.U, D y = 0 → V.r₂ x y → R2 (t x) (t y))
    (reach : ∀ x ∈ V.U, ∀ y ∈ V.U, D x = 1 → V.r₁ x y → D y ≤ 2)
    (link : ∀ x ∈ V.U, ∀ y ∈ V.U, D y = 2 → V.r₂ x y → R2 (t x) (t y)) :
    (trim V D t).IsPattern := by
  refine ⟨fun x hx y hy r => q.le₁ x hx y hy r.1,
    fun x hx y hy r => ⟨q.sub₂ x hx y hy r.1,r.2.1⟩,
    fun x hx => ⟨q.refl₁ x hx,R1_refl _⟩,
    fun x hx => ⟨q.refl₂ x hx,R1_refl _,fun _ => R2_refl _⟩,
    fun x hx y hy z hz r s => ⟨q.trans₁ x hx y hy z hz r.1 s.1,R1_trans r.2 s.2⟩,
    ?_,?_,?_⟩
  · intro x hx y hy z hz r s
    exact ⟨q.trans₂ x hx y hy z hz r.1 s.1,R1_trans r.2.1 s.2.1,
      fun l => R2_trans (r.2.2 ((mono _ hy _ hz (q.le₁ _ hy _ hz (q.sub₂ _ hy _ hz s.1))).trans l))
        (s.2.2 l)⟩
  · intro x hx y hy z hz l n r
    exact ⟨q.convex₁ x hx y hy z hz l n r.1,R1_between r.2 (ord _ hx _ hy l) (ord _ hy _ hz n)⟩
  · intro x hx y hy z hz l n r s
    have w := q.respect₂ x hx y hy z hz l n r.1 s.1
    refine ⟨w,R1_between r.2.1 (ord _ hx _ hy l) (ord _ hy _ hz n),fun e => ?_⟩
    rcases (show D y = 0 ∨ D y = 1 ∨ D y = 2 by omega) with u|u|u
    · exact low x hx y hy u w
    · exact R2_respects_R1 (r.2.2 (reach y hy z hz u s.1)) (ord _ hx _ hy l) s.2
    · exact link x hx y hy u w

set_option maxHeartbeats 900000 in
theorem Shift.lift (sh : Shift a b P Q) (cp : P.Continuous Q) (cv : P.CofinallyValid Q)
    (L : PatternLifting P Q T V i j) (min : PatternLifting.IsMinimal P Q T V i)
    (c : T.Continuous V) : Shift a b T V := by
  classical
  intro d h f cut limit
  let A := L.arithmetic
  let F := fun x => insert (cut x) ((T.U.filter (· < x)).image h)
  have ne (x) : (F x).Nonempty := ⟨cut x,Finset.mem_insert_self _ _⟩
  let boost := fun x => (F x).max' (ne x)
  have cb (x) : cut x ≤ boost x := (F x).le_max' _ (Finset.mem_insert_self _ _)
  have ob {x y} (hx : x ∈ T.U) (l : x < y) : h x ≤ boost y :=
    (F y).le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,l⟩)))
  have lim (x) (hx : x ∈ P.U) (z : d (i x) = 1) (l : 0 < h (i x)) : boost (i x) < h (i x) := by
    have u := A.base_mem _ hx
    have good : ∀ y ∈ F (i x), y < h (i x) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact limit _ u z l
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v,n⟩ := Finset.mem_filter.mp hw
      exact f.ord _ v _ u z.le n
    exact good _ ((F _).max'_mem (ne _))
  obtain ⟨m,K⟩ := sh _ _ (f.pull L) (boost ∘ i) lim
  let D := placed T d
  let E := placed P (d ∘ i)
  have anc (x) (hx : x ∈ Q.U) : up T.U (j x) = i (up P.U x) := by
    by_cases n : x ∈ P.U
    · rw [A.agrees _ n,oldUp (A.base_mem x n),oldUp n]
    have u := A.mapped_justBelow hx n
    exact (up_spec (c.2.1 _ (A.mem x hx))).unique
      ⟨u.1,u.2.1.le,fun y hy t => le_of_not_gt fun n => t.not_gt (u.2.2 _ hy n)⟩
  have tag (x) (hx : x ∈ Q.U) : D (j x) = E x := congrArg d (anc x hx)
  have pre (y) (hy : y ∈ V.U \ T.U) : ∃ x ∈ Q.U, x ∉ P.U ∧ j x = y :=
    A.exists_new_preimage (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
  let t (y) := if hy : y ∈ V.U \ T.U then
    if D y = 1 then m (pre y hy).choose else h (up T.U y)
    else h y
  have old (y) (hy : y ∈ T.U) : t y = h y :=
    dif_neg fun n => (Finset.mem_sdiff.mp n).2 hy
  have other (y) (hy : y ∈ V.U) (z : D y ≠ 1) : t y = h (up T.U y) := by
    by_cases n : y ∈ T.U
    · rw [old _ n,oldUp n]
    simp only [t,dif_pos (Finset.mem_sdiff.mpr ⟨hy,n⟩),if_neg z]
  have img (x) (hx : x ∈ Q.U) (z : E x = 1) : t (j x) = m x := by
    by_cases n : x ∈ P.U
    · rw [A.agrees _ n,old _ (A.base_mem _ n),K.old _ n]; rfl
    have l := (tag x hx).trans z
    have h0 : j x ∈ V.U \ T.U := Finset.mem_sdiff.mpr ⟨A.mem x hx,A.new_not_mem hx n⟩
    have u := (pre _ h0).choose_spec
    simp only [t,dif_pos h0,if_pos l,A.injective u.1 hx u.2.2]
  have bound (x) (hx : x ∈ Q.U) (n : x ∉ P.U) (z : E x = 1) :
      boost (i (up P.U x)) < m x ∧ m x < h (i (up P.U x)) := by
    have u := A.source_justBelow hx n
    refine ⟨K.above _ _ hx u z,?_⟩
    have l := K.ord _ hx _ (A.source_sub u.1) z ((atOld u.1).trans z) u.2.1
    rwa [K.old _ u.1] at l
  have before (x) (hx : x ∈ T.U) (y) (hy : y ∈ V.U) (z : D y = 1) (l : x < y) :
      h x < t y := by
    by_cases n : y ∈ T.U
    · rw [old _ n]
      exact f.ord _ hx _ n ((atOld n).symm.trans z).le l
    obtain ⟨w,hw,hp,rfl⟩ := A.exists_new_preimage hy n
    have u := (tag w hw).symm.trans z
    rw [img w hw u]
    exact (ob hx ((A.old_lt_image_iff hw hp hx).mp l)).trans_lt (bound w hw hp u).1
  have dm : ∀ x ∈ V.U, ∀ y ∈ V.U, x ≤ y → D x ≤ D y :=
    fun _ hx _ hy => placemono f c hx hy
  have mo (x) (hx : x ∈ V.U) (y) (hy : y ∈ V.U) (u : D x = 1) (v : D y = 1) (l : x < y) :
      t x < t y := by
    by_cases nx : x ∈ T.U
    · rw [old _ nx]; exact before _ nx _ hy v l
    obtain ⟨w,hw,np,rfl⟩ := A.exists_new_preimage hx nx
    have ew := (tag w hw).symm.trans u
    rw [img w hw ew]
    by_cases ny : y ∈ T.U
    · rw [old _ ny]
      apply (bound w hw np ew).2.trans_le
      have c1 := (A.image_lt_old_iff hw np ny).mp l
      rcases c1.lt_or_eq with l'|eq
      · exact (f.ord _ (A.base_mem _ (A.source_justBelow hw np).1) _ ny
          ((atOld ny).symm.trans v).le l').le
      · exact (congrArg h eq).le
    obtain ⟨z,hz,nz,rfl⟩ := A.exists_new_preimage hy ny
    have ez := (tag z hz).symm.trans v
    rw [img z hz ez]
    exact K.ord _ hw _ hz ew ez (lt_of_not_ge fun n => l.not_ge (A.le_of_le hz hw n))
  have fh (x) (hx : x ∈ T.U) : h x ≤ b := by
    rcases (show d x = 0 ∨ d x = 1 ∨ 2 ≤ d x by omega) with l|l|l
    · exact ((f.lo _ hx l).trans f.ab).le
    · exact (f.mid _ hx l).le
    · exact (f.high _ hx l).le
  have hm (x) (hx : x ∈ T.U) (y) (hy : y ∈ T.U) (l : x ≤ y) : h x ≤ h y := by
    by_cases z : 2 ≤ d y
    · rw [f.high _ hy z]; exact fh _ hx
    rcases l.lt_or_eq with l|rfl
    · exact (f.ord _ hx _ hy (by omega) l).le
    · exact le_rfl
  have top (x) (hx : x ∈ V.U) : t x ≤ h (up T.U x) := by
    by_cases z : D x = 1
    · have p := up_spec (c.2.1 x hx)
      rw [← old _ p.1]
      rcases p.2.1.lt_or_eq with l|l
      · exact (mo _ hx _ (c.1.1 p.1) z ((atOld p.1).trans z) l).le
      · exact (congrArg t l).le
    · exact (other _ hx z).le
  have ord (x) (hx : x ∈ V.U) (y) (hy : y ∈ V.U) (l : x ≤ y) : t x ≤ t y := by
    have p := up_spec (c.2.1 x hx)
    have w := up_spec (c.2.1 y hy)
    by_cases vy : D y = 1
    · by_cases ux : D x = 1
      · rcases l.lt_or_eq with l|rfl
        · exact (mo x hx y hy ux vy l).le
        · exact le_rfl
      have l' : up T.U x < y := lt_of_not_ge fun n =>
        ux (congrArg d (p.unique ⟨w.1,l.trans w.2.1,fun z hz lz =>
          w.2.2 _ hz (n.trans (p.2.2 _ hz lz))⟩) |>.trans vy)
      exact (top _ hx).trans (before _ p.1 _ hy vy l').le
    rw [other _ hy vy]
    exact (top _ hx).trans (hm _ p.1 _ w.1 (p.2.2 _ w.1 (l.trans w.2.1)))
  have proj (k) (x) (hx : x ∈ V.U) (y) (hy : y ∈ V.U) (r : V.rel k x y) :=
    c.rel_up_of_rel L.target_pattern k hx hy (up_spec (c.2.1 _ hx)) (up_spec (c.2.1 _ hy)) r
  have outside (x) (hx : x ∈ V.U) (y) (hy : y ∈ V.U) (z : D y ≠ 1) (lim : D y ≤ 2)
      (r : V.r₂ x y) : R2 (t x) (t y) := by
    have p := up_spec (c.2.1 _ hx)
    have w := up_spec (c.2.1 _ hy)
    have r' := proj .two x hx y hy r
    have n : D x ≠ 1 := by
      intro e
      have l := dm x hx y hy (L.target_pattern.le₁ _ hx _ hy (L.target_pattern.sub₂ _ hx _ hy r))
      exact f.stop _ p.1 _ w.1 e (show 2 ≤ D y by omega) r'
    rw [other _ hx n,other _ hy z]
    exact f.rel _ p.1 _ w.1 lim r'
  have reach (x) (hx : x ∈ V.U) (y) (hy : y ∈ V.U) (l : D x = 1) (r : V.r₁ x y) : D y ≤ 2 :=
    f.reach _ (up_spec (c.2.1 x hx)).1 _ (up_spec (c.2.1 y hy)).1 l (proj .one x hx y hy r)
  have tr := trim_pattern (D := D) (t := t) L.target_pattern dm ord
    (fun x hx y hy l => outside x hx y hy (by omega) (by omega)) reach
    (fun x hx y hy l => outside x hx y hy (by omega) (by omega))
  have pull (k) (x) (hx : x ∈ Q.U) (y) (hy : y ∈ Q.U) (r : Q.rel k x y)
      (lim : k = .two → D (j y) ≤ 2) : edge k (t (j x)) (t (j y)) := by
    have px := A.mem x hx
    have py := A.mem y hy
    have v : V.rel k (j x) (j y) := by
      cases k
      · exact (L.relations x hx y hy).1.mp r
      · exact (L.relations x hx y hy).2.mp r
    have l := L.target_pattern.rel_le k px py v
    have l' := dm _ px _ py l
    have w := up_spec (c.2.1 _ py)
    have u := up_spec (c.2.1 _ px)
    by_cases z : E y = 1
    · have y1 := (tag y hy).trans z
      rw [img y hy z]
      by_cases n : E x = 1
      · rw [img x hx n]; exact K.out k x hx y hy n z r
      have x0 : D (j x) = 0 := by rw [tag x hx,tag y hy] at l'; rw [tag x hx]; omega
      rw [other _ px (by omega),anc x hx]
      cases k
      · have r' := f.one _ u.1 _ w.1 (proj .one _ px _ py v)
        rw [anc x hx] at r'
        apply R1_between r'
        · have t0 := ord _ px _ py l
          rwa [other _ px (by omega),anc x hx,img _ hy z] at t0
        · rw [← img _ hy z]; exact top _ py
      · have n' : x ∈ P.U := by
          by_contra notin
          have below : up P.U x < y := by
            by_contra! bad
            have e := (up_spec (A.source_bounded _ hx)).unique
              (show LeastGE P.U x (up P.U y) from
              ⟨(up_spec (A.source_bounded _ hy)).1,(L.source_pattern.rel_le .two hx hy r).trans
                (up_spec (A.source_bounded _ hy)).2.1,fun t ht xt =>
                (up_spec (A.source_bounded _ hy)).2.2 _ ht (bad.trans
                  ((up_spec (A.source_bounded _ hx)).2.2 t ht xt))⟩)
            exact n ((congrArg (d ∘ i) e).trans z)
          exact notin (oldSource cp L.source_pattern cv.valid hx hy below r)
        have xz := (tag x hx).symm.trans x0
        rw [oldUp n']
        exact K.into .two _ n' _ hy ((atOld n').symm.trans xz) z r
    have zy : D (j y) ≠ 1 := fun e => z ((tag y hy).symm.trans e)
    cases k
    · have r' := f.one _ u.1 _ w.1 (proj .one _ px _ py v)
      by_cases nx : E x = 1
      · have ax := up_spec (A.source_bounded x hx)
        have rx := (cp.factor_rel_cross L.source_pattern (k := .one) hx hy ax
          (up_spec (A.source_bounded _ hy)) (by
            by_contra! bad
            have v1 := placemono (f.pull L) cp hy (cp.1.1 ax.1) bad
            have v2 := placemono (f.pull L) cp hx hy (L.source_pattern.rel_le .one hx hy r)
            exact z (le_antisymm (v1.trans_eq ((atOld ax.1).trans nx)) (nx.ge.trans v2)) ) r).1
        have rm := K.out .one _ hx _ (cp.1.1 ax.1) nx ((atOld ax.1).trans nx) rx
        rw [K.old _ ax.1] at rm
        rw [img _ hx nx,other _ py zy]
        rw [anc x hx] at r'
        exact R1_trans rm r'
      · rw [other _ px (fun e => nx ((tag x hx).symm.trans e)),other _ py zy]; exact r'
    · exact outside _ px _ py zy (lim rfl) v
  have lifted : PatternLifting P Q T (trim V D t) i j := by
    refine ⟨L.source_pattern,tr,L.source_sub,⟨A.target_sub,?_⟩,A,?_⟩
    · intro x hx y hy
      have w := L.target_sub.2 x hx y hy
      refine ⟨⟨fun e => ⟨w.1.mp e,?_⟩,fun e => w.1.mpr e.1⟩,
        ⟨fun e => ⟨w.2.mp e,?_,?_⟩,fun e => w.2.mpr e.1⟩⟩
      · rw [old _ hx,old _ hy]; exact f.one x hx y hy e
      · rw [old _ hx,old _ hy]
        exact f.one x hx y hy (L.base_target_pattern.sub₂ x hx y hy e)
      · intro l
        rw [old _ hx,old _ hy]; exact f.rel x hx y hy ((atOld hy).symm.le.trans l) e
    · intro x hx y hy
      have w := L.relations x hx y hy
      exact ⟨⟨fun e => ⟨w.1.mp e,pull .one x hx y hy e (by simp)⟩,fun e => w.1.mpr e.1⟩,
        ⟨fun e => ⟨w.2.mp e,pull .one x hx y hy (L.source_pattern.sub₂ x hx y hy e) (by simp),
          fun l => pull .two x hx y hy e (fun _ => l)⟩,fun e => w.2.mpr e.1⟩⟩
  have r := min (trim V D t) j rfl lifted
  have get (k) (x) (hx : x ∈ V.U) (y) (hy : y ∈ V.U) (z : D y = 1)
      (e : V.rel k x y) : edge k (t x) (t y) := by
    cases k
    · exact (r.2.2.1 _ hx _ hy e).2
    · exact (r.2.2.2 _ hx _ hy e).2.2 (z.le.trans (by decide : 1 ≤ 2))
  refine ⟨t,old,?_,mo,fun k x hx y hy _ z => get k x hx y hy z,?_,?_⟩
  · intro p y hy w z
    obtain ⟨x,hx,n,rfl⟩ := A.exists_new_preimage hy w.not_mem
    have u := w.unique (A.mapped_justBelow hx n)
    subst p
    rw [img x hx z]
    exact (cb _).trans_lt (bound _ hx n z).1
  · intro x hx y hy z w
    apply before x hx y hy w
    exact lt_of_not_ge fun n => by
      have l := (dm _ hy _ (A.target_sub hx) n).trans_eq (atOld hx)
      change D y = 1 at w
      omega
  · intro k x hx y hy _ z r'
    rw [← old _ hx]
    exact get k x (A.target_sub hx) y hy z r'

end LogicUnity.CrossRepo.RnShift313

end
