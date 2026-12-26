import LogicUnity.CrossRepo.CodexFirstRoofSamples

/-!
# Arbitrarily long diagrams via a terminal projection

For a finite diagram with last two entries v < w, first shorten w to
the successor of v. A reflection through this last slot reduces the
number of new points to at most two. Even a first mark at v works
when all sources entering v are old and the target cut is clear.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof

open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω]
variable {a b k n u v w z : Ω} {F : Finset Ω}

structure Ends (F : Finset Ω) (v w : Ω) : Prop where
  lt : v < w
  last : ∀ x ∈ F, x ≤ v ∨ x = w

def AboveOld (b : Ω) (F : Finset Ω) (q : Ω) : Prop :=
  ∀ x ∈ F, x < b → x < q

omit [NoMaxOrder Ω] [SuccOrder Ω] in
theorem via {g : Ω → Ω} (fix : ∀ x ∈ F, x < b → g x = x)
    (inc : ∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y)
    (keep : ∀ x ∈ F, ∀ y ∈ F, ∀ t ∈ F, T x y t → T (g x) (g y) (g t))
    (c : Copies b (F.image g)) : Copies b F := by
  obtain ⟨f,lo,fixed,ord,pr⟩ := c
  have gm (x) (hx : x ∈ F) : g x ∈ F.image g := Finset.mem_image_of_mem _ hx
  exact ⟨f ∘ g,fun x hx => lo _ (gm _ hx),
    fun x hx xb => (fixed _ (gm _ hx) ((fix _ hx xb).trans_lt xb)).trans (fix _ hx xb),
    fun x hx y hy e => ord _ (gm _ hx) _ (gm _ hy) (inc _ hx _ hy e),
    fun x hx y hy t ht p => pr _ (gm _ hx) _ (gm _ hy) _ (gm _ ht) (keep _ hx _ hy _ ht p)⟩

theorem Ends.shorten (E : Ends F v w) (bv : b ≤ v)
    (cp : Copies b (F.image (fun x => min x (succ v)))) : Copies b F := by
  have lo (x) (hx : x ∈ F) (y) (hy : y ∈ F) (xy : x < y) : x ≤ v := by
    rcases E.last _ hx with h|rfl
    · exact h
    rcases E.last _ hy with h|h
    · exact (E.lt.asymm (xy.trans_le h)).elim
    · exact (xy.ne h.symm).elim
  have ord (x) (hx : x ∈ F) (y) (hy : y ∈ F) (xy : x < y) :
      min x (succ v) < min y (succ v) := by
    have s := (lo _ hx _ hy xy).trans_lt (lt_succ _)
    rw [min_eq_left s.le]
    exact lt_min xy s
  refine via (fun x _ xb => min_eq_left ((xb.trans_le bv).le.trans (le_succ _))) ord ?_ cp
  intro x hx y hy t ht p
  obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp p
  have yl := (lo _ hy _ ht yt).trans (le_succ _)
  rw [min_eq_left (xy.le.trans yl),min_eq_left yl]
  rcases lt_or_ge (succ v) t with d|d
  · rw [min_eq_right d.le]
    exact top_down p ((lo _ hy _ ht yt).trans_lt (lt_succ _)) d
  · rwa [min_eq_left d]

/-- No condition on any of the positive atoms in F. A row reaching
strictly beyond the first roof at v is sufficient if its start is
old or at b, and is above the protected part. -/
theorem copy_wide_terminal (o : Often b) (l : Lasts b z)
    (E : Ends F v w) (bv : b ≤ v) (vz : v < z)
    (kb : k ≤ b) (room : AboveOld b F k) (e : T k v (succ (succ v))) :
    Copies b F := by
  classical
  apply E.shorten bv
  let g := fun x => min x (succ v)
  let G := insert v (F.image g)
  have bounded (x) (hx : x ∈ F.image g) : x ≤ succ v := by
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact min_le_right _ _
  have cut (x) (hx : x ∈ G) : x < succ (succ v) := by
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact (lt_succ _).trans (lt_succ _)
    · exact lt_succ_iff.mpr (bounded _ h)
  obtain ⟨f,inc,fix,pin,bd,keep⟩ := ((unfold_T ..).mp e).2.2 G cut
  have mem : F.image g ⊆ G := Finset.subset_insert _ _
  have vG : v ∈ G := Finset.mem_insert_self _ _
  have small (x) (hx : x ∈ F.image g) (xb : x < b) : x < k := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rcases le_or_gt y (succ v) with h|h
    · have eq : g y = y := min_eq_left h
      exact eq.trans_lt (room _ hy (eq.symm.trans_lt xb))
    · have eq : g y = succ v := min_eq_right h.le
      exact ((bv.trans (le_succ _)).not_gt (eq.symm.trans_lt xb)).elim
  refine via (g:=f) (F:=F.image g) (fun x hx xb => fix _ (mem hx) (small _ hx xb))
    (fun x hx y hy => inc _ (mem hx) _ (mem hy))
    (fun x hx y hy t ht p => (keep _ (mem hx) _ (mem hy) _ (mem ht)
      ⟨cut _ (mem ht),p⟩).2) ?_
  have ends (x) (hx : x ∈ (F.image g).image f) (bx : b ≤ x) :
      x = f v ∨ x = f (succ v) := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    rcases (bounded t ht).lt_or_eq with h|h
    · rcases (le_of_lt_succ h).lt_or_eq with l|l
      · exact (bx.not_gt (((inc _ (mem ht) _ vG l).trans_eq (pin vG)).trans_le kb)).elim
      · exact .inl (congrArg f l)
    · exact .inr (congrArg f h)
  apply copy_two o l
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact (bd _ (mem ht)).trans vz
  · refine (Finset.card_le_card ?_).trans
      (Finset.card_le_two (a := f v) (b := f (succ v)))
    intro x hx
    exact Finset.mem_insert.mpr ((ends x (Finset.mem_filter.mp hx).1
      (Finset.mem_filter.mp hx).2).imp_right Finset.mem_singleton.mpr)

/-- For terminal middle v with only old incoming sources, a first
mark suffices. The positions strictly below v may be arbitrary. -/
theorem copy_clear_terminal (o : Often b) (l : Lasts b z)
    (E : Ends F v w) (bv : b ≤ v) (vz : v < z)
    (nb : n ≤ b) (room : AboveOld b F n) (cl : Clear n b) (e : Mark n v)
    (old : ∀ x ∈ F, T x v w → x < b) : Copies b F := by
  classical
  let G := F.filter (· < v)
  have mem (x) (hx : x ∈ F) (xv : x < v) : x ∈ G := Finset.mem_filter.mpr ⟨hx,xv⟩
  obtain ⟨g,bd,fix,inc,keep,pair⟩ := toCut e G (fun _ hy => (Finset.mem_filter.mp hy).2)
  obtain ⟨r,rb,hi,cle⟩ := o (G.image g) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (bd _ hx).trans_le nb)
  have lt (x) (hx : x ∈ G) := hi (g x) (Finset.mem_image_of_mem g hx)
  let h := fun x => if x < v then g x else if x = v then r else succ r
  have hf (x) (xv : x < v) : h x = g x := if_pos xv
  have hv : h v = r := by simp [h]
  have hw : h w = succ r := by simp [h,E.lt.asymm,E.lt.ne']
  have left (x) (hx : x ∈ F) (xb : x < b) : h x = x :=
    (hf _ (xb.trans_le bv)).trans (fix _ (mem _ hx (xb.trans_le bv)) (room _ hx xb))
  have split (x) (hx : x ∈ F) : x < v ∨ x = v ∨ x = w := by
    rcases E.last x hx with h|h
    · exact h.lt_or_eq.imp_right Or.inl
    · exact .inr (.inr h)
  have pre (x) (hx : x ∈ F) (xw : x < w) : x ≤ v := (E.last x hx).resolve_right xw.ne
  have lower (x) (hx : x ∈ F) (xv : x < v) : h x < r :=
    (hf _ xv).trans_lt (lt x (mem _ hx xv))
  have mon (x) (hx : x ∈ F) (y) (hy : y ∈ F) (xy : x < y) : h x < h y := by
    rcases split _ hy with yv|rfl|rfl
    · have xv := xy.trans yv
      rw [hf _ xv,hf _ yv]
      exact inc _ (mem _ hx xv) _ (mem _ hy yv) xy
    · exact (lower _ hx xy).trans_eq hv.symm
    · rw [hw]
      rcases (pre _ hx xy).lt_or_eq with xv|rfl
      · exact (lower _ hx xv).trans (lt_succ _)
      · exact hv.trans_lt (lt_succ _)
  refine ⟨h,?_,left,mon,?_⟩
  · intro x hx
    rcases split _ hx with xv|rfl|rfl
    · exact (lower _ hx xv).trans rb
    · exact hv.trans_lt rb
    · exact hw.trans_lt (o.succ_lt rb)
  · intro x hx y hy t ht p
    obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp p
    rcases split _ ht with tv|rfl|rfl
    · have yv := yt.trans tv
      have xv := xy.trans yv
      rw [hf _ xv,hf _ yv,hf _ tv]
      exact keep _ (mem _ hx xv) _ (mem _ hy yv) _ (mem _ ht tv) p
    · have xv := xy.trans yt
      rw [hf _ xv,hf _ yt,hv]
      exact top_down (cl (bd _ (mem _ hy yt)) (pair _ (mem _ hx xv) _ (mem _ hy yt) p))
        (lt _ (mem _ hy yt)) rb
    · rw [hw]
      rcases (pre _ hy yt).lt_or_eq with yv|rfl
      · have xv := xy.trans yv
        rw [hf _ xv,hf _ yv]
        exact top_down (cl (bd _ (mem _ hy yv))
          (pair _ (mem _ hx xv) _ (mem _ hy yv) (top_down p yv E.lt)))
          ((lt _ (mem _ hy yv)).trans (lt_succ _)) (o.succ_lt rb)
      · have xb := old x hx p
        have xr := (left x hx xb).symm.trans_lt (lower _ hx xy)
        rw [left _ hx xb,hv]
        exact mark_of_clear xr rb.le cle (l.mark xb bv vz p)

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
