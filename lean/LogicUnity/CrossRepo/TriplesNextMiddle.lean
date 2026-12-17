import LogicUnity.CrossRepo.TriplesLimitRoof

/-! A wide roof blocks the next middle.

If `T a b d` holds with a point `c` next after `b` and `c < d`, then `a` starts no triple with
middle `c`.  So two triples `T a b d`, `T a c e` with `b < c < d` need a gap between `b` and `c`:
the laws on finite tables cannot see this, but every realization must respect it. -/
namespace LogicUnity.CrossRepo.TriplesNextMiddle
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.TriplesLimitRoof

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] {x a a' b c d e : Ω}

/-- Triples whose roof is the next point after the middle compose. -/
theorem next_trans (aa : a ⋖ a') (bc : b ⋖ c) (h : T x a a') (k : T a b c) : T x b c := by
  classical
  obtain ⟨xa, -, r⟩ := (unfold_T ..).mp h
  obtain ⟨ab, -, s⟩ := (unfold_T ..).mp k
  refine (unfold_T ..).mpr ⟨xa.trans ab, bc.lt, fun F low => ?_⟩
  have le (z) (hz : z ∈ insert b F) : z ≤ b := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    exacts [le_rfl, bc.le_of_lt (low z hz)]
  obtain ⟨f, fm, ff, fp, -, fk⟩ := s (insert b F) fun z hz => (le z hz).trans_lt bc.lt
  have fb : f b = a := fp (by simp)
  have im (z) (hz : z ∈ F) : z ∈ insert b F := Finset.mem_insert_of_mem hz
  have top (z) (hz : z ∈ F) : f z ≤ a := by
    rcases (le z (im z hz)).eq_or_lt with rfl | l
    · exact fb.le
    · exact ((fm z (im z hz) b (by simp) l).trans_eq fb).le
  have img (z) (hz : z ∈ F) := Finset.mem_image_of_mem f hz
  obtain ⟨g, gm, gf, gp, gb, gk⟩ := r (F.image f) (by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact (top w hw).trans_lt aa.lt)
  refine ⟨g ∘ f, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi j hj ij => gm _ (img i hi) _ (img j hj) (fm i (im i hi) j (im j hj) ij)
  · intro z hz zx
    have eq := ff z (im z hz) (zx.trans xa)
    have l : f z < x := by rwa [eq]
    simpa only [Function.comp_apply, eq] using gf _ (img z hz) l
  · intro hb
    have m := img b hb
    rw [fb] at m
    simpa only [Function.comp_apply, fb] using gp m
  · exact fun z hz => (gb _ (img z hz)).trans ab
  · intro i hi j hj l hl old
    have one := (fk i (im i hi) j (im j hj) l (im l hl) old).2
    have two := gk _ (img i hi) _ (img j hj) _ (img l hl) ⟨(top l hl).trans_lt aa.lt, one⟩
    exact ⟨((gb _ (img l hl)).trans ab).trans bc.lt, two.2⟩

/-- A roof beyond the next point puts an earlier start below `a`, still with middle `b`. -/
theorem earlier_start (bc : b ⋖ c) (h : T a b d) (cd : c < d) : ∃ y < a, T y b c := by
  classical
  have k : T a b c := top_down h bc.lt cd
  obtain ⟨ab, bd, r⟩ := (unfold_T ..).mp h
  obtain ⟨f, fm, -, fp, -, fk⟩ := r {a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [ab.trans bd, bd, cd])
  have fb : f b = a := fp (by simp)
  have t := (fk a (by simp) b (by simp) c (by simp) ⟨cd, k⟩).2
  rw [fb] at t
  obtain ⟨ya, ac, -⟩ := (unfold_T ..).mp t
  obtain ⟨a', la, m⟩ := wellFounded_lt.has_min {z | a < z} ⟨f c, ac⟩
  have aa : a ⋖ a' := ⟨la, fun z l u => m z l u⟩
  refine ⟨f a, ya, next_trans aa bc ?_ k⟩
  rcases (aa.ge_of_gt ac).eq_or_lt with eq | l
  · rwa [eq]
  · exact top_down t la l

/-- **A wide roof blocks the next middle.** -/
theorem wide_blocks_next (bc : b ⋖ c) (h : T a b d) (cd : c < d) : ¬ T a c e := by
  classical
  intro k
  obtain ⟨y, ya, hy⟩ := earlier_start bc h cd
  obtain ⟨x, hx, least⟩ := wellFounded_lt.has_min {z | T z b c} ⟨y, hy⟩
  have xa : x < a := (not_lt.mp (least y hy)).trans_lt ya
  obtain ⟨ac, ce, r⟩ := (unfold_T ..).mp k
  have ab := ((unfold_T ..).mp h).1
  obtain ⟨f, fm, ff, fp, -, fk⟩ := r {x, a, b, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [(xa.trans ac).trans ce, ac.trans ce, bc.lt.trans ce, ce])
  have t := (fk x (by simp) b (by simp) c (by simp) ⟨ce, hx⟩).2
  rw [ff x (by simp) xa, fp (by simp)] at t
  obtain ⟨-, sa, -⟩ := (unfold_T ..).mp t
  -- a point strictly between `f b` and `a`
  obtain ⟨g, gm, gf, gp, -, -⟩ := r {f b, a, c} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [sa.trans (ac.trans ce), ac.trans ce, ce])
  have l1 := gm (f b) (by simp) a (by simp) sa
  rw [gf (f b) (by simp) sa] at l1
  have l2 := (gm a (by simp) c (by simp) ac).trans_eq (gp (by simp))
  obtain ⟨q, lq, mq⟩ := wellFounded_lt.has_min {z | f b < z} ⟨g a, l1⟩
  have qa : q < a := (not_lt.mp (mq (g a) l1)).trans_lt l2
  -- reflecting at the middle `f b` gives a start below `x` with middle `x`
  obtain ⟨xs, -, r'⟩ := (unfold_T ..).mp t
  have inner : ∃ w < x, ∃ u, T w x u := by
    obtain ⟨p, pm, -, pp, -, pk⟩ := r' {x, f b, q} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [xs.trans sa, sa, qa])
    have v := (pk x (by simp) (f b) (by simp) q (by simp) ⟨qa, top_down t lq qa⟩).2
    rw [pp (by simp)] at v
    exact ⟨p x, ((unfold_T ..).mp v).1, _, v⟩
  obtain ⟨w, wx, u, hw⟩ := inner
  have xu := ((unfold_T ..).mp hw).2.1
  obtain ⟨x', lx, mx⟩ := wellFounded_lt.has_min {z | x < z} ⟨u, xu⟩
  have xx : x ⋖ x' := ⟨lx, fun z l u => mx z l u⟩
  refine least w (next_trans xx bc ?_ hx) wx
  rcases (xx.ge_of_gt xu).eq_or_lt with eq | l
  · rwa [eq]
  · exact top_down hw lx l

end LogicUnity.CrossRepo.TriplesNextMiddle

#print axioms LogicUnity.CrossRepo.TriplesNextMiddle.next_trans
#print axioms LogicUnity.CrossRepo.TriplesNextMiddle.wide_blocks_next
