import LogicUnity.CrossRepo.CodexFirstRoofInterval
import LogicUnity.CrossRepo.CodexFirstRoofObstruction

/-! # Which earlier roofs suffice to move longer intervals? -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω]
variable {a b c k n p r u v w z : Ω} {F : Finset Ω}

theorem good_of_mark (e : Mark n b) : Good n b := by
  obtain ⟨nb,_,_⟩ := (unfold_T ..).mp e
  exact ⟨nb,fun _ _ yn t => top_down (clear_of_triple e yn t) (yn.trans nb) (lt_succ _),e⟩

/-- Fixed distance from the middle is needed only at the two tail
entries. At the second entry, the output can always be lowered. -/
theorem compose_two (xn : a < n) (e : T n b (succ (succ b)))
    (t : T a n (succ (succ n))) : T a b (succ (succ b)) := by
  classical
  obtain ⟨nb,bc,R⟩ := (unfold_T ..).mp e
  refine (unfold_T ..).mpr ⟨xn.trans nb,bc,?_⟩
  intro F low
  let G := insert b F
  have bm : b ∈ G := Finset.mem_insert_self _ _
  have mem (x) (hx : x ∈ F) : x ∈ G := Finset.mem_insert_of_mem hx
  obtain ⟨f,inc,fix,pin,_,keep⟩ := R G (fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h.trans_lt bc) (low _))
  have hit := pin bm
  let h (x : Ω) := min (f x) (succ n)
  have bh (x) : h x < succ (succ n) := (min_le_right _ _).trans_lt (lt_succ _)
  have fl (x) (hx : x ∈ F) (xb : x ≤ b) : f x ≤ n := by
    rcases xb.lt_or_eq with l|rfl
    · exact ((inc _ (mem _ hx) _ bm l).trans_eq hit).le
    · exact hit.le
  have eq (x) (hx : x ∈ F) (xb : x ≤ b) : h x = f x :=
    min_eq_left ((fl _ hx xb).trans (le_succ _))
  have mon (x) (hx : x ∈ F) (y) (hy : y ∈ F) (xy : x < y) : h x < h y := by
    have xb := le_of_lt_succ (xy.trans_le (le_of_lt_succ (low _ hy)))
    rw [eq _ hx xb]
    exact lt_min (inc _ (mem _ hx) _ (mem _ hy) xy) ((fl _ hx xb).trans_lt (lt_succ _))
  have m (x) (hx : x ∈ F) : h x ∈ F.image h := Finset.mem_image_of_mem _ hx
  obtain ⟨g,gi,gf,gp,gd,gk⟩ := ((unfold_T ..).mp t).2.2 (F.image h) (by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact bh _)
  refine ⟨g ∘ h,fun _ hx _ hy l => gi _ (m _ hx) _ (m _ hy) (mon _ hx _ hy l),
    ?_,?_,fun _ hx => (gd _ (m _ hx)).trans nb,?_⟩
  · intro x hx xa
    have l := xa.trans xn
    have id := (eq _ hx (l.trans nb).le).trans (fix _ (mem _ hx) l)
    exact (gf _ (m _ hx) (id.trans_lt xa)).trans id
  · intro ib
    have id := (eq _ ib le_rfl).trans hit
    exact (congrArg g id).trans (gp (id ▸ m _ ib))
  · intro x hx y hy z hz r'
    obtain ⟨xy,yz,_⟩ := (unfold_T ..).mp r'.2
    have yb := le_of_lt_succ (yz.trans_le (le_of_lt_succ (low _ hz)))
    have atom := (keep _ (mem _ hx) _ (mem _ hy) _ (mem _ hz) r').2
    have edge : T (h x) (h y) (h z) := by
      have lt := mon _ hy _ hz yz
      rw [eq _ hy yb] at lt
      rw [eq _ hx (xy.le.trans yb),eq _ hy yb]
      rcases (show h z ≤ f z from min_le_left _ _).lt_or_eq with l|q
      · exact top_down atom lt l
      · rwa [q]
    exact ⟨(gd _ (m _ hz)).trans (nb.trans bc),
      (gk _ (m _ hx) _ (m _ hy) _ (m _ hz) ⟨bh _,edge⟩).2⟩

/-- Reflect the entire old part while keeping all upper slots present
in the test. The first two upper colours have an automatic transfer. -/
theorem colors_of_short (e : T n b r) (br : b < r) (rs : r ≤ succ (succ (succ b)))
    (early : ∀ x < b, T x (succ b) (succ (succ b)) → x < n) : Colors n b r := by
  classical
  intro F low
  let G := insert b (insert (succ b) (insert (succ (succ b)) F) |>.filter (· < r))
  have ib : b ∈ G := Finset.mem_insert_self _ _
  have mem (x) (hx : x ∈ F) : x ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),(low _ hx).trans br⟩)
  have m1 (h : succ b < r) : succ b ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,h⟩)
  have m2 (h : succ (succ b) < r) : succ (succ b) ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),h⟩)
  obtain ⟨nb,_,R⟩ := (unfold_T ..).mp e
  obtain ⟨g,inc,fix,pin,_,keep⟩ := R G (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|m
    · exact br
    · exact (Finset.mem_filter.mp m).2)
  have eq := pin ib
  have bd (x) (hx : x ∈ F) := (inc _ (mem _ hx) _ ib (low _ hx)).trans_eq eq
  have gg := good_of_mark (asMark e)
  refine ⟨g,bd,fun _ hx => fix _ (mem _ hx),fun _ hx _ hy => inc _ (mem _ hx) _ (mem _ hy),
    fun _ hx _ hy _ ht p => (keep _ (mem _ hx) _ (mem _ hy) _ (mem _ ht)
      ⟨(low _ ht).trans br,p⟩).2,?_,?_⟩
  · intro x hx y hy t
    have k := (keep _ (mem _ hx) _ (mem _ hy) _ ib ⟨br,t⟩).2
    rw [eq] at k
    exact gg.clear (bd _ hy) k
  · intro x hx y t by' yt tr h
    have le := le_of_lt_succ (tr.trans_le rs)
    have yl := le_of_lt_succ (yt.trans_le le)
    rcases yl.lt_or_eq with ly|rfl
    · have yb := le_antisymm (le_of_lt_succ ly) by'
      subst y
      rcases le.lt_or_eq with l|rfl
      · have q := le_antisymm (le_of_lt_succ l) (succ_le_iff.mpr yt)
        subst t
        have k := (keep _ (mem _ hx) _ ib _ (m1 tr) ⟨tr,h⟩).2
        rw [eq] at k
        exact (gg.same (bd _ hx)).mp (asMark k)
      have k := (keep _ (mem _ hx) _ ib _ (m2 tr) ⟨tr,h⟩).2
      have lo := (inc _ ib _ (m1 ((lt_succ _).trans tr)) (lt_succ _))
      rw [eq] at k lo
      have up := inc _ (m1 ((lt_succ _).trans tr)) _ (m2 tr) (lt_succ _)
      have big := succ_le_iff.mpr ((succ_le_iff.mpr lo).trans_lt up)
      apply compose_two (bd _ hx) (top_down e ((lt_succ _).trans (lt_succ _)) tr)
      rcases big.lt_or_eq with l|q
      · exact top_down k ((lt_succ _).trans (lt_succ _)) l
      · rwa [q]
    · have q := le_antisymm le (succ_le_iff.mpr yt)
      subst t
      rwa [fix _ (mem _ hx) (early _ (low _ hx) h)]

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
