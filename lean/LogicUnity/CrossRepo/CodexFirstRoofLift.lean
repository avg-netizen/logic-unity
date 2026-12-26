import LogicUnity.CrossRepo.CodexFirstRoofCopy
import LogicUnity.CrossRepo.ReflectionTernaryBoundaryMarks

/-!
# Lifting the tests for a protected three-point copy

For n below the cut, send n and its successor to u and v.
A positive lift on this two-point extension is enough, even though the
triple being copied has three new points. The map of the tests is only
used in the reverse direction. No negative data are part of the input.
-/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω]
variable {a b c d k n u v w z : Ω} {F : Finset Ω}

/-- The three kinds of atom involving n, n+1 in a test being lifted.
One only needs the last comparison for answering the troublesome
old-to-new marks. -/
structure Lift (n u v : Ω) : Prop where
  first : n ≤ u
  sep : u < v
  low : Clear n u
  high : Clear n v
  marks : ∀ ⦃x⦄, x < n → Mark x n → T x u v

def up (n u v x : Ω) : Ω := if x < n then x else if x = n then u else v

omit [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω] in
theorem up_old {x : Ω} (xn : x < n) : up n u v x = x := if_pos xn
omit [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω] in
theorem up_first (n u v : Ω) : up n u v n = u := by simp [up]
omit [WellFoundedLT Ω] in
theorem up_next (n u v : Ω) : up n u v (succ n) = v := by
  simp [up,(lt_succ n).ne',(lt_succ n).asymm]

omit [WellFoundedLT Ω] [NoMaxOrder Ω] in
private theorem split_next {x : Ω} (xle : x ≤ succ n) :
    x < n ∨ x = n ∨ x = succ n := by
  rcases xle.lt_or_eq with l | e
  · rcases (le_of_lt_succ l).lt_or_eq with g|g
    · exact .inl g
    · exact .inr (.inl g)
  · exact .inr (.inr e)

theorem Lift.ordered (L : Lift n u v) {x y : Ω} (xy : x < y) (yn : y ≤ succ n) :
    up n u v x < up n u v y := by
  rcases split_next yn with h|rfl|rfl
  · rwa [up_old (xy.trans h),up_old h]
  · rw [up_first,up_old xy]
    exact xy.trans_le L.first
  · rw [up_next]
    rcases (le_of_lt_succ xy).lt_or_eq with h|rfl
    · rw [up_old h]
      exact (h.trans_le L.first).trans L.sep
    · rw [up_first]
      exact L.sep

theorem Lift.triple (L : Lift n u v) {x y t : Ω} (h : T x y t) (tn : t ≤ succ n) :
    T (up n u v x) (up n u v y) (up n u v t) := by
  obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp h
  rcases split_next tn with p|rfl|rfl
  · rwa [up_old p,up_old (yt.trans p),up_old (xy.trans (yt.trans p))]
  · rw [up_first,up_old yt,up_old (xy.trans yt)]
    exact L.low yt h
  · rw [up_next]
    rcases (le_of_lt_succ yt).lt_or_eq with yn|rfl
    · rw [up_old yn,up_old (xy.trans yn)]
      exact L.high yn (top_down h yn (lt_succ n))
    · rw [up_first,up_old xy]
      exact L.marks xy h

/-- Moving only the middle of the second mark. The equality case k=n
allows for a triple all three of whose points are new. -/
theorem Lift.second (L : Lift n u v) (kn : k ≤ n) (e : T k v w) : Mark k (succ n) := by
  classical
  apply (mark_iff (kn.trans_lt (lt_succ _))).mpr
  intro F lo
  let g := up n u v
  have mem (x) (hx : x ∈ F) : g x ∈ F.image g := Finset.mem_image_of_mem _ hx
  obtain ⟨h,bd,fix,inc,keep,pair⟩ := toCut e (F.image g) (by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    exact (L.ordered (lo _ ht) le_rfl).trans_eq (up_next ..))
  refine ⟨h ∘ g,fun x hx => bd _ (mem _ hx),?_,
    fun x hx y hy xy => inc _ (mem _ hx) _ (mem _ hy) (L.ordered xy (lo _ hy).le),
    fun x hx y hy t ht p => keep _ (mem _ hx) _ (mem _ hy) _ (mem _ ht)
      (L.triple p (lo _ ht).le),?_⟩
  · intro x hx xk
    have gx : g x = x := up_old (xk.trans_le kn)
    exact (fix _ (mem _ hx) (gx.trans_lt xk)).trans gx
  · intro x hx y hy p
    have t := L.triple p le_rfl
    rw [up_next] at t
    exact pair _ (mem _ hx) _ (mem _ hy) t

/-- When the pin is the first new position, the image of the last
test position may fall above n. Move just that roof down to k+1. -/
theorem Lift.first_wide (L : Lift n u v) (kn : succ k < n) (e : T k u w) (vw : v < w) :
    T k n (succ (succ n)) := by
  classical
  have kl := (lt_succ _).trans kn
  refine (unfold_T ..).mpr ⟨kl,(lt_succ _).trans (lt_succ _),?_⟩
  intro F lo
  let g := up n u v
  let G := insert u (F.image g)
  have mem (x) (hx : x ∈ F) : g x ∈ G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  have um : u ∈ G := Finset.mem_insert_self _ _
  have below (x) (hx : x ∈ G) : x < w := by
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact L.sep.trans vw
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    rcases (le_of_lt_succ (lo _ ht)).lt_or_eq with tt|rfl
    · exact ((L.ordered tt le_rfl).trans_eq (up_next ..)).trans vw
    · exact (up_next ..).trans_lt vw
  obtain ⟨f,inc,fix,pin,_,keep⟩ := ((unfold_T ..).mp e).2.2 G below
  have fp := pin um
  let h := fun x => min (f (g x)) (succ k)
  have fg (x) (hx : x ∈ F) (xn : x ≤ n) : f (g x) ≤ k := by
    rcases xn.lt_or_eq with lt|rfl
    · exact ((inc _ (mem _ hx) _ um ((L.ordered lt (le_succ n)).trans_eq
        (up_first ..))).trans_eq fp).le
    · exact ((congrArg f (up_first ..)).trans fp).le
  have same (x) (hx : x ∈ F) (xn : x ≤ n) : h x = f (g x) :=
    min_eq_left ((fg _ hx xn).trans (le_succ _))
  have bd (x) : h x < n := (min_le_right _ _).trans_lt kn
  have mon (x) (hx : x ∈ F) (y) (hy : y ∈ F) (xy : x < y) : h x < h y := by
    have yt := le_of_lt_succ (lo _ hy)
    have xn := le_of_lt_succ (xy.trans_le yt)
    rw [same _ hx xn]
    exact lt_min (inc _ (mem _ hx) _ (mem _ hy) (L.ordered xy yt))
      ((fg _ hx xn).trans_lt (lt_succ _))
  refine ⟨h,mon,?_,?_,fun x _ => bd x,?_⟩
  · intro x hx xk
    have gx : g x = x := up_old (xk.trans kl)
    rw [same _ hx (xk.trans kl).le]
    exact (fix _ (mem _ hx) (gx.trans_lt xk)).trans gx
  · intro hn
    exact (same _ hn le_rfl).trans ((congrArg f (up_first ..)).trans fp)
  · intro x hx y hy t ht p
    obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp p.2
    have tn := le_of_lt_succ (lo _ ht)
    have yn := le_of_lt_succ (yt.trans_le tn)
    have t' := (keep _ (mem _ hx) _ (mem _ hy) _ (mem _ ht)
      ⟨below _ (mem _ ht),L.triple p.2 tn⟩).2
    refine ⟨(bd _).trans ((lt_succ _).trans (lt_succ _)),?_⟩
    have yy := mon _ hy _ ht yt
    rw [same _ hy yn] at yy
    rw [same _ hx (xy.le.trans yn),same _ hy yn]
    rcases (show h t ≤ f (g t) from min_le_left _ _).lt_or_eq with lt|eq
    · exact top_down t' yy lt
    · rwa [eq]

omit [NoMaxOrder Ω] in
/-- The old pair data transfer automatically before the first failure. -/
theorem lift_of_marks (l : Lasts b z) (nb : n < b) (cl : Clear n b)
    (bu : b ≤ u) (uv : u < v) (vz : v < z)
    (hm : ∀ x < n, Mark x n → T x u v) : Lift n u v :=
  ⟨nb.le.trans bu,uv,
   fun _ _ yn t => l (yn.trans nb) (cl yn t) (yn.trans (nb.trans_le bu)) (uv.trans vz),
   fun _ _ yn t => l (yn.trans nb) (cl yn t) ((yn.trans (nb.trans_le bu)).trans uv) vz,hm⟩

/-- n has the same marks as b below n. One may obtain these cuts by
sampling the old diagram with its pairs reaching the boundary. -/
structure Good (n b : Ω) : Prop where
  below : n < b
  clear : Clear n b
  marked : Mark n b

def Frequent (b : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < b) → ∃ n, Good n b ∧ ∀ x ∈ F, x < n

omit [NoMaxOrder Ω] in
theorem Frequent.often (s : Frequent b) : Often b := by
  intro F low
  obtain ⟨n,g,p⟩ := s F low
  exact ⟨n,g.below,p,g.clear⟩

theorem Good.same (g : Good n b) (xn : a < n) : Mark a n ↔ Mark a b :=
  ⟨fun e => mark_comp e g.marked,mark_of_clear xn g.below.le g.clear⟩

omit [SuccOrder Ω] [NoMaxOrder Ω] in
/-- Exactly four kinds of positive atom need independent treatment.
All the other atoms are automatically preserved by lowering the roof. -/
theorem copy_slots {i j r : Ω}
    (uv : u < v) (vw : v < w)
    (slots : ∀ x ∈ F, b ≤ x → x = u ∨ x = v ∨ x = w)
    (ij : i < j) (jr : j < r) (rb : r < b)
    (xn : ∀ x ∈ F, x < b → x < i)
    (first : ∀ x ∈ F, x < b → T x u v → T x i j)
    (wide : ∀ x ∈ F, x < b → T x u w → T x i r)
    (second : ∀ x ∈ F, x < b → T x v w → T x j r)
    (last : T u v w → T i j r) : Copies b F := by
  classical
  let f := fun x => if x = u then i else if x = v then j else r
  have fu : f u = i := if_pos rfl
  have fv : f v = j := by simp [f,uv.ne']
  have fw : f w = r := by simp [f,(uv.trans vw).ne',vw.ne']
  have shape (x) (hx : x ∈ F) (bx : b ≤ x) (y) (hy : y ∈ F) (xy : x < y) :
      (x = u ∧ y = v) ∨ (x = u ∧ y = w) ∨ (x = v ∧ y = w) := by
    have sx := slots _ hx bx
    have sy := slots _ hy (bx.trans xy.le)
    rcases sx with rfl|rfl|rfl <;> rcases sy with rfl|rfl|rfl
    · exact (lt_irrefl _ xy).elim
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact (lt_asymm xy uv).elim
    · exact (lt_irrefl _ xy).elim
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact (lt_asymm xy (uv.trans vw)).elim
    · exact (lt_asymm xy vw).elim
    · exact (lt_irrefl _ xy).elim
  apply extend b F f
  · intro x hx bx
    rcases slots _ hx bx with rfl|rfl|rfl
    · rw [fu]; exact ij.trans (jr.trans rb)
    · rw [fv]; exact jr.trans rb
    · rwa [fw]
  · intro x hx xb y hy by'
    have h := xn _ hx xb
    rcases slots _ hy by' with rfl|rfl|rfl
    · rwa [fu]
    · rw [fv]; exact h.trans ij
    · rw [fw]; exact (h.trans ij).trans jr
  · intro x hx bx y hy xy
    rcases shape _ hx bx _ hy xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [fu,fv]; exact ij
    · rw [fu,fw]; exact ij.trans jr
    · rw [fv,fw]; exact jr
  · intro x hx xb y hy by' t ht p
    have yt := ((unfold_T ..).mp p).2.1
    rcases shape _ hy by' _ ht yt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [fu,fv]; exact first x hx xb p
    · rw [fu,fw]; exact wide x hx xb p
    · rw [fv,fw]; exact second x hx xb p
  · intro x hx bx y hy t ht p
    obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp p
    have sy := shape _ hy (bx.trans xy.le) _ ht yt
    have sx := shape _ hx bx _ hy xy
    have eq : x = u ∧ y = v ∧ t = w := by
      have yv : y = v := by
        rcases sx with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
        · exact h
        all_goals
          rcases sy with ⟨p',_⟩|⟨p',_⟩|⟨p',_⟩
          · exact ((uv.trans vw).ne (p'.symm.trans h)).elim
          · exact ((uv.trans vw).ne (p'.symm.trans h)).elim
          · exact p'
      refine ⟨?_,yv,?_⟩
      · rcases sx with ⟨h,_⟩|⟨h,_⟩|⟨_,e⟩
        exacts [h,h,(vw.ne (yv.symm.trans e)).elim]
      · rcases sy with ⟨e,_⟩|⟨_,e⟩|⟨_,e⟩
        exacts [(uv.ne (e.symm.trans yv)).elim,e,e]
    obtain ⟨ex,ey,et⟩ := eq
    subst x; subst y; subst t
    rw [fu,fv,fw]
    exact last p

/-- Lifting the tests gives an actual positive copy of all three points
at once. Every old point is fixed, including old isolated points. -/
theorem copy_of_lift (o : Often b) (l : Lasts b z) (nb : n < b) (cl : Clear n b)
    (bu : b ≤ u) (uv : u < v) (vw : v < w) (wz : w < z)
    (slots : ∀ x ∈ F, b ≤ x → x = u ∨ x = v ∨ x = w)
    (room : ∀ x ∈ F, x < b → succ x < n)
    (L : Lift n u v) (start : T u v w → Mark n u) : Copies b F := by
  have xn (x) (hx : x ∈ F) (xb : x < b) : x < n := (lt_succ x).trans (room _ hx xb)
  refine copy_slots uv vw slots (lt_succ n) (lt_succ _) (o.succ_lt (o.succ_lt nb))
    xn ?_ (fun x hx xb p => L.first_wide (room _ hx xb) p vw)
    (fun x hx xb p => L.second (xn x hx xb).le p) ?_
  · exact fun x hx xb p => mark_of_clear (xn _ hx xb) nb.le cl
      (l.mark xb bu (uv.trans (vw.trans wz)) p)
  · intro p
    have mv : Mark u v := mark_of_clear uv le_rfl (fun _ _ _ p' => p') p
    exact L.second le_rfl (mark_comp (start p) mv)

theorem Frequent.room (s : Frequent b) (F : Finset Ω) :
    ∃ n, Good n b ∧ ∀ x ∈ F, x < b → succ x < n := by
  classical
  let K := (F.filter (· < b)).image succ
  obtain ⟨n,g,r⟩ := s K (by
    intro y hy
    obtain ⟨x,xh,rfl⟩ := Finset.mem_image.mp hy
    exact s.often.succ_lt (Finset.mem_filter.mp xh).2)
  exact ⟨n,g,fun x xh xb => r _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨xh,xb⟩))⟩

/-- An explicit obstruction. A missing three-point copy forces the loss
of an old mark at the *intermediate* roof, even if its source does not
occur in the diagram. -/
theorem copy_all_marks (s : Frequent b) (l : Lasts b z) (bu : b ≤ u)
    (uv : u < v) (vw : v < w) (wz : w < z)
    (slots : ∀ x ∈ F, b ≤ x → x = u ∨ x = v ∨ x = w)
    (cover : ∀ x < b, Mark x b → T x u v) : Copies b F := by
  obtain ⟨n,g,r⟩ := s.room F
  have L := lift_of_marks l g.below g.clear bu uv (vw.trans wz)
    (fun _ xn p => cover _ (xn.trans g.below) ((g.same xn).mp p))
  exact copy_of_lift s.often l g.below g.clear bu uv vw wz slots r L
    (fun _ => mark_of_clear (g.below.trans_le bu) le_rfl (fun _ _ _ t => t)
      (cover _ g.below g.marked))

/-- The first two new positions may be the boundary and its successor.
The third may be arbitrarily far away. -/
theorem copy_boundary (s : Frequent b) (l : Lasts b z) (vw : succ b < w) (wz : w < z)
    (slots : ∀ x ∈ F, b ≤ x → x = b ∨ x = succ b ∨ x = w) : Copies b F :=
  copy_all_marks s l le_rfl (lt_succ _) vw wz slots fun _ _ m => m

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
