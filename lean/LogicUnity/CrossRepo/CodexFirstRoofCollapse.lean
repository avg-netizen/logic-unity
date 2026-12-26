import LogicUnity.CrossRepo.CodexFirstRoofLocal

/-!
# A last positive roof from exactness strictly below it

The suborder may omit any number of points of the final interval.
For sources above the first omission, only earlier false triples
need witnesses. No witness of a false triple at the last roof is used.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Condensation

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c t w : Ω} {A B : Set Ω}

/-- Ambient representatives of an order isomorphism on the two sets.
Nothing is required of either function outside its stated domain. -/
structure Compression (A B : Set Ω) where
  f : Ω → Ω
  g : Ω → Ω
  into : ∀ ⦃x⦄, x ∈ A → f x ∈ B
  back : ∀ ⦃x⦄, x ∈ B → g x ∈ A
  left : ∀ ⦃x⦄, x ∈ A → g (f x) = x
  right : ∀ ⦃x⦄, x ∈ B → f (g x) = x
  ord : ∀ ⦃x y⦄, x ∈ A → y ∈ A → x < y → f x < f y
  rev : ∀ ⦃x y⦄, x ∈ B → y ∈ B → x < y → g x < g y

omit [WellFoundedLT Ω] in
def Compression.inv (d : Compression A B) : Compression B A :=
  ⟨d.g,d.f,d.back,d.into,d.right,d.left,d.rev,d.ord⟩

theorem Compression.move (d : Compression A B) (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (bc : b < c)
    (prior : ∀ ⦃x y z⦄, x ∈ A → y ∈ A → z ∈ A → z < c →
      (T x y z ↔ T (d.f x) (d.f y) (d.f z)))
    (L : Local A a b c) : Local B (d.f a) (d.f b) (d.f c) := by
  classical
  intro F sub low
  have mem (x) (hx : x ∈ F) : d.g x ∈ F.image d.g := Finset.mem_image_of_mem _ hx
  have ins (x) (hx : x ∈ F) := d.back (sub _ hx)
  have lt (x) (hx : x ∈ F) : d.g x < c :=
    (d.rev (sub _ hx) (d.into hc) (low _ hx)).trans_eq (d.left hc)
  obtain ⟨h,⟨inc,fix,pin,bd,keep⟩,inA⟩ := L (F.image d.g) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ins _ hx) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact lt _ hx)
  have out (x) (hx : x ∈ F) := inA _ (mem _ hx)
  have bound (x) (hx : x ∈ F) := d.ord (out _ hx) hb (bd _ (mem _ hx))
  refine ⟨fun x => d.f (h (d.g x)),⟨?_,?_,?_,bound,?_⟩,fun x hx => d.into (out _ hx)⟩
  · intro x hx y hy xy
    exact d.ord (out _ hx) (out _ hy)
      (inc _ (mem _ hx) _ (mem _ hy) (d.rev (sub _ hx) (sub _ hy) xy))
  · intro x hx xa
    have l := (d.rev (sub _ hx) (d.into ha) xa).trans_eq (d.left ha)
    change d.f (h (d.g x)) = x
    rw [fix _ (mem _ hx) l,d.right (sub _ hx)]
  · intro m
    change d.f (h (d.g (d.f b))) = d.f a
    rw [d.left hb,pin (d.left hb ▸ mem _ m)]
  · intro x hx y hy z hz r
    have t := (prior (ins _ hx) (ins _ hy) (ins _ hz) (lt _ hz)).mpr
      (by rw [d.right (sub _ hx),d.right (sub _ hy),d.right (sub _ hz)]; exact r.2)
    have kept := keep _ (mem _ hx) _ (mem _ hy) _ (mem _ hz) ⟨lt _ hz,t⟩
    exact ⟨(bound _ hz).trans (d.ord hb hc bc),
      (prior (out _ hx) (out _ hy) (out _ hz) kept.1).mp kept.2⟩

/-- Earlier false triples with a gap below their source have some
retained finite test admitting no ambient answer. -/
def EarlierFailures (A : Set Ω) (w : Ω) : Prop :=
  ∀ ⦃a b c⦄, a ∈ A → b ∈ A → c ∈ A → a < b → b < c → c < w →
    (∃ x < a, x ∉ A) → ¬ T a b c →
    ∃ F : Finset Ω, (∀ x ∈ F, x ∈ A) ∧ (∀ x ∈ F, x < c) ∧ ∀ g, ¬ Response T a b c F g

theorem EarlierFailures.recover (s : BelowSample A w) (neg : EarlierFailures A w)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (ab : a < b) (bc : b < c) (cw : c < w)
    (L : Local A a b c) : T a b c := by
  by_cases pre : ∀ x < a, x ∈ A
  · exact s.of_local hb hc pre ab bc cw L
  push Not at pre
  by_contra no
  obtain ⟨F,sub,low,fail⟩ := neg ha hb hc ab bc cw pre no
  obtain ⟨g,r,_⟩ := L F sub low
  exact fail _ r

/-- At w the conclusion is only positive. This extra point is what lets
one copy the last point in a first-failure test without sampling it. -/
theorem Compression.at_last (d : Compression A B)
    (endpt : w ∈ A) (full : ∀ x < d.f w, x ∈ B)
    (s : BelowSample A w) (neg : EarlierFailures A w)
    (hc : c ∈ A) (cw : c ≤ w) (ha : a ∈ A) (hb : b ∈ A) :
    (T a b c → T (d.f a) (d.f b) (d.f c)) ∧
    (c < w → T (d.f a) (d.f b) (d.f c) → T a b c) := by
  induction c using WellFoundedLT.induction generalizing a b with
  | ind c ih =>
    have prior {x y z} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (zc : z < c) :
        T x y z ↔ T (d.f x) (d.f y) (d.f z) := by
      have zw := zc.trans_le cw
      have both := ih _ zc hz zw.le hx hy
      exact ⟨both.1,both.2 zw⟩
    have ffull (x) (xc : x < d.f c) : x ∈ B := by
      apply full
      rcases cw.lt_or_eq with l|rfl
      · exact xc.trans (d.ord hc endpt l)
      · exact xc
    constructor
    · intro e
      obtain ⟨ab,bc,_⟩ := (unfold_T ..).mp e
      apply (local_initial ffull (d.ord ha hb ab) (d.ord hb hc bc)).mp
      exact d.move ha hb hc bc @prior (s.localize ha hb cw e)
    · intro earlier e
      obtain ⟨fab,fbc,_⟩ := (unfold_T ..).mp e
      have ab : a < b := by
        simpa only [d.left ha,d.left hb] using d.rev (d.into ha) (d.into hb) fab
      have bc : b < c := by
        simpa only [d.left hb,d.left hc] using d.rev (d.into hb) (d.into hc) fbc
      apply neg.recover s ha hb hc ab bc earlier
      have step : Local A (d.g (d.f a)) (d.g (d.f b)) (d.g (d.f c)) := by
        apply d.inv.move (d.into ha) (d.into hb) (d.into hc) fbc _
          ((local_initial ffull fab fbc).mpr e)
        intro x y z hx hy hz zc
        have l := (d.rev hz (d.into hc) zc).trans_eq (d.left hc)
        have t := (prior (d.back hx) (d.back hy) (d.back hz) l).symm
        rw [d.right hx,d.right hy,d.right hz] at t
        exact t
      rwa [d.left ha,d.left hb,d.left hc] at step

theorem Compression.copy (d : Compression A B)
    (endpt : w ∈ A) (full : ∀ x < d.f w, x ∈ B)
    (s : BelowSample A w) (neg : EarlierFailures A w)
    (space : d.f w < b) {F : Finset Ω}
    (inside : ∀ x ∈ F, x ∈ A) (bd : ∀ x ∈ F, x ≤ w)
    (fix : ∀ x ∈ F, x < b → d.f x = x) : Copies b F := by
  refine ⟨d.f,?_,fix,fun _ hx _ hy lt => d.ord (inside _ hx) (inside _ hy) lt,?_⟩
  · intro x hx
    rcases (bd _ hx).lt_or_eq with l | rfl
    · exact (d.ord (inside _ hx) endpt l).trans space
    · exact space
  · intro x hx y hy z hz r
    exact (d.at_last endpt full s neg (inside _ hz) (bd _ hz) (inside _ hx) (inside _ hy)).1 r

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
