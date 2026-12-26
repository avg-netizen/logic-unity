import LogicUnity.CrossRepo.CodexFirstRoofCopy
import LogicUnity.CrossRepo.ReflectionCondensation

/-!
# Condensation up to, and including, the last point of a test

Sampling below the last point is enough. For the converse one needs
counterexamples only for earlier triples with a gap below the source.
The last roof itself is used in the forward direction alone.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof

open Condensation
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c t u v w : Ω} {A B : Set Ω} {F : Finset Ω}

/-- All points already in the chosen suborder can be protected. -/
def BelowSample (A : Set Ω) (w : Ω) : Prop :=
  ∀ ⦃y⦄, y ∈ A → y < w → ∀ F : Finset Ω, (∀ x ∈ F, x < y) →
    ∃ g : Ω → Ω, (∀ x ∈ F, g x < y) ∧ (∀ x ∈ F, g x ∈ A) ∧ (∀ x ∈ F, x ∈ A → g x = x) ∧
    (∀ x ∈ F, ∀ y ∈ F, x < y → g x < g y) ∧
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (g x) (g y) (g z))

/-- The restricted game is expressed using ambient points. -/
def Local (A : Set Ω) (a b c : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x ∈ A) → (∀ x ∈ F, x < c) →
    ∃ h, Response T a b c F h ∧ ∀ x ∈ F, h x ∈ A

theorem BelowSample.localize (s : BelowSample A w)
    (ha : a ∈ A) (hb : b ∈ A) (cw : c ≤ w) (e : T a b c) : Local A a b c := by
  classical
  intro F inside low
  obtain ⟨_,bc,R⟩ := (unfold_T ..).mp e
  obtain ⟨h,inc,fix,pin,bd,keep⟩ := R F low
  have mem (x) (hx : x ∈ F) : h x ∈ F.image h := Finset.mem_image_of_mem _ hx
  obtain ⟨g,gb,ga,gf,gi,gp⟩ := s hb (bc.trans_le cw) (F.image h) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact bd _ hx)
  have bound (x) (hx : x ∈ F) : g (h x) < b := gb _ (mem _ hx)
  refine ⟨g ∘ h,⟨fun x hx y hy xy => gi _ (mem _ hx) _ (mem _ hy) (inc _ hx _ hy xy),
    ?_,?_,bound,?_⟩,fun x hx => ga _ (mem _ hx)⟩
  · intro x hx xa
    have f := fix _ hx xa
    exact (gf _ (mem _ hx) (f.symm ▸ inside _ hx)).trans f
  · intro m
    have p := pin m
    exact (gf _ (mem _ m) (p.symm ▸ ha)).trans p
  · intro x hx y hy z hz r
    exact ⟨(bound _ hz).trans bc,gp _ (mem _ hx) _ (mem _ hy) _ (mem _ hz)
      (keep _ hx _ hy _ hz r).2⟩

/-- If the protected segment is present then even a negative witness
can be sampled. No preservation of negative atoms is required. -/
theorem BelowSample.of_local (s : BelowSample A w) (hb : b ∈ A) (hc : c ∈ A)
    (pre : ∀ x < a, x ∈ A) (ab : a < b) (bc : b < c) (cw : c < w)
    (L : Local A a b c) : T a b c := by
  classical
  apply (unfold_T ..).mpr
  refine ⟨ab,bc,?_⟩
  intro F low
  obtain ⟨g,gl,ga,gf,gi,gp⟩ := s hc cw F low
  have mg (x) (hx : x ∈ F) : g x ∈ F.image g := Finset.mem_image_of_mem _ hx
  obtain ⟨h,⟨inc,fix,pin,bd,keep⟩,_⟩ := L (F.image g) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact ga _ hx) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact gl _ hx)
  refine ⟨h ∘ g,fun x hx y hy xy => inc _ (mg _ hx) _ (mg _ hy)
    (gi _ hx _ hy xy),?_,?_,fun x hx => bd _ (mg _ hx),?_⟩
  · intro x hx xa
    have eq := gf _ hx (pre _ xa)
    exact (fix _ (mg _ hx) (eq.trans_lt xa)).trans eq
  · intro m
    have f := gf _ m hb
    exact (congrArg h f).trans (pin (f ▸ mg _ m))
  · intro x hx y hy z hz p
    exact keep _ (mg _ hx) _ (mg _ hy) _ (mg _ hz)
      ⟨gl _ hz,gp _ hx _ hy _ hz p.2⟩

theorem local_initial (full : ∀ x < c, x ∈ B)
    (ab : a < b) (bc : b < c) : Local B a b c ↔ T a b c := by
  constructor
  · intro L
    apply (unfold_T ..).mpr
    refine ⟨ab,bc,fun F low => ?_⟩
    obtain ⟨g,r,_⟩ := L F (fun _ hx => full _ (low _ hx)) low
    exact ⟨g,r⟩
  · intro e F _ low
    obtain ⟨g,inc,fix,pin,bd,p⟩ := ((unfold_T ..).mp e).2.2 F low
    exact ⟨g,⟨inc,fix,pin,bd,p⟩,fun _ hx => full _ ((bd _ hx).trans bc)⟩

/-- Every source is a stable cut through the whole roof. -/
theorem clear_of_triple (e : T a b c) : Clear a c := by
  classical
  intro x y ya t
  obtain ⟨xy,_,_⟩ := (unfold_T ..).mp t
  obtain ⟨ab,bc,R⟩ := (unfold_T ..).mp e
  have yc := ya.trans (ab.trans bc)
  refine (unfold_T ..).mpr ⟨xy,yc,?_⟩
  intro F low
  obtain ⟨h,inc,fix,_,bd,keep⟩ := R F low
  have img (x) (hx : x ∈ F) : h x ∈ F.image h := Finset.mem_image_of_mem _ hx
  obtain ⟨g,ga,gf,gi,gp,_⟩ := toCut e (F.image h) (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact bd _ hp)
  apply respond t _ yc
  refine ⟨g ∘ h,fun _ hp => ga _ (img _ hp),?_,
    fun _ hp _ hq pq => gi _ (img _ hp) _ (img _ hq) (inc _ hp _ hq pq),?_⟩
  · intro p hp pa
    have f := fix _ hp pa
    exact (gf _ (img _ hp) (f.trans_lt pa)).trans f
  · intro p hp q hq z hz r
    exact gp _ (img _ hp) _ (img _ hq) _ (img _ hz)
      (keep _ hp _ hq _ hz ⟨low _ hz,r⟩).2

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
