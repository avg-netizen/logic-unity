import LogicUnity.CrossRepo.ReflectionRecursiveTriples

/-! Composition of two pinned diagram maps. A long terminal pair
can fuse with an ordinary inner triple: the second map only needs
to act below the pinned intermediate roof. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- All later tops in the present ordered carrier. -/
def LongPair (a b : Ω) : Prop :=
  a < b ∧ ∀ t, b < t → T a b t

/-- Fusion only uses a single inner top, not a second long pair. -/
theorem LongPair.fuse {a b c : Ω} (inner : T a b c) (outer : LongPair b c) :
    LongPair a c := by
  classical
  obtain ⟨ab,bc,respond⟩ := (unfold_T _ _ _).mp inner
  refine ⟨ab.trans bc,?_⟩
  intro t ct
  obtain ⟨_,_,outerR⟩ := (unfold_T _ _ _).mp (outer.2 t ct)
  refine (unfold_T _ _ _).2 ⟨ab.trans bc,ct,?_⟩
  intro F before
  obtain ⟨f,fmono,ffix,fpin,fbound,fkeep⟩ := outerR F before
  let G := F.image f
  have asG (x : Ω) (hx : x ∈ F) : f x ∈ G := Finset.mem_image_of_mem _ hx
  obtain ⟨g,gmono,gfix,gpin,gbound,gkeep⟩ := respond G (by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact fbound x hx)
  refine ⟨g ∘ f,?_,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    exact gmono _ (asG x hx) _ (asG y hy) (fmono _ hx _ hy xy)
  · intro x hx xa
    have fx := ffix x hx (xa.trans ab)
    have keep := gfix _ (asG x hx) (by rwa [fx])
    simpa [Function.comp_def, fx] using keep
  · intro hc
    have P := fpin hc
    have bg : b ∈ G := P ▸ asG c hc
    simpa only [Function.comp_apply,P] using gpin bg
  · intro x hx
    exact (gbound _ (asG x hx)).trans bc
  · intro x hx y hy z hz old
    have fT := (fkeep _ hx _ hy _ hz old).2
    have gT := gkeep _ (asG x hx) _ (asG y hy) _ (asG z hz) ⟨fbound z hz,fT⟩
    exact ⟨gT.1.trans ct,gT.2⟩

theorem LongPair.trans {a b c : Ω} (f : LongPair a b) (g : LongPair b c) : LongPair a c :=
  LongPair.fuse (f.2 c g.1) g

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.LongPair.fuse
