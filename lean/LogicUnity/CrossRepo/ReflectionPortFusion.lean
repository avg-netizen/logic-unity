import LogicUnity.CrossRepo.ReflectionRecursiveTriples

/-! Composition of two pinned diagram maps. A long terminal pair
can fuse with an ordinary inner triple: the second map only needs
to act below the pinned intermediate roof. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- All later tops in the present ordered carrier. -/
def LongPair (a b : Ω) : Prop :=
  a < b ∧ ∀ t, b < t → T a b t

/-- Compose two finite responders at their shared roof. -/
theorem fuse_at_roof {a b c t : Ω} (inner : T a b c) (outer : T b c t) :
    T a c t := by
  classical
  obtain ⟨ab,bc,respond⟩ := (unfold_T _ _ _).mp inner
  obtain ⟨_,ct,outerR⟩ := (unfold_T _ _ _).mp outer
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

/-- A global terminal pair can fuse with one ordinary inner triple. -/
theorem LongPair.fuse {a b c : Ω} (inner : T a b c) (outer : LongPair b c) :
    LongPair a c :=
  ⟨((unfold_T ..).mp inner).1.trans outer.1, fun t ht => fuse_at_roof inner (outer.2 t ht)⟩

/-- At a common roof the ternary edges are transitive in the first two positions. -/
theorem adjacent_trans_at_roof {a b c t : Ω} (left : T a b t) (right : T b c t) :
    T a c t :=
  fuse_at_roof (top_down left ((unfold_T ..).mp right).1 ((unfold_T ..).mp right).2.1) right

/-- At any fixed roof, an ω-clique with its boundary marks is exactly a chain
of consecutive edges at that roof. This needs no global ports. -/
theorem clique_at_roof_iff {X : ℕ → Ω} (inc : StrictMono X) {t : Ω} (below : ∀ i, X i < t) :
    (∀ i, T (X i) (X (i+1)) t) ↔
      (∀ i j, i < j → T (X i) (X j) t) ∧
      (∀ i j k, i < j → j < k → T (X i) (X j) (X k)) := by
  constructor
  · intro h
    have chain (j : ℕ) : ∀ i, i < j → T (X i) (X j) t := by
      induction j with
      | zero => intro i hi; omega
      | succ j ih =>
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
        · exact adjacent_trans_at_roof (ih i lt) (h j)
        · exact h i
    exact ⟨fun i j => chain j i, fun i j k ij jk => top_down (chain j i ij) (inc jk) (below k)⟩
  · exact fun h i => h.1 i (i+1) (Nat.lt_succ_self _)

/-- The four-point clique has only two independent tests:
the consecutive pair edges into its last point. -/
theorem four_clique_iff {a b c d : Ω} :
    (T a b c ∧ T a b d ∧ T a c d ∧ T b c d) ↔ T a b d ∧ T b c d := by
  constructor
  · exact fun h => ⟨h.2.1,h.2.2.2⟩
  · rintro ⟨l,r⟩
    have n := (unfold_T ..).mp r
    exact ⟨top_down l n.1 n.2.1,l,adjacent_trans_at_roof l r,r⟩

theorem LongPair.trans {a b c : Ω} (f : LongPair a b) (g : LongPair b c) : LongPair a c :=
  LongPair.fuse (f.2 c g.1) g

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.LongPair.fuse

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.fuse_at_roof
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.clique_at_roof_iff
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.four_clique_iff
