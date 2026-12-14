import LogicUnity.CrossRepo.ReflectionTernaryStableCuts

/-! Use the global-pair predicate, not just the sampled ternary atoms,
to turn a signed initial cut into a canonical first-successor mark.
The root is truly moved across an interval: a need not be adjacent
to b. All roofs strictly bigger than b+1 are a separate question. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Positive existence suffices in the enlarged language, with both
the ordinary triples and the *global* pairs. -/
def PortInitial (a : Ω) : Prop :=
  ∀ (F K : Finset Ω), K ⊆ F → (∀ x ∈ K, x<a) →
    ∃ h : Ω → Ω, (∀ x ∈ F, h x<a) ∧ (∀ x ∈ K, h x=x) ∧
      (∀ x ∈ F, ∀ y ∈ F, x<y → h x<h y) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (h x) (h y) (h z)) ∧
      (∀ x ∈ F, ∀ y ∈ F, LongPair x y → LongPair (h x) (h y))

/-- Outer stable cut profile, expressed independently of the target b:
preserve actual ternary atoms and realize every protected positive
global pair at the new cut, not necessarily globally. -/
def MarkProfile (a : Ω) : Prop :=
  ∀ (F K : Finset Ω), K ⊆ F → (∀ x ∈ K, x<a) →
    ∃ h : Ω → Ω, (∀ x ∈ F, h x<a) ∧ (∀ x ∈ K, h x=x) ∧
      (∀ x ∈ F, ∀ y ∈ F, x<y → h x<h y) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (h x) (h y) (h z)) ∧
      (∀ x ∈ F, ∀ y ∈ F, LongPair x y → T (h x) (h y) a)

/-- At a stable b's successor roof, all positive facts with roof b can
be transported through globally long pairs. Facts with smaller roofs
need only the ordinary positive diagram. -/
theorem boundary_mark_of_profile {a b c : Ω}
    (a0 : MarkProfile a) (b0 : StableRoof b) (ab : a<b) (bc : b<c)
    (succ : ∀ x<c, x≤b) : T a b c := by
  classical
  apply (unfold_T _ _ _).2
  refine ⟨ab,bc,?_⟩
  intro F cut
  let G := F.erase b
  let K := G.filter (· < a)
  have kG : K ⊆ G := Finset.filter_subset _ _
  have allK (x : Ω) (hx : x∈K) : x<a := (Finset.mem_filter.mp hx).2
  obtain ⟨f,low,fixed,ord,keep,ports⟩ := a0 G K kG allK
  have gi (x : Ω) (hx : x∈F) (xb : x≠b) : x∈G := Finset.mem_erase.mpr ⟨xb,hx⟩
  have cls (x : Ω) (hx : x∈F) : x<b ∨ x=b := (succ _ (cut _ hx)).lt_or_eq
  let h (x : Ω) : Ω := if x=b then a else f x
  have hb : h b=a := by simp [h]
  have hf (x : Ω) (xb : x<b) : h x=f x := if_neg xb.ne
  refine ⟨h,?_,?_,fun _ => hb,?_,?_⟩
  · intro x hx y hy xy
    have xb := xy.trans_le (succ _ (cut _ hy))
    rw [hf _ xb]
    rcases cls _ hy with yb | rfl
    · rw [hf _ yb]
      exact ord _ (gi _ hx xb.ne) _ (gi _ hy yb.ne) xy
    · rw [hb]
      exact low _ (gi _ hx xb.ne)
  · intro x hx xa
    have xb := xa.trans ab
    rw [hf _ xb]
    exact fixed _ (Finset.mem_filter.mpr ⟨gi _ hx xb.ne,xa⟩)
  · intro x hx
    rcases cls _ hx with xb | rfl
    · rw [hf _ xb]
      exact (low _ (gi _ hx xb.ne)).trans ab
    · simpa only [hb] using ab
  · intro x hx y hy z hz edge
    obtain ⟨xy,yz,_⟩ := (unfold_T ..).1 edge.2
    have yb := yz.trans_le (succ _ (cut _ hz))
    have xb := xy.trans yb
    have xG := gi _ hx xb.ne
    have yG := gi _ hy yb.ne
    rw [hf _ xb,hf _ yb]
    rcases cls _ hz with zb | rfl
    · rw [hf _ zb]
      have zG := gi _ hz zb.ne
      exact ⟨(low _ zG).trans (ab.trans bc),keep _ xG _ yG _ zG edge.2⟩
    · rw [hb]
      exact ⟨ab.trans bc,ports _ xG _ yG ⟨xy,b0 xy yb edge.2⟩⟩

theorem PortInitial.markProfile {a : Ω} (p : PortInitial a) : MarkProfile a := by
  intro F K sub small
  obtain ⟨h,lo,fix,ord,keep,pair⟩ := p F K sub small
  exact ⟨h,lo,fix,ord,keep,fun x hx y hy lp => (pair x hx y hy lp).2 a (lo y hy)⟩

theorem boundary_mark_of_portInitial {a b c : Ω}
    (a0 : PortInitial a) (b0 : StableRoof b) (ab : a<b) (bc : b<c)
    (succ : ∀ x<c, x≤b) : T a b c :=
  boundary_mark_of_profile a0.markProfile b0 ab bc succ

theorem MarkProfile.portInitial {a : Ω} (p : MarkProfile a) (stable : StableRoof a) :
    PortInitial a := by
  intro F K sub small
  obtain ⟨h,lo,fix,ord,keep,mark⟩ := p F K sub small
  refine ⟨h,lo,fix,ord,keep,fun x hx y hy lp => ?_⟩
  have xy := ord _ hx _ hy lp.1
  exact ⟨xy,stable xy (lo y hy) (mark x hx y hy lp)⟩

/-- Reflection through a single true mark recovers its entire
positive profile when the outer point already samples the expanded
language. This direction does not assume stability at a. -/
theorem markProfile_of_boundary {a b c : Ω} (b0 : PortInitial b)
    (mark : T a b c) : MarkProfile a := by
  classical
  intro F K sub small
  obtain ⟨ab,bc,R⟩ := (unfold_T ..).1 mark
  obtain ⟨f,lo,fix,ord,keep,pair⟩ := b0 F K sub (fun x hx => (small _ hx).trans ab)
  let G := insert b (F.image f)
  have bG : b∈G := Finset.mem_insert_self _ _
  have inG (x : Ω) (hx : x∈F) : f x∈G :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  have cut (x : Ω) (hx : x∈G) : x<c := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact bc
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact (lo _ hv).trans bc
  obtain ⟨g,inc,gfix,pin,_,preserve⟩ := R G cut
  have bpin : g b=a := pin bG
  refine ⟨g ∘ f,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro x hx
    exact bpin ▸ inc _ (inG _ hx) _ bG (lo _ hx)
  · intro x hx
    change g (f x)=x
    have eq := fix _ hx
    rw [eq]
    exact gfix _ (eq ▸ inG _ (sub hx)) (small _ hx)
  · intro x hx y hy xy
    exact inc _ (inG _ hx) _ (inG _ hy) (ord _ hx _ hy xy)
  · intro x hx y hy z hz fact
    exact (preserve _ (inG _ hx) _ (inG _ hy) _ (inG _ hz)
      ⟨(lo _ hz).trans bc,keep x hx y hy z hz fact⟩).2
  · intro x hx y hy long
    have edge := (pair _ hx _ hy long).2 b (lo _ hy)
    have moved := (preserve _ (inG _ hx) _ (inG _ hy) _ bG ⟨bc,edge⟩).2
    simpa only [Function.comp_apply,bpin] using moved

/-- For stable cuts which sample the expanded language, first-successor
marks at every such target are equivalent to one target-independent
profile at the source. No assertion about later tops is hidden here. -/
theorem boundary_mark_iff_profile {a b c : Ω}
    (b0 : PortInitial b) (bs : StableRoof b) (ab : a<b) (bc : b<c)
    (succ : ∀ x<c, x≤b) (ass : StableRoof a) : T a b c ↔ PortInitial a :=
  ⟨fun h => (markProfile_of_boundary b0 h).portInitial ass,
    fun h => boundary_mark_of_portInitial h bs ab bc succ⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.boundary_mark_of_portInitial
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.markProfile_of_boundary
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.boundary_mark_iff_profile
