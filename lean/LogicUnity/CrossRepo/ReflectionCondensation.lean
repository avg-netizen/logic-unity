import LogicUnity.CrossRepo.ReflectionRecursiveTriples
import Mathlib.Data.Finset.Preimage

/-! Finite-witness condensation for the canonical ternary relation.
Positive tests need a witness inside the candidate suborder. Negative
tests need one actual finite counterexample there. These are the two
closure obligations obtained by the elementary hull in the ZFC proof. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Expanded name for one response in the recursive definition. -/
def Response (R : Ω → Ω → Ω → Prop) (a b c : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
  (∀ x ∈ F, x < a → h x = x) ∧
  (b ∈ F → h b = a) ∧
  (∀ x ∈ F, h x < b) ∧
  (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, z < c ∧ R x y z → h z < c ∧ R (h x) (h y) (h z))

private def valEmb (A : Set Ω) : A ↪ Ω := ⟨Subtype.val, Subtype.val_injective⟩

omit [LinearOrder Ω] [WellFoundedLT Ω] in
private theorem mem_image {A : Set Ω} {F : Finset A} {x : A} :
    x.val ∈ F.map (valEmb A) ↔ x ∈ F := by
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := Finset.mem_map.mp h
    simpa only [(valEmb A).injective e] using hu
  · intro h
    exact Finset.mem_map.mpr ⟨x,h,rfl⟩

/-- Internal witnesses are exactly ambient witnesses whose tested images
stay inside the suborder. The behavior of a witness outside the test is free. -/
theorem restrict_response {A : Set Ω} (a b c : A) (F : Finset A) :
    (∃ h : A → A, Response (fun x y z : A => T x.val y.val z.val) a b c F h) ↔
      ∃ h : Ω → Ω, Response T a.val b.val c.val (F.map (valEmb A)) h ∧
        ∀ x ∈ F, h x.val ∈ A := by
  classical
  constructor
  · rintro ⟨h,hm,hf,hp,hb,hk⟩
    let H (x : Ω) := if hx : x ∈ A then (h ⟨x,hx⟩).val else x
    have eq (x : A) : H x.val = (h x).val := dif_pos x.prop
    refine ⟨H,⟨?_,?_,?_,?_,?_⟩,fun x _ => by rw [eq]; exact (h x).prop⟩
    · intro x hx y hy xy
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      change H u.val < H v.val
      rw [eq,eq]
      exact hm u hu v hv xy
    · intro x hx xa
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      change H u.val = u.val
      rw [eq, hf u hu xa]
    · intro hb'
      rw [eq, hp (mem_image.1 hb')]
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      change H u.val < b.val
      rw [eq]
      exact hb u hu
    · intro x hx y hy z hz old
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
      change H w.val < c.val ∧ T (H u.val) (H v.val) (H w.val)
      rw [eq,eq,eq]
      exact hk u hu v hv w hw old
  · rintro ⟨h,⟨hm,hf,hp,hb,hk⟩,inside⟩
    let H (x : A) : A := if hx : x ∈ F then ⟨h x.val,inside x hx⟩ else a
    have eq (x : A) (hx : x ∈ F) : (H x).val = h x.val := by simp [H,hx]
    refine ⟨H,?_,?_,?_,?_,?_⟩
    · intro x hx y hy xy
      change (H x).val < (H y).val
      rw [eq x hx, eq y hy]
      exact hm _ (mem_image.2 hx) _ (mem_image.2 hy) xy
    · intro x hx xa
      apply Subtype.ext
      rw [eq x hx]
      exact hf _ (mem_image.2 hx) xa
    · intro bx
      apply Subtype.ext
      rw [eq b bx]
      exact hp (mem_image.2 bx)
    · intro x hx
      change (H x).val < b.val
      rw [eq x hx]
      exact hb _ (mem_image.2 hx)
    · intro x hx y hy z hz old
      have good := hk _ (mem_image.2 hx) _ (mem_image.2 hy) _ (mem_image.2 hz) old
      change (H z).val < c.val ∧ T (H x).val (H y).val (H z).val
      rwa [eq x hx, eq y hy, eq z hz]

structure Closed (A : Set Ω) : Prop where
  yes : ∀ a b c : A, T a.val b.val c.val → ∀ F : Finset A, (∀ x ∈ F, x < c) →
    ∃ h : Ω → Ω, Response T a.val b.val c.val (F.map (valEmb A)) h ∧
      ∀ x ∈ F, h x.val ∈ A
  no : ∀ a b c : A, a < b → b < c → ¬ T a.val b.val c.val →
    ∃ F : Finset A, (∀ x ∈ F, x < c) ∧
      ∀ h : Ω → Ω, ¬ Response T a.val b.val c.val (F.map (valEmb A)) h

/-- The finite witness and counterexample clauses identify the exact
canonical relation on the subtype; no agreement is assumed in advance. -/
theorem induced_canonical {A : Set Ω} (C : Closed A) (a b c : A) :
    T a.val b.val c.val ↔ T a b c := by
  apply unique (fun x y z : A => T x.val y.val z.val) ?_ a b c
  intro a b c
  constructor
  · intro R
    have order := (unfold_T _ _ _).mp R
    refine ⟨order.1,order.2.1,?_⟩
    intro F before
    exact (restrict_response a b c F).2 (C.yes a b c R F before)
  · rintro ⟨ab,bc,respond⟩
    by_contra no
    obtain ⟨F,before,fail⟩ := C.no a b c ab bc no
    obtain ⟨h,H,_⟩ := (restrict_response a b c F).1 (respond F before)
    exact fail h H

/-- The bounds built into the recursion give both closure conditions
for every strict initial segment, without any elementary-hull hypothesis. -/
theorem initial_closed (q : Ω) : Closed (Set.Iio q) := by
  classical
  constructor
  · intro a b c fact F before
    obtain ⟨_,_,responses⟩ := (unfold_T _ _ _).mp fact
    obtain ⟨h,H⟩ := responses (F.map (valEmb _)) (by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
      exact before w hw)
    exact ⟨h,H, fun x hx => (H.2.2.2.1 _ (mem_image.2 hx)).trans b.prop⟩
  · intro a b c ab bc bad
    have missing :
        ∃ F : Finset Ω, (∀ x ∈ F, x < c.val) ∧ ∀ h, ¬ Response T a.val b.val c.val F h := by
      by_contra no
      apply bad
      refine (unfold_T _ _ _).2 ⟨ab,bc,?_⟩
      intro F before
      by_contra h
      exact no ⟨F,before,fun f hf => h ⟨f,hf⟩⟩
    obtain ⟨F,before,fail⟩ := missing
    let E := valEmb (Set.Iio q)
    let G := F.preimage E E.injective.injOn
    have eq : G.map E = F := by
      ext x
      constructor
      · intro hx
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_preimage.mp hu
      · intro hx
        have xp : x < q := (before x hx).trans c.prop
        exact Finset.mem_map.mpr ⟨⟨x,xp⟩,Finset.mem_preimage.mpr hx,rfl⟩
    refine ⟨G,fun x hx => before x.val (Finset.mem_preimage.mp hx),?_⟩
    change ∀ h, ¬ Response T a.val b.val c.val (G.map E) h
    rw [eq]
    exact fail

/-- Ordinary initial-segment coherence, obtained from the same finite
condensation principle as the noninitial Skolem suborders. -/
theorem initial_agrees (q : Ω) (a b c : Set.Iio q) :
    T a.val b.val c.val ↔ T a b c :=
  induced_canonical (initial_closed q) a b c

/-- The canonical relations on the two sides of a well-order
isomorphism agree. The witness test transports exactly. -/
theorem orderIso_agrees {Ξ : Type*} [LinearOrder Ξ] [WellFoundedLT Ξ]
    (e : Ω ≃o Ξ) (a b c : Ω) :
    T (e a) (e b) (e c) ↔ T a b c := by
  apply unique (fun x y z : Ω => T (e x) (e y) (e z)) ?_ a b c
  intro a b c
  let emb := e.toOrderEmbedding.toEmbedding
  constructor
  · intro f
    obtain ⟨ab,bc,R⟩ := (unfold_T _ _ _).mp f
    refine ⟨e.lt_iff_lt.mp ab,e.lt_iff_lt.mp bc,?_⟩
    intro F before
    obtain ⟨h,hm,hf,hp,hb,hk⟩ := R (F.map emb) (by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
      exact e.lt_iff_lt.mpr (before u hu))
    let g (x : Ω) := e.symm (h (e x))
    have g_eq (x : Ω) : e (g x) = h (e x) := e.apply_symm_apply _
    have mem (x : Ω) (hx : x ∈ F) : e x ∈ F.map emb :=
      Finset.mem_map.mpr ⟨x,hx,rfl⟩
    refine ⟨g,?_,?_,?_,?_,?_⟩
    · intro x hx y hy xy
      apply e.lt_iff_lt.mp
      rw [g_eq,g_eq]
      exact hm _ (mem x hx) _ (mem y hy) (e.lt_iff_lt.mpr xy)
    · intro x hx xa
      apply e.injective
      rw [g_eq]
      exact hf _ (mem x hx) (e.lt_iff_lt.mpr xa)
    · intro bx
      apply e.injective
      rw [g_eq]
      exact hp (mem b bx)
    · intro x hx
      apply e.lt_iff_lt.mp
      rw [g_eq]
      exact hb _ (mem x hx)
    · intro x hx y hy z hz old
      have out := hk _ (mem x hx) _ (mem y hy) _ (mem z hz)
        ⟨e.lt_iff_lt.mpr old.1,old.2⟩
      refine ⟨e.lt_iff_lt.mp (g_eq z ▸ out.1),?_⟩
      simpa only [g_eq] using out.2
  · rintro ⟨ab,bc,R⟩
    refine (unfold_T _ _ _).2 ⟨e.lt_iff_lt.mpr ab,e.lt_iff_lt.mpr bc,?_⟩
    intro F before
    let emb' := e.symm.toOrderEmbedding.toEmbedding
    have eq (x : Ξ) : e (emb' x) = x := e.apply_symm_apply x
    have mem (x : Ξ) (hx : x ∈ F) : emb' x ∈ F.map emb' :=
      Finset.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨g,gm,gf,gp,gb,gk⟩ := R (F.map emb') (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      apply e.lt_iff_lt.mp
      rw [eq]
      exact before y hy)
    let h (x : Ξ) := e (g (emb' x))
    refine ⟨h,?_,?_,?_,?_,?_⟩
    · intro x hx y hy xy
      apply e.lt_iff_lt.mpr
      exact gm _ (mem x hx) _ (mem y hy) (e.lt_iff_lt.mp (by simpa only [eq] using xy))
    · intro x hx xa
      change e (g (emb' x)) = x
      rw [gf _ (mem x hx) (e.lt_iff_lt.mp (by simpa only [eq] using xa)), eq]
    · intro bx
      have H : b ∈ F.map emb' := by
        have h := mem (e b) bx
        change e.symm (e b) ∈ F.map emb' at h
        simpa only [OrderIso.symm_apply_apply] using h
      change e (g (e.symm (e b))) = e a
      rw [OrderIso.symm_apply_apply,gp H]
    · intro x hx
      exact e.lt_iff_lt.mpr (gb _ (mem x hx))
    · intro x hx y hy z hz old
      have cut : emb' z < c := e.lt_iff_lt.mp (by simpa only [eq] using old.1)
      have act : T (e (emb' x)) (e (emb' y)) (e (emb' z)) := by simpa only [eq] using old.2
      have out := gk _ (mem x hx) _ (mem y hy) _ (mem z hz) ⟨cut,act⟩
      exact ⟨e.lt_iff_lt.mpr out.1,out.2⟩

/-- The positive-diagram closure used by the hull argument. The finite
protected set is explicit, so it can include the named target midpoint. -/
def Samples (A : Set Ω) (c : Ω) : Prop :=
  ∀ (F G : Finset Ω), (∀ x ∈ F, x < c) → G ⊆ F → (∀ x ∈ G, x ∈ A) →
    ∃ h : Ω → Ω, (∀ x ∈ F, h x ∈ A) ∧
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ G, h x = x) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (h x) (h y) (h z)

/-- Collapse is enough to transport the fixed and pinned tuple.
The set-theoretic hull proof supplies the hypotheses about A and φ. -/
theorem top_of_closed_samples {A : Set Ω} (close : Closed A)
    {a b c q : Ω} (ab : a < b) (bc : b < c) (qb : q ≤ b)
    (φ : A ≃o Set.Iio q) (sample : Samples A c)
    (fix : ∀ x < a, ∃ hx : x ∈ A, (φ ⟨x,hx⟩).val = x)
    (pin : ∃ hb : b ∈ A, (φ ⟨b,hb⟩).val = a) : T a b c := by
  classical
  obtain ⟨hb,bp⟩ := pin
  have agree (x y z : A) :
      T x.val y.val z.val ↔ T (φ x).val (φ y).val (φ z).val :=
    (induced_canonical close x y z).trans
      ((orderIso_agrees φ x y z).symm.trans (initial_agrees q _ _ _).symm)
  refine (unfold_T _ _ _).2 ⟨ab,bc,?_⟩
  intro F before
  let G := F.filter (fun x => x < a ∨ x = b)
  have inside (x : Ω) (hx : x ∈ G) : x ∈ A := by
    rcases (Finset.mem_filter.mp hx).2 with left | rfl
    · exact (fix x left).choose
    · exact hb
  obtain ⟨j,ji,jm,jf,jr⟩ := sample F G before (Finset.filter_subset _ _) inside
  let h (x : Ω) := if hx : x ∈ F then (φ ⟨j x,ji x hx⟩).val else x
  have eq (x : Ω) (hx : x ∈ F) : h x = (φ ⟨j x,ji x hx⟩).val := dif_pos hx
  have protect (x : Ω) (hx : x ∈ G) (ha : x ∈ A) :
      h x = (φ ⟨x,ha⟩).val := by
    rw [eq x ((Finset.mem_filter.mp hx).1)]
    have e : (⟨j x,ji x ((Finset.mem_filter.mp hx).1)⟩ : A) = ⟨x,ha⟩ :=
      Subtype.ext (jf x hx)
    rw [e]
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    rw [eq x hx,eq y hy]
    exact φ.strictMono (jm x hx y hy xy)
  · intro x hx xa
    obtain ⟨ha,hφ⟩ := fix x xa
    exact (protect x (Finset.mem_filter.mpr ⟨hx,Or.inl xa⟩) ha).trans hφ
  · intro bx
    exact (protect b (Finset.mem_filter.mpr ⟨bx,Or.inr rfl⟩) hb).trans bp
  · intro x hx
    rw [eq x hx]
    exact (φ ⟨j x,ji x hx⟩).prop.trans_le qb
  · intro x hx y hy z hz old
    have fz : h z < c := by
      rw [eq z hz]
      exact ((φ ⟨j z,ji z hz⟩).prop.trans_le qb).trans bc
    refine ⟨fz,?_⟩
    rw [eq x hx,eq y hy,eq z hz]
    exact (agree ⟨j x,ji x hx⟩ ⟨j y,ji y hy⟩ ⟨j z,ji z hz⟩).1 (jr x hx y hy z hz old.2)

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.induced_canonical
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.initial_agrees
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.orderIso_agrees

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.top_of_closed_samples
