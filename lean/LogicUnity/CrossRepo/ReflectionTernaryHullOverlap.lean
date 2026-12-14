import LogicUnity.CrossRepo.ReflectionTernaryHull
import LogicUnity.CrossRepo.ReflectionPortFusion

/-! Compare two exact condensations of the same positive-sampling
system. The original common pin is preserved before either collapse;
the shorter condensation has to land below the longer pin. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

open Set
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem collapsed_iff {A : Set Ω} (C : Closed A) {c : Ω} (f : A ≃o Set.Iio c) (x y z : A) :
    T x.val y.val z.val ↔ T (f x).val (f y).val (f z).val :=
  (induced_canonical C x y z).trans
    ((orderIso_agrees f x y z).symm.trans (initial_agrees c _ _ _).symm)

theorem top_between_hulls {A B : Set Ω} (ca : Closed A) (cb : Closed B)
    {a b c q : Ω} (ab : a<b) (bc : b<c) (qb : q≤b)
    (φ : A ≃o Set.Iio q) (ψ : B ≃o Set.Iio c)
    (sample : ∀ cap, Samples A cap)
    (room : ∀ H : Finset Ω, ∃ cap, ∀ x∈H,x<cap)
    (fix : ∀ x<a, ∃ ax : x∈A, ∃ bx : x∈B, (φ ⟨x,ax⟩).val=x ∧ (ψ ⟨x,bx⟩).val=x)
    (pin : ∃ κ, ∃ ak : κ∈A, ∃ bk : κ∈B, (φ ⟨κ,ak⟩).val=a ∧ (ψ ⟨κ,bk⟩).val=b) :
    T a b c := by
  classical
  obtain ⟨κ,ak,bk,ap,bp⟩ := pin
  apply (unfold_T ..).2
  refine ⟨ab,bc,?_⟩
  intro F cut
  let before (x : Ω) : B := if h : x<c then ψ.symm ⟨x,h⟩ else ⟨κ,bk⟩
  have back (x : Ω) (hx : x∈F) : (ψ (before x)).val=x := by
    simp [before,dif_pos (cut _ hx)]
  have order (x : Ω) (hx : x∈F) (y : Ω) (hy : y∈F) (xy : x<y) : before x<before y :=
    ψ.lt_iff_lt.mp (show (ψ (before x)).val<(ψ (before y)).val by rwa [back _ hx,back _ hy])
  let conv (x : Ω) := (before x).val
  let H := F.image conv
  let K := (F.filter (fun x => x<a ∨ x=b)).image conv
  have mem (x : Ω) (hx : x∈F) : conv x∈H := Finset.mem_image_of_mem _ hx
  have pinned (x : Ω) (hx : x∈F) (t : Ω) (ht : t∈B) (hit : (ψ ⟨t,ht⟩).val=x) :
      before x=⟨t,ht⟩ :=
    ψ.injective (Subtype.ext ((back _ hx).trans hit.symm))
  have sub : K⊆H := Finset.image_subset_image (Finset.filter_subset _ _)
  have KI (z : Ω) (hz : z∈K) : z∈A := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rcases (Finset.mem_filter.mp hx).2 with prob | rfl
    · obtain ⟨xa,xb,e,ff⟩ := fix _ prob
      change (before x).val∈A
      rw [pinned x (Finset.mem_filter.mp hx).1 _ xb ff]
      exact xa
    · change (before x).val∈A
      rw [pinned x (Finset.mem_filter.mp hx).1 _ bk bp]
      exact ak
  obtain ⟨d,Hd⟩ := room H
  obtain ⟨j,ji,jo,jf,jt⟩ := sample d H K Hd sub KI
  let h (x : Ω) := if hx : x∈F then (φ ⟨j (conv x),ji _ (mem _ hx)⟩).val else x
  have eq (x : Ω) (hx : x∈F) : h x=(φ ⟨j (conv x),ji _ (mem _ hx)⟩).val := dif_pos hx
  have fixed (x : Ω) (hx : x∈F) (protect : x<a ∨ x=b)
      (t : Ω) (ha : t∈A) (hb : t∈B) (hit : (ψ ⟨t,hb⟩).val=x) :
      h x=(φ ⟨t,ha⟩).val := by
    rw [eq _ hx]
    have kx : conv x∈K := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,protect⟩)
    have get := jf _ kx
    have cv : conv x=t := congrArg Subtype.val (pinned _ hx _ hb hit)
    exact congrArg (fun u : A => (φ u).val) (Subtype.ext (get.trans cv))
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    rw [eq _ hx,eq _ hy]
    exact φ.strictMono (jo _ (mem _ hx) _ (mem _ hy) (order x hx y hy xy))
  · intro x hx xa
    obtain ⟨ax,bx,f1,f2⟩ := fix _ xa
    exact (fixed x hx (Or.inl xa) x ax bx f2).trans f1
  · intro hx
    exact (fixed b hx (Or.inr rfl) κ ak bk bp).trans ap
  · intro x hx
    rw [eq x hx]
    exact (φ ⟨j (conv x),ji _ (mem _ hx)⟩).prop.trans_le qb
  · intro x hx y hy z hz ternary
    have old : T (conv x) (conv y) (conv z) := by
      apply (collapsed_iff cb ψ (before x) (before y) (before z)).2
      simpa only [back _ hx,back _ hy,back _ hz] using ternary.2
    have fresh := jt _ (mem _ hx) _ (mem _ hy) _ (mem _ hz) old
    refine ⟨(show h z<q from by rw [eq _ hz]; exact (φ _).prop).trans (qb.trans_lt bc),?_⟩
    rw [eq _ hx,eq _ hy,eq _ hz]
    exact (collapsed_iff ca φ _ _ _).1 fresh

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.top_between_hulls
