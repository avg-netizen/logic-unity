import LogicUnity.CrossRepo.ReflectionTernaryHullOverlap
import LogicUnity.CrossRepo.ReflectionBaseLadder

/-! A single tall exact ternary hull supplies the **overlapping**
finite pullback. No membership embedding, nested hull, or already
elementary capped map is an input. Constructing a tall hull, unlike
the small fixed-tail hulls, remains a separate existence problem. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

open Set
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The cap-inclusive version of positive diagram sampling. -/
def AllSamples (A : Set Ω) : Prop :=
  ∀ (F K : Finset Ω), K ⊆ F → (∀ x∈K,x∈A) →
    ∃ h : Ω → Ω, (∀ x∈F,h x∈A) ∧ (∀ x∈F,∀ y∈F,x<y → h x<h y) ∧
      (∀ x∈K,h x=x) ∧ ∀ x∈F,∀ y∈F,∀ z∈F,T x y z → T (h x) (h y) (h z)

theorem allSamples_of_samples {A : Set Ω} (samples : ∀ cap, Samples A cap)
    (room : ∀ F : Finset Ω, ∃ cap,∀ x∈F,x<cap) : AllSamples A := by
  intro F K sub inA
  obtain ⟨d,hd⟩ := room F
  exact samples d F K hd sub inA

/-- Pullbacks are required to preserve positive T facts including
the upper cap itself, not only the masked lower diagram. -/
def CapPullback (a b c : Ω) : Prop :=
  ∀ (F : Finset Ω), (∀ x∈F,x≤c) →
    ∃ h : Ω → Ω,
      (∀ x∈F,∀ y∈F,x<y → h x<h y) ∧
      (∀ x∈F,x<a → h x=x) ∧
      (b∈F → h b=a) ∧ (c∈F → h c=b) ∧
      ∀ x∈F,∀ y∈F,∀ z∈F,T x y z → T (h x) (h y) (h z)

theorem capPullback_of_tall_hull {A : Set Ω} (close : Closed A) (sample : AllSamples A)
    {a b c q : Ω} (φ : A ≃o Set.Iio q)
    (fix : ∀ x<a, ∃ hx : x∈A,(φ ⟨x,hx⟩).val=x)
    (pinB : ∃ hb : b∈A,(φ ⟨b,hb⟩).val=a)
    (pinC : ∃ hc : c∈A,(φ ⟨c,hc⟩).val=b) : CapPullback a b c := by
  classical
  intro F _
  obtain ⟨hb,pb⟩ := pinB
  obtain ⟨hc,pc⟩ := pinC
  let K := F.filter (fun x => x<a ∨ x=b ∨ x=c)
  have k (x : Ω) (hx : x∈F) (hit : x<a ∨ x=b ∨ x=c) : x∈K :=
    Finset.mem_filter.mpr ⟨hx,hit⟩
  have inA (x : Ω) (hx : x∈K) : x∈A := by
    rcases (Finset.mem_filter.mp hx).2 with small | rfl | rfl
    · exact (fix _ small).choose
    · exact hb
    · exact hc
  obtain ⟨j,ji,ord,jfix,keep⟩ := sample F K (Finset.filter_subset _ _) inA
  let h (x : Ω) := if hx : x∈F then (φ ⟨j x,ji _ hx⟩).val else x
  have eq (x : Ω) (hx : x∈F) : h x=(φ ⟨j x,ji _ hx⟩).val := dif_pos hx
  have protect (x : Ω) (hx : x∈F) (xa : x∈A) (hit : x<a ∨ x=b ∨ x=c) :
      h x=(φ ⟨x,xa⟩).val := by
    rw [eq _ hx]
    exact congrArg (fun w : A => (φ w).val) (Subtype.ext (jfix _ (k _ hx hit)))
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    rw [eq _ hx,eq _ hy]
    exact φ.strictMono (ord _ hx _ hy xy)
  · intro x hx xa
    obtain ⟨xx,eqx⟩ := fix _ xa
    exact (protect _ hx xx (Or.inl xa)).trans eqx
  · intro f
    exact (protect _ f hb (Or.inr (Or.inl rfl))).trans pb
  · intro f
    exact (protect _ f hc (Or.inr (Or.inr rfl))).trans pc
  · intro x hx y hy z hz t
    rw [eq _ hx,eq _ hy,eq _ hz]
    exact (collapsed_iff close φ _ _ _).1 (keep _ hx _ hy _ hz t)

theorem first_of_capPullback {a b c : Ω} (ab : a<b) (bc : b<c)
    (R : CapPullback a b c) : T a b c := by
  classical
  apply (unfold_T ..).2
  refine ⟨ab,bc,?_⟩
  intro F cut
  let G := insert c F
  have cG : c∈G := Finset.mem_insert_self _ _
  have inside (x : Ω) (hx : x∈F) : x∈G := Finset.mem_insert_of_mem hx
  obtain ⟨h,ord,fix,pin,cap,keep⟩ := R G (fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | h
    · rfl
    · exact (cut _ h).le)
  have bd (x : Ω) (hx : x∈F) : h x<b := cap cG ▸ ord _ (inside _ hx) _ cG (cut _ hx)
  exact ⟨h,fun _ hx _ hy => ord _ (inside _ hx) _ (inside _ hy),
    fun _ hx => fix _ (inside _ hx),fun hx => pin (inside _ hx),bd,
    fun _ hx _ hy z hz t => ⟨(bd _ hz).trans bc,keep _ (inside _ hx) _ (inside _ hy) z (inside _ hz) t.2⟩⟩

private noncomputable def asSys : ReflectionCertificates.Sys Ω where
  Fact := Act
  reflect := system.reflect
  pointer := by
    intro _ _ _ _ _ _ _ h
    obtain ⟨_,_,_,bad,_,_⟩ := h
    simp at bad

theorem extension_of_capPullback {a b c : Ω} (ab : a<b) (bc : b<c)
    (R : CapPullback a b c) : BaseLadder.Extension asSys a b := by
  classical
  intro q qa K small marks
  let F := insert q (insert a (insert b (insert c K)))
  obtain ⟨h,ord,fix,pin,cap,keep⟩ := R F (by
    intro x hx
    simp only [F,Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact (qa.trans (ab.trans bc)).le
    · exact (ab.trans bc).le
    · exact bc.le
    · rfl
    · exact ((small _ hx).trans (ab.trans bc)).le)
  have qF : q∈F := by simp [F]
  have aF : a∈F := by simp [F]
  have bF : b∈F := by simp [F]
  have cF : c∈F := by simp [F]
  have kF (x : Ω) (hx : x∈K) : x∈F := by simp [F,hx]
  have patch {x y z : Ω} (hx : x∈F) (hy : y∈F) (hz : z∈F) :
      BaseLadder.Triple asSys x y z → BaseLadder.Triple asSys (h x) (h y) (h z) :=
    fun f => (act_triple ..).2 (keep _ hx _ hy _ hz ((act_triple ..).1 f))
  refine ⟨h a,?_,?_,?_,?_,?_,?_⟩
  · simpa only [fix _ qF qa] using ord _ qF _ aF qa
  · simpa only [pin bF] using ord _ aF _ bF ab
  · intro x hx
    simpa only [fix _ (kF _ hx) (small _ hx)] using ord _ (kF _ hx) _ aF (small _ hx)
  · simpa only [BaseLadder.Triple,pin bF,cap cF] using
      patch aF bF cF ((act_triple ..).2 (first_of_capPullback ab bc R))
  · intro x hx
    simpa only [BaseLadder.Triple,fix _ (kF _ hx) (small _ hx),pin bF] using
      patch (kF _ hx) aF bF (marks _ hx)
  · intro x hx y hy t
    simpa only [BaseLadder.Triple,fix _ (kF _ hx) (small _ hx),fix _ (kF _ hy) (small _ hy)] using
      patch (kF _ hx) (kF _ hy) aF t

theorem clique_of_tall_hull {A : Set Ω} (close : Closed A) (sample : AllSamples A)
    {a b c q s : Ω} (qa : s<a) (ab : a<b) (bc : b<c) (φ : A ≃o Set.Iio q)
    (fix : ∀ x<a, ∃ hx : x∈A,(φ ⟨x,hx⟩).val=x)
    (pinB : ∃ hb : b∈A,(φ ⟨b,hb⟩).val=a)
    (pinC : ∃ hc : c∈A,(φ ⟨c,hc⟩).val=b) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i,X i<a) ∧
      ∀ i j k,i<j → j<k → T (X i) (X j) (X k) := by
  obtain ⟨X,inc,less,_,tri⟩ := BaseLadder.ladder_of_extension asSys
    (extension_of_capPullback ab bc (capPullback_of_tall_hull close sample φ fix pinB pinC))
    (fun _ => s) (fun _ => qa)
  exact ⟨X,inc,fun i => (less i).2.1,fun i j k ij jk => (act_triple ..).1 (tri _ _ _ ij jk)⟩

/-- A collapse fixes any point whose whole strict initial segment
is present. This does not require the entire hull to be initial. -/
theorem fixesInitialPoint {A : Set Ω} {q x : Ω} (φ : A ≃o Set.Iio q)
    (hx : x∈A) (initial : ∀ y<x, y∈A) : (φ ⟨x,hx⟩).val=x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    let y := (φ ⟨x,hx⟩).val
    rcases lt_trichotomy y x with lt | eq | gt
    · have yi := initial _ lt
      have ye := ih _ lt yi (fun z zy => initial _ (zy.trans lt))
      have step := φ.strictMono (show (⟨y,yi⟩ : A)<⟨x,hx⟩ from lt)
      change (φ ⟨y,yi⟩).val<y at step
      rw [ye] at step
      exact (lt_irrefl _ step).elim
    · exact eq
    · have xq : x<q := gt.trans (φ ⟨x,hx⟩).prop
      let z := φ.symm ⟨x,xq⟩
      have zx : z.val<x := by
        have k := φ.symm.strictMono
          (show (⟨x,xq⟩ : Set.Iio q)<φ ⟨x,hx⟩ from gt)
        rw [OrderIso.symm_apply_apply] at k
        exact k
      have eqz := ih _ zx z.prop (fun t ht => initial _ (ht.trans zx))
      have hit : (φ z).val=x := congrArg Subtype.val (φ.apply_symm_apply _)
      exact (ne_of_lt zx (eqz.symm.trans hit)).elim

/-- A missed lower point, but a collapse that still reaches the
original boundary, is the exact two-cardinal-shaped sufficient input.
The lower hull need not be a membership structure at all. -/
theorem clique_of_gapped_tall_hull {A : Set Ω} (close : Closed A) (sample : AllSamples A)
    {b q s : Ω} (hb : b∈A) (bq : b<q) (sA : s∈A) (sb : s<b)
    (φ : A ≃o Set.Iio q)
    (down : ∀ x∈A,x<b → ∀ y<x,y∈A) (miss : ∃ x<b,x∉A) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i,X i<b) ∧
      ∀ i j k,i<j → j<k → T (X i) (X j) (X k) := by
  let a := (φ ⟨b,hb⟩).val
  have fix (x : Ω) (xa : x<a) : ∃ hx : x∈A,(φ ⟨x,hx⟩).val=x := by
    let z := φ.symm ⟨x,xa.trans (φ ⟨b,hb⟩).prop⟩
    have zb : z.val<b := by
      have e := φ.symm.strictMono
        (show (⟨x,xa.trans (φ ⟨b,hb⟩).prop⟩ : Set.Iio q)<φ ⟨b,hb⟩ from xa)
      rw [OrderIso.symm_apply_apply] at e
      exact e
    have same := fixesInitialPoint φ z.prop (down _ z.prop zb)
    have hit : (φ z).val=x := congrArg Subtype.val (φ.apply_symm_apply _)
    have zx := same.symm.trans hit
    exact ⟨zx ▸ z.prop,by simpa only [← zx] using hit⟩
  have ab : a<b := by
    by_contra! ba
    obtain ⟨x,xb,notA⟩ := miss
    exact notA (fix _ (xb.trans_le ba)).choose
  have sa : s<a := by
    have e := fixesInitialPoint φ sA (down _ sA sb)
    have lt := φ.strictMono (show (⟨s,sA⟩ : A)<⟨b,hb⟩ from sb)
    change (φ ⟨s,sA⟩).val<a at lt
    rwa [e] at lt
  let c := φ.symm ⟨b,bq⟩
  have bc : b<c.val := φ.lt_iff_lt.mp (show φ ⟨b,hb⟩<φ c from by
    change a<(φ c).val
    rw [φ.apply_symm_apply]
    exact ab)
  have e : (φ c).val=b := congrArg Subtype.val (φ.apply_symm_apply _)
  obtain ⟨X,inc,low,edges⟩ := clique_of_tall_hull close sample sa ab bc φ fix
    ⟨hb,rfl⟩ ⟨c.prop,e⟩
  exact ⟨X,inc,fun i => (low i).trans ab,edges⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.capPullback_of_tall_hull
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.clique_of_tall_hull

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.clique_of_gapped_tall_hull
