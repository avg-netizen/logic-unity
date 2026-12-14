import LogicUnity.CrossRepo.ReflectionTernaryBoundaryMarks

/-! Signed ternary initial cuts in an enlarged language which also
samples global pairs and an arbitrary additional unary predicate.
This is a set-sized result on a chosen canonical ordinal segment. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

open Cardinal Set Ordinal
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

def ProfileInitial (U : Ω → Prop) (a : Ω) : Prop :=
  ∀ (F K : Finset Ω), K ⊆ F → (∀ x ∈ K, x<a) →
    ∃ h : Ω → Ω, (∀ x ∈ F, h x<a) ∧ (∀ x ∈ K, h x=x) ∧
      (∀ x ∈ F, ∀ y ∈ F, x<y → h x<h y) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z ↔ T (h x) (h y) (h z)) ∧
      (∀ x ∈ F, ∀ y ∈ F, LongPair x y → LongPair (h x) (h y)) ∧
      (∀ x ∈ F, U x → U (h x))

theorem ProfileInitial.port {U : Ω → Prop} {a : Ω} (ha : ProfileInitial U a) :
    PortInitial a := by
  intro F K sub low
  obtain ⟨h,bd,fix,ord,trip,ports,_⟩ := ha F K sub low
  exact ⟨h,bd,fix,ord,fun x hx y hy z hz => (trip x hx y hy z hz).1,ports⟩

theorem ProfileInitial.stable {U : Ω → Prop} {a : Ω} (ha : ProfileInitial U a) :
    StableRoof a := by
  classical
  intro x y xy ya atA t yt
  obtain ⟨h,bd,fix,ord,trip,_,_⟩ := ha {x,y,t} {x,y}
    (by intro z hz; simp at hz; rcases hz with rfl|rfl <;> simp)
    (by intro z hz; simp at hz; rcases hz with rfl|rfl; exacts [xy.trans ya,ya])
  have fx := fix x (by simp)
  have fy := fix y (by simp)
  have ht := ord y (by simp) t (by simp) yt
  rw [fy] at ht
  apply (trip x (by simp) y (by simp) t (by simp)).2
  rw [fx,fy]
  exact top_down atA ht (bd t (by simp))

-- All requests are finite Boolean profiles; there are only countably
-- many even though the points in a request are arbitrary ordinals.
private abbrev Recipe := Σ n : ℕ, (Fin n → Bool) ×
  ((Fin n × Fin n × Fin n) → Bool) × ((Fin n × Fin n) → Bool) × (Fin n → Bool)

private def Realizes (U : Ω → Prop) (r : Recipe) (f g : Fin r.1 → Ω) : Prop :=
  StrictMono g ∧
  (∀ i, r.2.1 i = true → g i=f i) ∧
  (∀ i j k, T (g i) (g j) (g k) ↔ r.2.2.1 (i,j,k)=true) ∧
  (∀ i j, r.2.2.2.1 (i,j)=true → LongPair (g i) (g j)) ∧
  (∀ i, r.2.2.2.2 i=true → U (g i))

private noncomputable def sampleOp (U : Ω → Prop) (r : Recipe) (f : Fin r.1 → Ω) :
    Finset Ω := by
  classical
  exact if yes : ∃ g, Realizes U r f g then Finset.univ.image yes.choose else ∅

private noncomputable def sampleAt {b : Ω} (U : Set.Iio b → Prop)
    (r : Recipe) (f : Fin r.1 → Ω) : Finset Ω := by
  classical
  exact if inside : ∀ i, f i<b then
    (sampleOp U r (fun i => ⟨f i,inside i⟩)).image Subtype.val else ∅

theorem profileInitial_cofinal_of_cut {b q : Ω} (U : Set.Iio b → Prop) {d : Cardinal.{u}}
    (reg : d.IsRegular) (unc : ℵ₀<d) (full : d ≤ #(Iio b))
    (localSize : ∀ x<b, #(Iio x)<d) (qb : q<b) :
    ∃ a : Set.Iio b, q<a.val ∧ ProfileInitial U a := by
  classical
  let B : Set Ω := Iio q ∪ {q}
  have seed : #B < d := (mk_union_le _ _).trans_lt (add_lt_of_lt unc.le
    (localSize q qb) (by rw [mk_singleton]; exact one_lt_aleph0.trans unc))
  let Arg (k : ULift.{u} Recipe) := Fin k.down.1
  letI (k : ULift.{u} Recipe) : Fintype (Arg k) := inferInstanceAs (Fintype (Fin k.down.1))
  obtain ⟨A,inc,sm,holds,down⟩ := ReflectionSmallHull.exists_typed_hull (Arg := Arg)
    (fun k => sampleAt U k.down) reg unc (mk_le_aleph0 (α := ULift.{u} Recipe))
    localSize seed
  have miss : (Iio b \ A).Nonempty := by
    by_contra h
    have sub : Iio b ⊆ A := by
      intro x xb
      by_contra no
      exact h ⟨x,xb,no⟩
    exact (not_lt_of_ge (full.trans (mk_le_mk_of_subset sub))) sm
  let a := wellFounded_lt.min (Iio b \ A) miss
  have am : a∈Iio b \ A := wellFounded_lt.prop_min miss
  have cut (z : Ω) (zb : z<b) : z∈A ↔ z<a := by
    refine ⟨?_,?_⟩
    · intro zh
      by_contra no
      rcases lt_or_eq_of_le (le_of_not_gt no) with h | h
      · exact am.2 (down z zh zb a h)
      · exact am.2 (h ▸ zh)
    · intro za
      by_contra bad
      exact wellFounded_lt.not_lt_min _
        (show z∈Iio b \ A from ⟨zb,bad⟩) za
  have qa : q<a := (cut q qb).1 (inc (by simp [B]))
  refine ⟨⟨a,am.1⟩,qa,?_⟩
  intro F K sub protect
  let e := F.orderIsoOfFin rfl
  let v (i : Fin F.card) := (e i).val
  let r : Recipe := ⟨F.card,fun i => decide (v i∈K),
    fun ijk => decide (T (v ijk.1) (v ijk.2.1) (v ijk.2.2)),
    fun ij => decide (LongPair (v ij.1) (v ij.2)),fun i => decide (U (v i))⟩
  let f (i : Fin r.1) : Set.Iio b := if v i∈K then v i else ⟨q,qb⟩
  have fA (i : Fin r.1) : (f i).val∈A := by
    by_cases hm : v i∈K
    · simpa only [f,if_pos hm] using ((cut (v i).val (v i).prop).2 (protect _ hm))
    · simpa only [f,if_neg hm] using (inc (by simp [B]) : q∈A)
  have yes : ∃ g, Realizes U r f g := by
    refine ⟨v,e.strictMono,?_,?_,?_,?_⟩
    · intro i hp
      have hm : v i∈K := decide_eq_true_eq.mp hp
      simp [f,hm]
    · intro i j k
      exact (decide_eq_true_iff).symm
    · intro i j
      exact decide_eq_true_eq.mp
    · intro i
      exact decide_eq_true_eq.mp
  let g := yes.choose
  have ok : Realizes U r f g := yes.choose_spec
  have low (i : Fin r.1) : (g i).val<a := by
    refine (cut _ (g i).prop).1 (holds ⟨r⟩ (fun i => (f i).val) fA _ ?_)
    unfold sampleAt sampleOp
    have inside : ∀ i, (f i).val<b := fun i => (f i).prop
    rw [dif_pos inside]
    change (g i).val ∈ (if h : ∃ g, Realizes U r f g then
      Finset.univ.image h.choose else ∅).image Subtype.val
    rw [dif_pos yes]
    exact Finset.mem_image.mpr ⟨g i,Finset.mem_image_of_mem _ (Finset.mem_univ _),rfl⟩
  let h (x : Set.Iio b) := if hx : x∈F then g (e.symm ⟨x,hx⟩) else x
  have eh (x : Set.Iio b) (hx : x∈F) : h x = g (e.symm ⟨x,hx⟩) := dif_pos hx
  have ev (x : Set.Iio b) (hx : x∈F) : v (e.symm ⟨x,hx⟩) = x :=
    congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨h,fun x hx => ?_,?_,?_,?_,?_,?_⟩
  · rw [eh _ hx]
    exact low _
  · intro x hx
    let i := e.symm ⟨x,sub hx⟩
    have pk : v i∈K := by simpa only [i,ev]
    rw [eh _ (sub hx),show e.symm ⟨x,sub hx⟩=i from rfl,
      ok.2.1 i (by exact decide_eq_true_eq.mpr pk)]
    simp only [f,if_pos pk,i,ev]
  · intro x hx y hy xy
    simp only [eh _ hx,eh _ hy]
    exact ok.1 (e.symm.strictMono xy)
  · intro x hx y hy z hz
    rw [eh _ hx,eh _ hy,eh _ hz,ok.2.2.1]
    simp only [r,ev,decide_eq_true_eq]
  · intro x hx y hy lp
    rw [eh _ hx,eh _ hy]
    apply ok.2.2.2.1
    simpa only [r,ev,decide_eq_true_eq]
  · intro x hx ux
    rw [eh _ hx]
    apply ok.2.2.2.2
    simpa only [r,ev,decide_eq_true_eq]

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.profileInitial_cofinal_of_cut
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.ProfileInitial.stable
