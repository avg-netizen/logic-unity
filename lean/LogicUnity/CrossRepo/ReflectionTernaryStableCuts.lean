import LogicUnity.CrossRepo.ReflectionTernaryFirstSource
import LogicUnity.CrossRepo.ReflectionFiniteArityHull

/-! Countable cuts can already reflect all finite signed ternary
profiles. In particular an uncountable initial ordinal is not needed
in the first-source test once the candidate cut closes under these
profiles. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

open Cardinal Ordinal Set CleanTwoLeafZFC

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

def SignedInitial (a : Ω) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ω) (pins : Fin n → Bool), (∀ i, pins i = true → x i < a) →
    ∃ y : Fin n → Ω, (∀ i, y i < a) ∧ (∀ i, pins i = true → y i = x i) ∧
      (∀ i j, y i < y j ↔ x i < x j) ∧
      (∀ i j k, T (y i) (y j) (y k) ↔ T (x i) (x j) (x k))

/-- Preserving negative facts, not just positive ones, makes a signed
initial cut decide the global port property at all smaller pairs. -/
theorem stable_of_signedInitial {a : Ω} (H : SignedInitial a) : StableRoof a := by
  classical
  intro x y xy ya fact t yt
  by_contra no
  let X : Fin 3 → Ω := ![x,y,t]
  let pin : Fin 3 → Bool := ![true,true,false]
  have prot : ∀ i, pin i = true → X i < a := by
    intro i p
    fin_cases i
    · exact xy.trans ya
    · exact ya
    · simp [pin] at p
  obtain ⟨Y,low,fixed,ord,edge⟩ := H 3 X pin prot
  have x' : Y 0 = x := fixed 0 rfl
  have y' : Y 1 = y := fixed 1 rfl
  have w : y < Y 2 := by simpa only [y'] using (ord 1 2).mpr yt
  exact no ((edge 0 1 2).mp (by rw [x',y']; exact top_down fact w (low 2)))

private abbrev Profile := Σ n : ℕ, (Fin n → Bool) ×
  ((Fin n × Fin n) → Bool) × ((Fin n × Fin n × Fin n) → Bool)

private abbrev Pt (κ : Ordinal.{0}) := ↥(Set.Iio κ)

private def Fits {κ : Ordinal.{0}} {b : Pt κ} (p : Profile)
    (f g : Fin p.1 → Set.Iio b) : Prop :=
  (∀ i, p.2.1 i = true → g i = f i) ∧
  (∀ i j, g i < g j ↔ p.2.2.1 (i,j) = true) ∧
  (∀ i j k, T (g i).val (g j).val (g k).val ↔ p.2.2.2 (i,j,k) = true)

private noncomputable def operation {κ : Ordinal.{0}} {b : Pt κ}
    (p : Profile) (f : Fin p.1 → Set.Iio b) : Finset (Set.Iio b) := by
  classical
  exact if has : ∃ g, Fits p f g then Finset.univ.image has.choose else ∅

private noncomputable def operationAt {κ : Ordinal.{0}} (b : Pt κ)
    (p : Profile) (f : Fin p.1 → Pt κ) : Finset (Pt κ) := by
  classical
  exact if bd : ∀ i, f i < b then
    (operation p (fun i => ⟨f i,bd i⟩)).image Subtype.val
  else ∅

private theorem cut_size {κ : Ordinal.{0}} (x : Pt κ) :
    #(Set.Iio x) = Cardinal.lift.{1} x.val.card := by
  let e : Set.Iio x ≃ Set.Iio x.val := {
    toFun y := ⟨y.val.val,y.prop⟩
    invFun y := ⟨⟨y.val,(show y.val < x.val from y.prop).trans x.prop⟩,y.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Cardinal.mk_congr e).trans (Cardinal.mk_Iio_ordinal _)

private abbrev largerCard (d : Cardinal.{0}) : Cardinal.{1} := Cardinal.lift.{1} d

private theorem below_size {κ : Ordinal.{0}} {b : Pt κ} {d : Cardinal.{0}}
    (da : d.ord = b.val) {x : Pt κ} (xb : x < b) : #(Set.Iio x) < largerCard d := by
  rw [cut_size,largerCard,Cardinal.lift_lt,← Cardinal.lt_ord,da]
  exact xb

/-- Signed initial cuts are cofinal below every regular uncountable
initial ordinal. In particular they can be chosen countable below ω₁.
The conclusion talks about tests anywhere in the ambient carrier, not
only tests below that initial ordinal. -/
theorem signedInitial_cofinal {κ : Ordinal.{0}} {b q : Pt κ} {d : Cardinal.{0}}
    (reg : d.IsRegular) (unc : ℵ₀ < d) (da : d.ord = b.val) (qb : q < b) :
    ∃ a : Pt κ, q < a ∧ a < b ∧ SignedInitial a := by
  classical
  let B : Set (Pt κ) := Iio q ∪ {q}
  have unc' : ℵ₀ < largerCard d := by
    have h : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < largerCard d := Cardinal.lift_lt.mpr unc
    rwa [Cardinal.lift_aleph0] at h
  have seed : #B < largerCard d := (mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le
    (below_size da qb) (by rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans unc'))
  let Arg (k : ULift.{1} Profile) := Fin k.down.1
  letI (k : ULift.{1} Profile) : Fintype (Arg k) := inferInstanceAs (Fintype (Fin k.down.1))
  obtain ⟨A,inc,sm,holds,down⟩ := ReflectionSmallHull.exists_typed_hull (Arg := Arg)
    (fun k => operationAt b k.down) reg.lift unc' (mk_le_aleph0 (α := ULift.{1} Profile))
    (b := b) (fun _ h => below_size da h) seed
  have miss : (Iio b \ A).Nonempty := by
    by_contra none
    have big : Iio b ⊆ A := by
      intro z zb
      by_contra za
      exact none ⟨z,zb,za⟩
    have size := mk_le_mk_of_subset big
    rw [cut_size,← da,Cardinal.card_ord] at size
    exact (not_lt_of_ge size) sm
  let a : Pt κ := wellFounded_lt.min (Iio b \ A) miss
  have am : a ∈ Iio b \ A := wellFounded_lt.prop_min miss
  have cut (z : Pt κ) (zb : z < b) : z ∈ A ↔ z < a := by
    refine ⟨?_,?_⟩
    · intro zh
      by_contra no
      rcases lt_or_eq_of_le (le_of_not_gt no) with h | h
      · exact am.2 (down z zh zb a h)
      · exact am.2 (h ▸ zh)
    · intro za
      by_contra bad
      exact wellFounded_lt.not_lt_min _ (show z ∈ Iio b \ A from ⟨zb,bad⟩) za
  have qa : q < a := (cut q qb).mp (inc (by simp [B]))
  refine ⟨a,qa,am.1,?_⟩
  intro n x pin keepPins
  let p : Profile := ⟨n,pin,fun ij => decide (x ij.1 < x ij.2),
    fun ijk => decide (T (x ijk.1) (x ijk.2.1) (x ijk.2.2))⟩
  let f (i : Fin n) := if pin i = true then x i else q
  have low (i : Fin n) : f i < a := by
    by_cases h : pin i = true
    · simpa [f,h] using keepPins i h
    · simpa [f,h] using qa
  have bd (i : Fin n) : f i < b := (low i).trans am.1
  let F := insert q (Finset.univ.image f)
  let top := F.max' (by simp [F])
  have topb : top < b := by
    have h : top ∈ insert q (Finset.univ.image f) := Finset.max'_mem F (by simp [F])
    rcases Finset.mem_insert.mp h with e | h
    · exact e.symm ▸ qb
    · obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
      exact e ▸ bd i
  have tc : (Order.succ (max ℵ₀ top.val.card)).ord ≤ b.val := by
    rw [← da,Cardinal.ord_le_ord]
    apply Order.succ_le_of_lt
    exact max_lt unc (Cardinal.lt_ord.mp (by rwa [da]))
  obtain ⟨y,yb,fix,ord,-,edge⟩ := countable_signed_diagram_below tc x
  let g (i : Fin n) : Set.Iio b := ⟨y i,yb i⟩
  have has : ∃ z, Fits p (fun i => ⟨f i,bd i⟩) z := by
    refine ⟨g,?_,?_,?_⟩
    · intro i ip
      have hit : pin i = true := ip
      have fi : f i = x i := if_pos hit
      have le : x i ≤ top := by
        rw [← fi]
        exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i,Finset.mem_univ _,rfl⟩))
      exact Subtype.ext ((fix i le).trans fi.symm)
    · intro i j
      exact (ord i j).trans (decide_eq_true_iff).symm
    · intro i j k
      exact (edge i j k).trans (decide_eq_true_iff).symm
  let z := has.choose
  have hz := has.choose_spec
  have zA (i : Fin n) : (z i).val ∈ A := by
    apply holds (⟨p⟩ : ULift.{1} Profile) f (fun i => (cut (f i) (bd i)).mpr (low i))
    change (z i).val ∈ operationAt b p f
    unfold operationAt operation
    rw [dif_pos bd,dif_pos has]
    exact Finset.mem_image.mpr ⟨z i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩
  refine ⟨fun i => (z i).val,fun i => (cut _ (z i).prop).mp (zA i),?_ ,?_ ,?_⟩
  · intro i hp
    exact (congrArg Subtype.val (hz.1 i hp)).trans (if_pos hp)
  · intro i j
    exact (hz.2.1 i j).trans decide_eq_true_iff
  · intro i j k
    exact (hz.2.2 i j k).trans decide_eq_true_iff

/-- The signed-cut condition is closed under limits. It only needs one
earlier cut above the particular finite set of protected parameters. -/
theorem SignedInitial.of_cofinal {a : Ω}
    (C : ∀ F : Finset Ω, (∀ x ∈ F, x < a) →
      ∃ d < a, SignedInitial d ∧ ∀ x ∈ F, x < d) : SignedInitial a := by
  classical
  intro n x pin hp
  let K : Finset Ω := (Finset.univ.filter (fun i => pin i = true)).image x
  have mem (i : Fin n) (h : pin i = true) : x i ∈ K :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have below (z : Ω) (hz : z ∈ K) : z < a := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hp i (Finset.mem_filter.mp hi).2
  obtain ⟨d,da,low,above⟩ := C K below
  obtain ⟨y,yD,pinned,order,triples⟩ := low n x pin (fun i h => above _ (mem i h))
  exact ⟨y,fun i => (yD i).trans da,pinned,order,triples⟩

/-- Stable port roofs can be chosen cofinally under each uncountable
regular initial ordinal, even though those roofs need not be cardinals. -/
theorem stableRoof_cofinal {κ : Ordinal.{0}} {b q : Pt κ} {d : Cardinal.{0}}
    (reg : d.IsRegular) (unc : ℵ₀ < d) (da : d.ord = b.val) (qb : q < b) :
    ∃ a : Pt κ, q < a ∧ a < b ∧ StableRoof a := by
  obtain ⟨a,qa,ab,ok⟩ := signedInitial_cofinal reg unc da qb
  exact ⟨a,qa,ab,stable_of_signedInitial ok⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.stable_of_signedInitial
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.signedInitial_cofinal

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.SignedInitial.of_cofinal
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.stableRoof_cofinal
