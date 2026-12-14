import LogicUnity.CrossRepo.ReflectionTernaryHull
import LogicUnity.CrossRepo.ReflectionPortConstruction

/-! A wholly Lean-checked ZFC construction of the Clean two-leaf
certificate, with no assumed supply of ports or elementary suborders. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanTwoLeafZFC

open Cardinal Ordinal Set
open PortConstruction
open RecursiveTriples.Condensation

private abbrev Pt (κ : Ordinal.{0}) := ↥(Set.Iio κ)

private def segmentIso {κ : Ordinal.{0}} (q : Pt κ) :
    Set.Iio q ≃o Set.Iio q.val where
  toFun x := ⟨x.val.val,x.prop⟩
  invFun x := ⟨⟨x.val,show x.val < κ from (show x.val < q.val from x.prop).trans q.prop⟩,x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem segment_size {κ : Ordinal.{0}} (q : Pt κ) :
    #(Set.Iio q) = Cardinal.lift.{1} q.val.card :=
  (Cardinal.mk_congr (segmentIso q).toEquiv).trans (Cardinal.mk_Iio_ordinal _)

private theorem segment_type {κ : Ordinal.{0}} (q : Pt κ) :
    Ordinal.type (α := Set.Iio q) LT.lt = Ordinal.lift.{1} q.val :=
  (segmentIso q).ordinalType_congr.trans (Ordinal.type_lt_Iio _)

private theorem collapse_fixed {κ : Ordinal.{0}} {A : Set (Pt κ)} {q x : Pt κ}
    (φ : A ≃o Set.Iio q) (hx : x ∈ A) (down : ∀ y < x, y ∈ A) :
    (φ ⟨x,hx⟩).val = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    let y := (φ ⟨x,hx⟩).val
    rcases lt_trichotomy y x with h | h | h
    · have yp := down y h
      have eq := ih y h yp (fun z zy => down z (zy.trans h))
      have lt := φ.strictMono (show (⟨y,yp⟩ : A) < ⟨x,hx⟩ from h)
      change (φ ⟨y,yp⟩).val < y at lt
      exact (not_lt_of_ge eq.ge lt).elim
    · exact h
    · have xq : x < q := h.trans (φ ⟨x,hx⟩).prop
      let z := φ.symm ⟨x,xq⟩
      have e : φ z = ⟨x,xq⟩ := φ.apply_symm_apply _
      have zx : z.val < x := by
        have hh := φ.symm.strictMono
          (show (⟨x,xq⟩ : Set.Iio q) < φ ⟨x,hx⟩ from h)
        rw [OrderIso.symm_apply_apply] at hh
        exact hh
      have eq := ih z.val zx z.prop (fun w wz => down w (wz.trans zx))
      have same : z.val = x := eq.symm.trans (congrArg Subtype.val e)
      exact (ne_of_lt zx same).elim

/-- A single small, exactly condensed hull supplies a long pair above any
prescribed lower cutoff. The middle is the selected regular initial ordinal. -/
theorem long_pairs_at_regular {κ : Ordinal.{0}} {b q : Pt κ} {c : Cardinal.{0}}
    (reg : c.IsRegular) (unc : ℵ₀ < c) (bval : b.val = c.ord) (qb : q < b) :
    ∃ a : Pt κ, q < a ∧ a < b ∧ ∀ t > b, RecursiveTriples.T a b t := by
  classical
  let C := Cardinal.lift.{1} c
  have unc' : ℵ₀ < C := by
    have h : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} c :=
      Cardinal.lift_lt.mpr unc
    rw [Cardinal.lift_aleph0] at h
    exact h
  have loc (x : Pt κ) (xb : x < b) : #(Set.Iio x) < C := by
    rw [segment_size,show C = Cardinal.lift.{1} c from rfl,Cardinal.lift_lt,← Cardinal.lt_ord,← bval]
    exact xb
  let B : Set (Pt κ) := (Set.Iio q ∪ {q}) ∪ {b}
  have single (x : Pt κ) : #({x} : Set (Pt κ)) < C := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans unc'
  have seed : #B < C :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le
      ((mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le (loc q qb) (single q))) (single b))
  obtain ⟨A, bin, small, clo, sam, down⟩ :=
    exists_ternary_hull reg.lift unc' loc seed (by simp [B])
  have smalltype : Ordinal.type (α := A) LT.lt < Ordinal.lift.{1} b.val := by
    rw [bval,Cardinal.lift_ord,Cardinal.lt_ord,Ordinal.card_type]
    exact small
  obtain ⟨d',db,e⟩ := Ordinal.lt_lift_iff.mp smalltype
  let d : Pt κ := ⟨d',db.trans b.prop⟩
  have etype : Ordinal.type (α := A) LT.lt = Ordinal.type (α := Set.Iio d) LT.lt :=
    e.symm.trans (segment_type d).symm
  let φ : A ≃o Set.Iio d := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp etype).some
  have hb : b ∈ A := bin (by simp [B])
  let a : Pt κ := (φ ⟨b,hb⟩).val
  have ab : a < b := (φ ⟨b,hb⟩).prop.trans db
  have pin : (φ ⟨b,hb⟩).val = a := rfl
  have qA : q ∈ A := bin (by simp [B])
  have qfix := collapse_fixed φ qA (fun x xq => bin (Or.inl (Or.inl xq)))
  have qa : q < a := by
    have lt := φ.strictMono (show (⟨q,qA⟩ : A) < ⟨b,hb⟩ from qb)
    change (φ ⟨q,qA⟩).val < a at lt
    rwa [qfix] at lt
  have pre (x : Pt κ) (xa : x < a) : ∃ hx : x ∈ A, (φ ⟨x,hx⟩).val = x := by
    let z := φ.symm ⟨x,xa.trans (φ ⟨b,hb⟩).prop⟩
    have eq : (φ z).val = x := congrArg Subtype.val (φ.apply_symm_apply _)
    have zb : z.val < b := by
      have ht := φ.symm.strictMono
        (show (⟨x,xa.trans (φ ⟨b,hb⟩).prop⟩ : Set.Iio d) < φ ⟨b,hb⟩ from xa)
      rw [OrderIso.symm_apply_apply] at ht
      exact ht
    have zx : z.val = x := (collapse_fixed φ z.prop (down _ z.prop zb)).symm.trans eq
    have hx : x ∈ A := zx ▸ z.prop
    exact ⟨hx, (congrArg (fun w : A => (φ w).val) (Subtype.ext zx.symm)).trans eq⟩
  refine ⟨a,qa,ab,fun t bt => ?_⟩
  exact top_of_closed_samples clo ab bt db.le φ (sam t) pre ⟨hb,pin⟩

/-- A false later top for a fixed pair already occurs below the successor
of the middle's infinite cardinality. The hull fixes the pair and
retains an actual negative top; it does not just preserve true triples. -/
theorem bounded_countertop {κ : Ordinal.{0}} {a b t : Pt κ}
    (ab : a < b) (bt : b < t) (bad : ¬ RecursiveTriples.T a b t) :
    ∃ t' : Pt κ, b < t' ∧ t'.val < (Order.succ (max ℵ₀ b.val.card)).ord ∧
      ¬ RecursiveTriples.T a b t' := by
  classical
  let c := Order.succ (max ℵ₀ b.val.card)
  by_cases early : t.val < c.ord
  · exact ⟨t,bt,early,bad⟩
  have cκ : c.ord < κ := (le_of_not_gt early).trans_lt t.prop
  have baseC : b.val.card < c := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have reg : c.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have unc : ℵ₀ < c := (le_max_left _ _).trans_lt (Order.lt_succ _)
  let C := Cardinal.lift.{1} c
  have unc' : ℵ₀ < C := by
    have h : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} c :=
      Cardinal.lift_lt.mpr unc
    rwa [Cardinal.lift_aleph0] at h
  have loc (x : Pt κ) (xb : x < b) : #(Set.Iio x) < C := by
    rw [segment_size,show C = Cardinal.lift.{1} c from rfl,Cardinal.lift_lt]
    exact (Ordinal.card_le_card xb.le).trans_lt baseC
  let B : Set (Pt κ) := (Set.Iio b ∪ {b}) ∪ {t}
  have single (x : Pt κ) : #({x} : Set (Pt κ)) < C := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans unc'
  have prev : #(Set.Iio b) < C := by
    rw [segment_size,show C = Cardinal.lift.{1} c from rfl,Cardinal.lift_lt]
    exact baseC
  have seed : #B < C := (mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le
    ((mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le prev (single b))) (single t))
  obtain ⟨A,bin,small,clo,-,-⟩ :=
    exists_ternary_hull reg.lift unc' loc seed (by simp [B])
  have smalltype : Ordinal.type (α := A) LT.lt < Ordinal.lift.{1} c.ord := by
    rw [Cardinal.lift_ord, Cardinal.lt_ord,Ordinal.card_type]
    exact small
  obtain ⟨d',dc,e⟩ := Ordinal.lt_lift_iff.mp smalltype
  let d : Pt κ := ⟨d',dc.trans cκ⟩
  have etype : Ordinal.type (α := A) LT.lt = Ordinal.type (α := Set.Iio d) LT.lt :=
    e.symm.trans (segment_type d).symm
  let φ : A ≃o Set.Iio d := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp etype).some
  have ha : a ∈ A := bin (Or.inl (Or.inl ab))
  have hb : b ∈ A := bin (by simp [B])
  have ht : t ∈ A := bin (by simp [B])
  have fa := collapse_fixed φ ha (fun x xa => bin (Or.inl (Or.inl (xa.trans ab))))
  have fb := collapse_fixed φ hb (fun x xb => bin (Or.inl (Or.inl xb)))
  let t' : Pt κ := (φ ⟨t,ht⟩).val
  have lt := φ.strictMono (show (⟨b,hb⟩ : A) < ⟨t,ht⟩ from bt)
  change (φ ⟨b,hb⟩).val < t' at lt
  rw [fb] at lt
  refine ⟨t',lt,(φ ⟨t,ht⟩).prop.trans dc,?_⟩
  have agree (x y z : A) :
      RecursiveTriples.T x.val y.val z.val ↔
        RecursiveTriples.T (φ x).val (φ y).val (φ z).val :=
    (induced_canonical clo x y z).trans
      ((orderIso_agrees φ x y z).symm.trans (initial_agrees d _ _ _).symm)
  exact fun h => bad ((agree ⟨a,ha⟩ ⟨b,hb⟩ ⟨t,ht⟩).2 (by rwa [fa,fb]))

/-- One top at or above the successor-cardinal cutoff decides the
long-pair condition in any ambient ordinal carrier containing it. -/
theorem port_test_at_cardinal_cut {κ : Ordinal.{0}} {a b c : Pt κ}
    (ab : a < b) (large : (Order.succ (max ℵ₀ b.val.card)).ord ≤ c.val) :
    RecursiveTriples.T a b c ↔ ∀ t > b, RecursiveTriples.T a b t := by
  constructor
  · intro yes t bt
    by_contra no
    obtain ⟨w,bw,wc,falseW⟩ := bounded_countertop ab bt no
    exact falseW (RecursiveTriples.top_down yes bw (wc.trans_le large))
  · intro all
    apply all c
    exact ((Cardinal.lt_ord.mpr ((le_max_right _ _).trans_lt (Order.lt_succ _))).trans_le large)

/-- Every countable signed ternary diagram can be lowered below the successor
of the infinite cardinality of its protected parameters. The ordinal cut
need not be a regular cardinal; only the auxiliary successor bound is. -/
theorem countable_signed_diagram_below {κ : Ordinal.{0}} {q b : Pt κ} {ι : Type} [Countable ι]
    (cut : (Order.succ (max ℵ₀ q.val.card)).ord ≤ b.val) (g : ι → Pt κ) :
    ∃ h : ι → Pt κ, (∀ i, h i < b) ∧
      (∀ i, g i ≤ q → h i = g i) ∧
      (∀ i j, h i < h j ↔ g i < g j) ∧
      (∀ i j, h i = h j ↔ g i = g j) ∧
      (∀ i j k, RecursiveTriples.T (h i) (h j) (h k) ↔
        RecursiveTriples.T (g i) (g j) (g k)) := by
  classical
  let c := Order.succ (max ℵ₀ q.val.card)
  let C := Cardinal.lift.{1} c
  have reg : c.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have baseC : q.val.card < c := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have unc : ℵ₀ < c := (le_max_left _ _).trans_lt (Order.lt_succ _)
  have unc' : ℵ₀ < C := by
    have h : Cardinal.lift.{1} (ℵ₀ : Cardinal.{0}) < Cardinal.lift.{1} c :=
      Cardinal.lift_lt.mpr unc
    rwa [Cardinal.lift_aleph0] at h
  have loc (x : Pt κ) (xq : x < q) : #(Set.Iio x) < C := by
    rw [segment_size,show C = Cardinal.lift.{1} c from rfl,Cardinal.lift_lt]
    exact (Ordinal.card_le_card xq.le).trans_lt baseC
  let B : Set (Pt κ) := (Set.Iio q ∪ {q}) ∪ Set.range g
  have single : #({q} : Set (Pt κ)) < C := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans unc'
  have prev : #(Set.Iio q) < C := by
    rw [segment_size,show C = Cardinal.lift.{1} c from rfl,Cardinal.lift_lt]
    exact baseC
  have smallRange : #(Set.range g) < C := (mk_le_aleph0_iff.mpr (Set.countable_range g)).trans_lt unc'
  have seed : #B < C := (mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le
    ((mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le prev single)) smallRange)
  obtain ⟨A,bin,small,clo,-,-⟩ := exists_ternary_hull reg.lift unc' loc seed (by simp [B])
  have smalltype : Ordinal.type (α := A) LT.lt < Ordinal.lift.{1} c.ord := by
    rw [Cardinal.lift_ord, Cardinal.lt_ord,Ordinal.card_type]
    exact small
  obtain ⟨d',dc,e⟩ := Ordinal.lt_lift_iff.mp smalltype
  let d : Pt κ := ⟨d',(dc.trans_le cut).trans b.prop⟩
  have etype : Ordinal.type (α := A) LT.lt = Ordinal.type (α := Set.Iio d) LT.lt :=
    e.symm.trans (segment_type d).symm
  let φ : A ≃o Set.Iio d := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp etype).some
  let u (i : ι) : A := ⟨g i,bin (Or.inr (Set.mem_range_self i))⟩
  refine ⟨fun i => (φ (u i)).val,fun i => (φ (u i)).prop.trans (dc.trans_le cut),?_ ,?_ ,?_ ,?_⟩
  · intro i hi
    apply collapse_fixed φ (u i).prop
    exact fun x hx => bin (Or.inl (Or.inl (hx.trans_le hi)))
  · intro i j
    exact φ.lt_iff_lt
  · intro i j
    constructor
    · intro h
      exact congrArg Subtype.val (φ.injective (Subtype.ext h))
    · intro h
      exact congrArg (fun z : A => (φ z).val) (Subtype.ext h)
  · intro i j k
    exact (initial_agrees d _ _ _).trans
      ((orderIso_agrees φ (u i) (u j) (u k)).trans (induced_canonical clo _ _ _).symm)

private noncomputable def β (n : ℕ) : Ordinal.{0} := (ℵ_ ((n : Ordinal)+1)).ord
private noncomputable def κ : Ordinal.{0} := ⨆ n, β n

private theorem β_lt (n : ℕ) : β n < κ := by
  have h : β n < β (n+1) := by
    unfold β
    rw [Cardinal.ord_lt_ord]
    apply Cardinal.aleph.strictMono
    rw [show n+1 = n.succ from rfl, Nat.cast_succ]
    exact lt_add_one _
  exact h.trans_le (Ordinal.le_iSup β (n+1))

private theorem above (F : Finset (Pt κ)) : ∃ n : ℕ, ∀ x ∈ F, x.val < β n := by
  classical
  have nz : (0 : Ordinal.{0}) < κ := zero_le.trans_lt (β_lt 0)
  let G := insert 0 (F.image Subtype.val)
  have ne : G.Nonempty := ⟨0,by simp [G]⟩
  let m := G.max' ne
  have mlt : m < κ := by
    have h := Finset.max'_mem G ne
    rcases Finset.mem_insert.mp h with eq | hx
    · exact (show m = 0 from eq) ▸ nz
    · obtain ⟨x,_,eq⟩ := Finset.mem_image.mp hx
      exact (show x.val = m from eq) ▸ x.prop
  obtain ⟨n,nb⟩ := Ordinal.lt_iSup_iff.mp mlt
  exact ⟨n,fun x hx =>
    (Finset.le_max' G x.val (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x,hx,rfl⟩))).trans_lt nb⟩

/-- The regular cuts needed by the ZFC construction are supplied explicitly. -/
theorem canonical_supply :
    ∀ F : Finset (Pt κ),
      ∃ u v, (∀ x ∈ F, x < u) ∧ u < v ∧
        ∀ G : Finset (Pt κ), ∃ t, (∀ z ∈ G, z < t) ∧ RecursiveTriples.T u v t := by
  classical
  intro F
  obtain ⟨n,h⟩ := above F
  let b : Pt κ := ⟨β n,β_lt n⟩
  let q := (insert ⟨0,zero_le.trans_lt (β_lt 0)⟩ F).max' (by simp)
  have unc : ℵ₀ < ℵ_ ((n : Ordinal)+1) := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph.strictMono (zero_le.trans_lt (lt_add_one _))
  have qb : q < b := by
    have qm := Finset.max'_mem (insert ⟨0,zero_le.trans_lt (β_lt 0)⟩ F) (by simp)
    rcases Finset.mem_insert.mp qm with e | mem
    · rw [show q = _ from e]
      exact zero_le.trans_lt (Cardinal.ord_lt_ord.mpr unc)
    · exact h q mem
  obtain ⟨a,qa,ab,fact⟩ := long_pairs_at_regular (Cardinal.isRegular_aleph_add_one (n : Ordinal))
    unc (b := b) rfl qb
  refine ⟨a,b,fun x hx => (Finset.le_max' _ x (Finset.mem_insert_of_mem hx)).trans_lt qa,ab,?_⟩
  intro G
  obtain ⟨k,hk⟩ := above (insert b G)
  let t : Pt κ := ⟨β k,β_lt k⟩
  exact ⟨t,fun z hz => hk z (Finset.mem_insert_of_mem hz),fact t (hk b (by simp))⟩

/-- No cardinal beyond ZFC, no assumed hull, and no unformalized port supply.
This is the Clean certificate, not a full certificate with the two padded base facts. -/
theorem exists_zfc_clean_twoLeaf_cert :
    ∃ (O : Type 1) (ord : LinearOrder O), @WellFoundedLT O ord.toLT ∧
      ∃ (S : @CleanRows.Sys O ord) (θ : ℕ → O), @CleanRows.Cert O ord S Converse.twoLeaf θ := by
  obtain ⟨S,θ,cert⟩ := twoLeaf_of_canonical_supply canonical_supply
  exact ⟨World (Pt κ), inferInstance, ⟨world_wellFounded⟩, S, θ, cert⟩

end LogicUnity.CrossRepo.ReflectionCertificates.CleanTwoLeafZFC

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanTwoLeafZFC.long_pairs_at_regular
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanTwoLeafZFC.canonical_supply
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanTwoLeafZFC.exists_zfc_clean_twoLeaf_cert

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanTwoLeafZFC.countable_signed_diagram_below
