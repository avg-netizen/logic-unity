import LogicUnity.CrossRepo.ReflectionPortTrace
import LogicUnity.CrossRepo.G35Unary

/-! Canonical functions and the height of stationary unary witnesses.

* `sandwich` and `split_unbounded` locate the witnesses of a stationary split.
* `cutoff` is the least height deciding all incoming pairs at a pin.
* `stationary_chain` and `dominates_of_no_clique` reduce G35(a) to a comparison
  for this single function. `WeakBounding` is a sufficient hypothesis.
* `four_of_low_outgoing` needs only one low outgoing triple on a stationary set.

These implications do not prove the bounding hypothesis in ZFC.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Unary

open Cardinal Set Ordinal Condensation LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.RnKunenCoiterationFodor (IsStationary bounded pt_zero)

abbrev O := Ordinal.{0}

variable {θ : Cardinal.{0}}

private def Shut (f : ℕ → List O → Finset O) (B A : Set O) : Prop :=
  B ⊆ A ∧ ∀ i L, (∀ z ∈ L, z ∈ A) → ∀ z ∈ f i L, z ∈ A

private def hull (f : ℕ → List O → Finset O) (B : Set O) : Set O :=
  {z | ∀ A, Shut f B A → z ∈ A}

private theorem hull_shut (f : ℕ → List O → Finset O) (B : Set O) :
    Shut f B (hull f B) := by
  constructor
  · exact fun _ hz _ h => h.1 hz
  · exact fun i L low z hz A h => h.2 i L (fun x hx => low x hx A h) z hz

private theorem hull_mono (f : ℕ → List O → Finset O) {B D : Set O} (h : B ⊆ D) :
    hull f B ⊆ hull f D :=
  fun _ x A ha => x A ⟨h.trans ha.1, ha.2⟩

private def seed (g : O → O) (x : RegPoint θ) : Set O :=
  insert θ.ord (Iio x.val ∪ g '' Iio x.val)

private theorem seed_mono (g : O → O) {x y : RegPoint θ} (xy : x ≤ y) :
    seed g x ⊆ seed g y :=
  insert_subset_insert (union_subset_union (Iio_subset_Iio xy) (image_mono (Iio_subset_Iio xy)))

private theorem small (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (f : ℕ → List O → Finset O) (g : O → O) (x : RegPoint θ) :
    #(hull f (seed g x)) < Cardinal.lift.{1} θ := by
  have unc' : ℵ₀ < Cardinal.lift.{1} θ := by simpa using unc
  have loc (z : O) (hz : z < θ.ord) : #(Iio z) < Cardinal.lift.{1} θ := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp hz
  have ht := loc _ x.prop
  have hB : #(seed g x) < Cardinal.lift.{1} θ := by
    rw [seed, ← Set.singleton_union]
    exact (mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le
      (by rw [Cardinal.mk_singleton]; exact one_lt_aleph0.trans unc')
      ((mk_union_le _ _).trans_lt (add_lt_of_lt unc'.le ht ((mk_image_le).trans_lt ht))))
  obtain ⟨A,sub,sm,cl,_⟩ :=
    ReflectionSmallHull.exists_small_hull (fun i : ULift.{1} ℕ => f i.down)
      reg.lift unc' (by simp) loc hB
  exact (mk_le_mk_of_subset (show hull f (seed g x) ⊆ A from
    fun z hz => hz A ⟨sub,fun i => cl ⟨i⟩⟩)).trans_lt sm

/-- For club many x, a small exact hull contains the large pin and
the prescribed image of the strict initial segment, and cuts θ exactly at x. -/
theorem trace_club (reg : θ.IsRegular) (unc : ℵ₀ < θ) (g : O → O) :
    ∃ C : Set (RegPoint θ), IsClub C ∧ ∀ x ∈ C, ∃ A : Set O,
      Closed A ∧ #(A) < Cardinal.lift.{1} θ ∧ θ.ord ∈ A ∧ g '' Iio x.val ⊆ A ∧
      (∀ z < θ.ord, z ∈ A ↔ z < x.val) ∧
      ∀ F K : Finset O, K ⊆ F → (∀ z ∈ K, z ∈ A) →
        ∃ h : O → O, (∀ z ∈ F, h z ∈ A) ∧ (∀ z ∈ F, ∀ w ∈ F, z < w → h z < h w) ∧
          (∀ z ∈ K, h z = z) ∧
          ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, T i j k → T (h i) (h j) (h k) := by
  classical
  obtain ⟨f,hf⟩ := countable_ternary_operations (Ω := O)
  let H (x : RegPoint θ) := hull f (seed g x)
  have hm : Monotone H := fun _ _ h => hull_mono f (seed_mono g h)
  have cut (x : RegPoint θ) : ∃ b : RegPoint θ, ∀ z : RegPoint θ, z.val ∈ H x → z < b := by
    let J := H x ∩ Iio θ.ord
    have sm : #J < Cardinal.lift.{1} θ :=
      (mk_le_mk_of_subset inter_subset_left).trans_lt (small reg unc f g x)
    obtain ⟨b,h⟩ := bounded reg (fun i : J => (⟨i.val,i.prop.2⟩ : RegPoint θ)) sm
    exact ⟨b,fun z hz => h ⟨z.val,hz,z.prop⟩⟩
  choose b hb using cut
  let M := clubNormal reg unc (univ_stationary unc)
  have dg := M.diag (fun x => Ioi (max (b x) (regSucc unc x))) (fun x => M.tail _)
  have big := M.F.inter_mem dg (M.tail (pt_zero unc))
  obtain ⟨C,cc,hC⟩ := ((mem_clubOn (hθ := reg) (hω := unc)).mp big)
  refine ⟨C,cc,?_⟩
  intro x hx
  obtain ⟨hx1,hx2⟩ := hC ⟨mem_univ x,hx⟩
  let A : Set O := {z | ∃ t < x, z ∈ H t}
  have sub : A ⊆ H x := by
    rintro z ⟨t,tx,hz⟩
    exact hm tx.le hz
  have finite (L : List O) (low : ∀ z ∈ L, z ∈ A) :
      ∃ t < x, ∀ z ∈ L, z ∈ H t := by
    induction L with
    | nil => exact ⟨_,hx2,by simp⟩
    | cons a l ih =>
      obtain ⟨t,tx,at'⟩ := low a (by simp)
      obtain ⟨s,sx,ls⟩ := ih fun z hz => low z (List.mem_cons_of_mem _ hz)
      refine ⟨max t s,max_lt tx sx,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|zl
      · exact hm (le_max_left _ _) at'
      exact hm (le_max_right _ _) (ls _ zl)
  have pin : θ.ord ∈ A := ⟨_,hx2,(hull_shut f _).1 (mem_insert _ _)⟩
  obtain ⟨cl,sa⟩ := hf A ⟨_,pin⟩ (by
    intro i L low z hz
    obtain ⟨t,tx,lo⟩ := finite L low
    exact ⟨t,tx,(hull_shut f _).2 i L lo z hz⟩)
  have limit (z : O) (zx : z < x.val) : ∃ t < x, z < t.val := by
    let u : RegPoint θ := ⟨z,zx.trans x.prop⟩
    exact ⟨regSucc unc u,(le_max_right _ _).trans_lt (hx1 u zx),point_lt_succ unc u⟩
  refine ⟨A,cl,(mk_le_mk_of_subset sub).trans_lt (small reg unc f g x),pin,?_,?_,sa⟩
  · rintro _ ⟨z,zx,rfl⟩
    obtain ⟨t,tx,zt⟩ := limit _ zx
    exact ⟨t,tx,(hull_shut f _).1 (Or.inr (Or.inr ⟨z,zt,rfl⟩))⟩
  · intro z zθ
    constructor
    · rintro ⟨t,tx,hz⟩
      exact (hb t ⟨z,zθ⟩ hz).trans ((le_max_left _ _).trans_lt (hx1 t tx))
    · intro zx
      obtain ⟨t,tx,zt⟩ := limit z zx
      exact ⟨t,tx,(hull_shut f _).1 (Or.inr (Or.inl zt))⟩

/-- The canonical height associated to g is the order type of its image
on the initial segment. The lift keeps the comparison in the same universe. -/
def Below (r : Code) (p : List (RegPoint θ)) (g : O → O) (x : RegPoint θ) : Prop :=
  ∃ v : Fin r.1 → RegPoint θ, StrictMono v ∧ v r.2.1 = x ∧
    (∀ i, r.2.2.1 i = true → p[i.val]? = some (v i)) ∧
    (∀ i j k, r.2.2.2 (i,j,k) = true → T (v i) (v j) (v k)) ∧
    ∀ i, Ordinal.lift.{1} (v i).val < typeLT (g '' Iio x.val)

private theorem fixed {A : Set O} {d : O} (φ : A ≃o Iio d)
    {x : O} (hx : x ∈ A) (down : ∀ y < x, y ∈ A) :
    (φ ⟨x,hx⟩).val = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases lt_trichotomy (φ ⟨x,hx⟩).val x with h|h|h
    · have hh := φ.strictMono (show (⟨_,down _ h⟩ : A) < ⟨x,hx⟩ from h)
      exact ((ih _ h (down _ h) (fun z hz => down z (hz.trans h))).not_lt hh).elim
    · exact h
    · let u : Iio d := ⟨x,h.trans (φ ⟨x,hx⟩).prop⟩
      have lt : (φ.symm u).val < x :=
        show φ.symm u < ⟨x,hx⟩ from φ.symm_apply_lt.mpr h
      exact (ih _ lt (φ.symm u).prop (fun z hz => down z (hz.trans lt))).symm.trans
        (congrArg Subtype.val (φ.apply_symm_apply u)) |>.not_lt lt |>.elim

private theorem collapse_pin {A : Set O} {d b x : O} (φ : A ≃o Iio d)
    (xb : x < b) (pin : b ∈ A) (tr : ∀ z < b, z ∈ A ↔ z < x) :
    (φ ⟨b,pin⟩).val = x := by
  have fx (z) (hz : z ∈ A) (zb : z < b) : (φ ⟨z,hz⟩).val = z :=
    fixed φ hz fun w wz => (tr w (wz.trans zb)).2 (wz.trans ((tr z zb).1 hz))
  rcases lt_trichotomy (φ ⟨b,pin⟩).val x with h|h|h
  · have l := h.trans xb
    have hz := (tr _ l).2 h
    exact ((fx _ hz l).not_lt (φ.strictMono (show (⟨_,hz⟩ : A) < ⟨b,pin⟩ from l))).elim
  · exact h
  · let u : Iio d := ⟨x,h.trans (φ ⟨b,pin⟩).prop⟩
    have lt : (φ.symm u).val < b :=
      show φ.symm u < ⟨b,pin⟩ from φ.symm_apply_lt.mpr h
    have eq : (φ.symm u).val = x := (fx _ (φ.symm u).prop lt).symm.trans
      (congrArg Subtype.val (φ.apply_symm_apply u))
    exact (eq.not_lt ((tr _ lt).1 (φ.symm u).prop)).elim

private theorem collapse_exists {A : Set O} (sm : #A < Cardinal.lift.{1} θ) :
    ∃ d < θ.ord, Nonempty (A ≃o Iio d) := by
  have ht : typeLT A < Ordinal.lift.{1} θ.ord := by
    rw [Cardinal.lift_ord,Cardinal.lt_ord,Ordinal.card_type]
    exact sm
  obtain ⟨d,db,eq⟩ := Ordinal.lt_lift_iff.mp ht
  exact ⟨d,db,⟨OrderIso.ofRelIsoLT (Ordinal.type_eq.mp
    (eq.symm.trans (Ordinal.type_lt_Iio d).symm)).some⟩⟩

private theorem agrees {A : Set O} {d : O} (φ : A ≃o Iio d) (cl : Closed A)
    (i j k : A) :
    T i.val j.val k.val ↔ T (φ i).val (φ j).val (φ k).val :=
  (induced_canonical cl i j k).trans
    ((orderIso_agrees φ i j k).symm.trans (initial_agrees d _ _ _).symm)

private theorem params_club (reg : θ.IsRegular) (unc : ℵ₀ < θ) (p : List (RegPoint θ)) :
    ∃ D : Set (RegPoint θ), IsClub D ∧ ∀ x ∈ D, ∀ z ∈ p, z < x := by
  let M := clubNormal reg unc (univ_stationary unc)
  have big : {x | ∀ z ∈ p, z < x} ∈ M.F := by
    induction p with
    | nil => simp
    | cons a p ih =>
      refine Filter.mem_of_superset (M.F.inter_mem (M.tail a) ih) ?_
      intro x hx z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hx.1
      exact hx.2 _ hz
  obtain ⟨C,cc,h⟩ := (mem_clubOn (hθ := reg) (hω := unc)).mp big
  exact ⟨C,cc,fun x hx => h ⟨mem_univ x,hx⟩⟩

open LogicUnity.CrossRepo.RnKunenCoiterationFodor (isClub_inter)

/-- On a club, bounded truth at a small pin implies truth at the cardinal,
which in turn implies unrestricted truth at the small pin. -/
theorem sandwich (reg : θ.IsRegular) (unc : ℵ₀ < θ) (g : O → O)
    (r : Code) (p : List (RegPoint θ)) :
    ∃ C : Set (RegPoint θ), IsClub C ∧ ∀ x ∈ C,
      (Below r p g x → Holds r (p.map Subtype.val) θ.ord) ∧
      (Holds r (p.map Subtype.val) θ.ord → Holds r p x) := by
  classical
  obtain ⟨C,hC,mk⟩ := trace_club reg unc g
  obtain ⟨D,hD,pp⟩ := params_club reg unc p
  refine ⟨C ∩ D,isClub_inter reg unc hC hD,?_⟩
  rintro x ⟨hx,xd⟩
  obtain ⟨A,cl,sm,pin,im,tr,sample⟩ := mk x hx
  obtain ⟨d,db,⟨φ⟩⟩ := collapse_exists sm
  have pb := collapse_pin φ x.prop pin tr
  have fx (z : RegPoint θ) (hz : z ∈ p) :
      ∃ e : z.val ∈ A, (φ ⟨z.val,e⟩).val = z.val := by
    have zx : z.val < x.val := pp x xd z hz
    exact ⟨(tr _ z.prop).2 zx, fixed φ _ fun w wz =>
      (tr _ (wz.trans z.prop)).2 (wz.trans zx)⟩
  constructor
  · rintro ⟨v,m,hit,pars,facts,low⟩
    have vd (i) : (v i).val < d := by
      apply Ordinal.lift_lt.{1}.mp
      have eq : typeLT A = Ordinal.lift.{1} d :=
        φ.ordinalType_congr.trans (Ordinal.type_lt_Iio d)
      exact (low i).trans_le ((Ordinal.type_mono im).trans_eq eq)
    let w (i) := φ.symm ⟨_,vd i⟩
    have back (i) : (φ (w i)).val = (v i).val :=
      congrArg Subtype.val (φ.apply_symm_apply _)
    refine ⟨fun i => (w i).val,?_,?_,?_,?_⟩
    · intro i j ij
      exact φ.symm.strictMono (show (⟨_,vd i⟩ : Iio d) < ⟨_,vd j⟩ from m ij)
    · refine congrArg Subtype.val (φ.injective (show φ (w r.2.1) = φ ⟨θ.ord,pin⟩ from ?_))
      exact Subtype.ext ((back _).trans ((congrArg Subtype.val hit).trans pb.symm))
    · intro i hi
      obtain ⟨h,e⟩ := fx (v i) (List.mem_of_getElem? (pars i hi))
      have eq : w i = ⟨(v i).val,h⟩ := φ.injective (Subtype.ext ((back i).trans e.symm))
      rw [List.getElem?_map,pars i hi]
      exact congrArg some (congrArg Subtype.val eq.symm)
    · intro i j k h
      apply (agrees φ cl (w i) (w j) (w k)).2
      rw [back,back,back]
      exact (initial_agrees _ _ _ _).2 (facts i j k h)
  · rintro ⟨v,m,hit,pars,facts⟩
    let F := Finset.univ.image v
    let K := F.filter (· ∈ A)
    have vm (i) : v i ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨h,lo,inc,fix,keep⟩ := sample F K (Finset.filter_subset _ _)
      (fun z hz => (Finset.mem_filter.mp hz).2)
    let w (i) : A := ⟨h (v i),lo _ (vm i)⟩
    let y (i) : RegPoint θ := ⟨(φ (w i)).val,(φ (w i)).prop.trans db⟩
    have same (i) (hi : v i ∈ A) : w i = ⟨_,hi⟩ :=
      Subtype.ext (fix _ (Finset.mem_filter.mpr ⟨vm _,hi⟩))
    refine ⟨y,?_,?_,?_,?_⟩
    · intro i j ij
      exact φ.strictMono (show w i < w j from inc _ (vm _) _ (vm _) (m ij))
    · have eq : w r.2.1 = ⟨θ.ord,pin⟩ := Subtype.ext
        ((fix _ (Finset.mem_filter.mpr ⟨vm _,hit.symm ▸ pin⟩)).trans hit)
      apply Subtype.ext
      change (φ (w _)).val = _
      rw [eq,pb]
    · intro i hi
      have hp := pars i hi
      rw [List.getElem?_map] at hp
      cases e : p[i.val]? with
      | none => simp [e] at hp
      | some z =>
        have ez : z.val = v i := by simpa [e] using hp
        obtain ⟨hz,hφ⟩ := fx z (List.mem_of_getElem? e)
        have eq : w i = ⟨z.val,hz⟩ := (same i (ez ▸ hz)).trans (Subtype.ext ez.symm)
        refine congrArg some (Subtype.ext ?_)
        change z.val = (φ (w i)).val
        rw [eq,hφ]
    · intro i j k hT
      exact (initial_agrees θ.ord (y i) (y j) (y k)).1 ((agrees φ cl (w i) (w j) (w k)).1
        (keep _ (vm i) _ (vm j) _ (vm k) (facts i j k hT)))

/-- A stationary split can never have its positive side witnessed
stationarily often below a single canonical function. -/
theorem split_unbounded (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    {r : Code} {p : List (RegPoint θ)} {Z : Set (RegPoint θ)}
    (negative : IsStationary (Z ∩ (locus r p)ᶜ)) (g : O → O) :
    ∃ C : Set (RegPoint θ), IsClub C ∧ ∀ x ∈ C, ¬ Below r p g x := by
  obtain ⟨C,hC,atC⟩ := sandwich reg unc g r p
  obtain ⟨z,⟨_,hz⟩,zc⟩ := negative _ hC
  exact ⟨C,hC,fun x hx w => hz ((atC z zc).2 ((atC x hx).1 w))⟩

/-- A point that can refute all false incoming pairs below a given height. -/
def Deciding (x d : RegPoint θ) : Prop :=
  ∀ a < x, (∀ z, x < z → z < d → T a x z) → LongPair a x

theorem deciding_exists (reg : θ.IsRegular) (x : RegPoint θ) : ∃ d, Deciding x d := by
  classical
  let a : Iio x.val → RegPoint θ := fun i => ⟨i.val,(show i.val < x.val from i.prop).trans x.prop⟩
  have test (i : Iio x.val) : ∃ z, (x < z → T (a i) x z) → LongPair (a i) x := by
    by_cases yes : LongPair (a i) x
    · exact ⟨x,fun _ => yes⟩
    have n : ¬ (∀ z, x < z → T (a i) x z) := fun h => yes ⟨i.prop,h⟩
    push Not at n
    obtain ⟨z,hz,no⟩ := n
    exact ⟨z,fun h => (no (h hz)).elim⟩
  choose f ok using test
  obtain ⟨d,hd⟩ := bounded reg f (by
    rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_lt]
    exact Cardinal.lt_ord.mp x.prop)
  refine ⟨d,fun b bx h => ?_⟩
  let i : Iio x.val := ⟨b.val,bx⟩
  exact ok i (fun l => h _ l (hd i))

/-- The least strict upper cutoff for first failing roofs of pairs ending at x.
A pair which never fails makes no demand on this cutoff. -/
noncomputable def cutoff (reg : θ.IsRegular) (x : RegPoint θ) : RegPoint θ :=
  wellFounded_lt.min _ (show {d | Deciding x d}.Nonempty from deciding_exists reg x)

theorem cutoff_decides (reg : θ.IsRegular) (x : RegPoint θ) : Deciding x (cutoff reg x) :=
  wellFounded_lt.prop_min (show {d | Deciding x d}.Nonempty from deciding_exists reg x)

def Beats (reg : θ.IsRegular) (g : O → O) : Set (RegPoint θ) :=
  {x | Ordinal.lift.{1} (cutoff reg x).val < typeLT (g '' Iio x.val)}

/-- Club many pairs agree through every prescribed canonical height.
The club can depend on the height function. -/
theorem club_initial_edges (reg : θ.IsRegular) (unc : ℵ₀ < θ) (g : O → O) :
    ∃ C : Set (RegPoint θ), IsClub C ∧ ∀ x ∈ C,
      LongPair x.val θ.ord ∧ (∀ a : RegPoint θ, a < x →
        LongPair a.val θ.ord → ∀ z : RegPoint θ, x < z →
          Ordinal.lift.{1} z.val < typeLT (g '' Iio x.val) → T a x z) := by
  obtain ⟨C,hC,mk⟩ := trace_club reg unc g
  refine ⟨C,hC,?_⟩
  intro x hx
  obtain ⟨A,cl,sm,pin,im,tr,sample⟩ := mk x hx
  obtain ⟨d,db,⟨φ⟩⟩ := collapse_exists sm
  have pb := collapse_pin φ x.prop pin tr
  have fx (z : O) (zx : z < x.val) :
      ∃ e : z ∈ A, (φ ⟨z,e⟩).val = z :=
    ⟨(tr _ (zx.trans x.prop)).2 zx, fixed φ _ fun w wz =>
      (tr _ (wz.trans (zx.trans x.prop))).2 (wz.trans zx)⟩
  refine ⟨⟨x.prop,fun c bc => top_of_closed_samples cl x.prop bc db.le φ
    (fun F K _ => sample F K) fx ⟨pin,pb⟩⟩,?_⟩
  intro a ax port z xz win
  have cd : z.val < d := by
    have eq : typeLT A = Ordinal.lift.{1} d := φ.ordinalType_congr.trans (Ordinal.type_lt_Iio d)
    exact Ordinal.lift_lt.mp (lt_of_lt_of_le win ((Ordinal.type_mono im).trans_eq eq))
  obtain ⟨ha,fa⟩ := fx _ ax
  let u : Iio d := ⟨z.val,cd⟩
  have l : θ.ord < (φ.symm u).val := by
    change (⟨θ.ord,pin⟩ : A) < φ.symm u
    exact φ.lt_symm_apply.mpr (show (φ ⟨_,pin⟩).val < z.val from pb.trans_lt xz)
  have edge := (agrees φ cl ⟨_,ha⟩ ⟨_,pin⟩ (φ.symm u)).mp (port.2 _ l)
  rw [fa,pb,φ.apply_symm_apply] at edge
  exact (initial_agrees θ.ord a x z).mp edge

/-- Passing the cutoff makes all these edges global in the smaller carrier. -/
theorem club_transfer (reg : θ.IsRegular) (unc : ℵ₀ < θ) (g : O → O) :
    ∃ C : Set (RegPoint θ), IsClub C ∧ ∀ x ∈ C,
      LongPair x.val θ.ord ∧ (x ∈ Beats reg g → ∀ a : RegPoint θ, a < x →
        LongPair a.val θ.ord → LongPair a x) := by
  obtain ⟨C,cc,h⟩ := club_initial_edges reg unc g
  refine ⟨C,cc,fun x hx => ⟨(h x hx).1,?_⟩⟩
  intro win a ax port
  exact cutoff_decides reg x a ax fun z xz zd =>
    (h x hx).2 a ax port z xz ((Ordinal.lift_lt.mpr zd).trans win)

open LogicUnity.CrossRepo.RnKunenCoiterationFodor (isStationary_inter_club)

/-- One canonical comparison for one specified function gives a
stationary set of pairwise global edges, hence the infinite clique. -/
theorem stationary_chain (reg : θ.IsRegular) (unc : ℵ₀ < θ) {g : O → O}
    (win : IsStationary (Beats reg g)) :
    ∃ S : Set (RegPoint θ), IsStationary S ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → LongPair a b := by
  obtain ⟨C,cc,hC⟩ := club_transfer reg unc g
  exact ⟨_,isStationary_inter_club reg unc win cc,fun a ha b hb ab =>
    (hC b hb.2).2 hb.1 _ ab (hC a ha.2).1⟩

theorem clique_of_beats (reg : θ.IsRegular) (unc : ℵ₀ < θ) {g : O → O}
    (win : IsStationary (Beats reg g)) :
    ∃ X : ℕ → RegPoint θ, StrictMono X ∧
      ∀ i j k, i < j → j < k → T (X i) (X j) (X k) := by
  obtain ⟨S,st,edges⟩ := stationary_chain reg unc win
  have nx (a : RegPoint θ) : ∃ b ∈ S, a < b := st _ (isClub_tail unc a)
  let X : ℕ → RegPoint θ := fun k => Nat.rec (nx (pt_zero unc)).choose (fun _ a => (nx a).choose) k
  have mem (i) : X i ∈ S := by
    cases i with
    | zero => exact (nx _).choose_spec.1
    | succ i => exact (nx (X i)).choose_spec.1
  have inc : StrictMono X := strictMono_nat_of_lt_succ fun i => (nx (X i)).choose_spec.2
  exact ⟨X,inc,fun i j _ ij jk => (edges _ (mem i) _ (mem j) (inc ij)).2 _ (inc jk)⟩

/-- In the absence of a clique, the least decision cutoff dominates every
canonical function modulo club, uniformly at every regular uncountable θ. -/
theorem dominates_of_no_clique (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (no : ¬ ∃ X : ℕ → RegPoint θ, StrictMono X ∧
      ∀ i j k, i < j → j < k → T (X i) (X j) (X k)) (g : O → O) :
    ∃ C : Set (RegPoint θ), IsClub C ∧ ∀ x ∈ C,
      typeLT (g '' Iio x.val) ≤ Ordinal.lift.{1} (cutoff reg x).val := by
  have bad : ¬ IsStationary (Beats reg g) := fun h => no (clique_of_beats reg unc h)
  unfold IsStationary at bad
  push Not at bad
  obtain ⟨C,hC,e⟩ := bad
  exact ⟨C,hC,fun x hx => le_of_not_gt fun l =>
    (show (Beats reg g ∩ C).Nonempty from ⟨x,l,hx⟩).ne_empty e⟩

/-- Bounding just the top of a single outgoing triple on a stationary
set suffices for four points. No parameters or lower diagrams are needed. -/
theorem four_of_low_outgoing (reg : θ.IsRegular) (unc : ℵ₀ < θ) (g : O → O)
    (st : IsStationary {x : RegPoint θ | ∃ b c : RegPoint θ, T x b c ∧
      Ordinal.lift.{1} c.val < typeLT (g '' Iio x.val)}) :
    ∃ a x b c : RegPoint θ, T a x b ∧ T a x c ∧ T a b c ∧ T x b c := by
  obtain ⟨C,cc,h⟩ := club_initial_edges reg unc g
  obtain ⟨a,ha⟩ := cc.2 (pt_zero unc)
  obtain ⟨x,⟨b,c,t,low⟩,hx,ax⟩ := st _ (isClub_inter reg unc cc (isClub_tail unc a))
  have e := (unfold_T ..).mp t
  exact ⟨a,x,b,c,four_clique_iff.mpr
    ⟨(h x hx).2 a ax (h a ha.1).1 c (e.1.trans e.2.1) low,t⟩⟩

/-- Under failure of the four-point test, on a club the first outgoing
triple exists but each of its possible roofs is at least the given
canonical height. The club depends on g. -/
theorem outgoing_lower_of_no_four (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (no : ¬ ∃ a x b c : RegPoint θ, T a x b ∧ T a x c ∧ T a b c ∧ T x b c)
    (g : O → O) :
    ∃ C : Set (RegPoint θ), IsClub C ∧ ∀ x ∈ C, (∃ b c, T x b c) ∧
      ∀ b c, T x b c → typeLT (g '' Iio x.val) ≤ Ordinal.lift.{1} c.val := by
  have bad : ¬ IsStationary {x : RegPoint θ | ∃ b c : RegPoint θ, T x b c ∧
      Ordinal.lift.{1} c.val < typeLT (g '' Iio x.val)} :=
    fun st => no (four_of_low_outgoing reg unc g st)
  unfold IsStationary at bad
  push Not at bad
  obtain ⟨C,hC,e⟩ := bad
  refine ⟨C ∩ {x | Rich x},isClub_inter reg unc hC (rich_club reg unc),?_⟩
  rintro x ⟨xc,xr⟩
  constructor
  · obtain ⟨b,xb,hb⟩ := sampled_cofinal reg unc x
    obtain ⟨c,bc,s⟩ := succ_point unc b
    exact ⟨b,c,boundary_mark_of_portInitial (ProfileInitial.port xr) hb.stable xb bc s⟩
  · intro b c t
    by_contra! lt
    have mem : x ∈ {y : RegPoint θ | ∃ b c : RegPoint θ, T y b c ∧
        Ordinal.lift.{1} c.val < typeLT (g '' Iio y.val)} ∩ C := ⟨⟨b,c,t,lt⟩,xc⟩
    rw [e] at mem
    exact mem

/-- Weak Chang in the canonical-function form used here. The usual version
using enumerations of ordinals implies this statement by extending the
enumeration off the domain. -/
def WeakBounding (θ : Cardinal.{0}) : Prop :=
  ∀ f : RegPoint θ → RegPoint θ, ∃ g : O → O, IsStationary
    {x : RegPoint θ | Ordinal.lift.{1} (f x).val < typeLT (g '' Iio x.val)}

theorem ordinal_clique_of_weakBounding (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (h : WeakBounding θ) :
    ∃ X : ℕ → O, StrictMono X ∧ (∀ i, X i < θ.ord) ∧
      ∀ i j k, i < j → j < k → T (X i) (X j) (X k) := by
  obtain ⟨g,hg⟩ := h (cutoff reg)
  obtain ⟨X,inc,tri⟩ := clique_of_beats reg unc (g := g) hg
  exact ⟨fun i => (X i).val,fun _ _ ij => inc ij,fun i => (X i).prop,
    fun i j k ij jk => (initial_agrees θ.ord _ _ _).mpr (tri i j k ij jk)⟩

theorem full_base_of_weakBounding (reg : θ.IsRegular) (unc : ℵ₀ < θ)
    (h : WeakBounding θ) :
    ∃ a : O, ∃ S : Sys (PortConstruction.World (Set.Iio a)),
      ∃ t, Cert S LogicUnity.TrackA.Raw.base t := by
  obtain ⟨_,inc,_,tri⟩ := ordinal_clique_of_weakBounding reg unc h
  exact PortTrace.ordinal_base_of_triangle_sequence inc tri

#print axioms trace_club
#print axioms sandwich
#print axioms split_unbounded
#print axioms cutoff_decides
#print axioms club_initial_edges
#print axioms club_transfer
#print axioms stationary_chain
#print axioms clique_of_beats
#print axioms dominates_of_no_clique
#print axioms four_of_low_outgoing
#print axioms outgoing_lower_of_no_four
#print axioms ordinal_clique_of_weakBounding
#print axioms full_base_of_weakBounding

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Unary
