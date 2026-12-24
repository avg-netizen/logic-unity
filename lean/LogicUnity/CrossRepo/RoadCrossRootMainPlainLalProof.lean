import LogicUnity.CrossRepo.RoadCrossRootMainPlainLal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLalNormal
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLalBoth
import LogicUnity.CrossRepo.RoadCrossRootMainPlainAleProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlain

/-!
# The statements of `RoadCrossRootMainPlainLal` are theorems

`limit_condensation`, `limit_condensation_same`, `limit_condensation_normal`, `limit_kappa_moves`, `limit_iterations_exist`, `limit_two_kappas`. The library theorems are in `CoitLalCond`, `CoitLalNormal` and `CoitLalBoth`.
`condensation_of_limit`: the statement `Condensation` of `PlainMore`, which has the condition ω^δ = δ, is a special case.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto NormalAt Fm ZV)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Stg (Sub1 mos mem_mos imgV)
open MainCoitPart.Low (Wit Cnd)
open MainCoitPart.Dir.Ale.Stages (WfI)

set_option autoImplicit false

universe u

/-! ### Parts of a level -/

/-- Truth in the level, for a bounded formula. -/
theorem sat_low {V : Set ZFSet.{u}} {δ : Ordinal.{u}} {n : ℕ} {ψ : Fm (n+1)} {φ : Fml (n+1)} (e : ∀ (S : Str.{u+1}) (x : Fin (n+1) → S.M), Sat S φ x ↔ ψ.Sat (lib S) x) (v : Fin n → (lev V δ).M)
    (z : (lev V δ).M) : Sat (lev V δ) φ (Fin.snoc v z) ↔ ψ.Sat (ZV V) (Fin.snoc (fun i => (v i).1) z.1 : Fin (n+1) → ZFSet.{u}) := by
  have t : MainCoitPart.Rel.Trans' (L V δ) := by rw [L_eq]; exact MainCoitPart.Rel.lev_transitive δ
  refine (e (lev V δ) _).trans ((MainCoitPart.Stg.trans_sat t ψ _).trans (iff_of_eq (congrArg _ (funext fun i => ?_))))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact (congrArg Subtype.val (Fin.snoc_last (α := fun _ => (lev V δ).M) z v)).trans (Fin.snoc_last (α := fun _ => ZFSet.{u}) z.1 fun i => (v i).1).symm
  · exact (congrArg Subtype.val (Fin.snoc_castSucc (α := fun _ => (lev V δ).M) z v i)).trans (Fin.snoc_castSucc (α := fun _ => ZFSet.{u}) z.1 (fun i => (v i).1) i).symm

/-- Witnesses in the sense of the library. -/
theorem wit_iff {V X : Set ZFSet.{u}} {δ : Ordinal.{u}} (sX : X ⊆ L V δ) {n : ℕ} {ψ : Fm (n+1)} {φ : Fml (n+1)} (e : ∀ (S : Str.{u+1}) (x : Fin (n+1) → S.M), Sat S φ x ↔ ψ.Sat (lib S) x) :
    HasWitnesses V δ X φ ↔ ∀ v : Fin n → ZFSet.{u}, (∀ i, v i ∈ X) → (∃ y ∈ Lev V δ, ψ.Sat (ZV V) (Fin.snoc v y : Fin (n+1) → ZFSet.{u})) → ∃ y ∈ X, ψ.Sat (ZV V) (Fin.snoc v y : Fin (n+1) → ZFSet.{u}) := by
  constructor
  · rintro h v hv ⟨y, hy, k⟩
    let v' : Fin n → (lev V δ).M := fun i => ⟨v i, sX (hv i)⟩
    obtain ⟨z, hz, k'⟩ := h v' hv ⟨⟨y, by rw [L_eq]; exact hy⟩, (sat_low e v' _).mpr k⟩
    exact ⟨z.1, hz, (sat_low e v' z).mp k'⟩
  · rintro h v hv ⟨y, k⟩
    obtain ⟨z, hz, k'⟩ := h (fun i => (v i).1) hv ⟨y.1, by rw [← L_eq]; exact y.2, (sat_low e v y).mp k⟩
    exact ⟨⟨z, sX hz⟩, hz, (sat_low e v ⟨z, sX hz⟩).mpr k'⟩

/-- Each bounded formula is one of the library. -/
theorem fm_of {n : ℕ} {φ : Fml n} (h : Bounded φ) : ∃ ψ : Fm n, ∀ (S : Str.{u+1}) (x : Fin n → S.M), Sat S φ x ↔ ψ.Sat (lib S) x := by
  induction h with
  | false => exact ⟨.bot, fun S x => Iff.rfl⟩
  | mem i j => exact ⟨.mem i j, fun S x => Iff.rfl⟩
  | eq i j => exact ⟨.eq i j, fun S x => Iff.rfl⟩
  | pred i => exact ⟨.big i, fun S x => Iff.rfl⟩
  | imp _ _ ih ih' =>
    obtain ⟨a, ha⟩ := ih; obtain ⟨b, hb⟩ := ih'
    exact ⟨.imp a b, fun S x => imp_congr (ha S x) (hb S x)⟩
  | all j _ ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨.all j a, fun S x => forall_congr' fun y => imp_congr ?_ (ha S _)⟩
    change S.E _ _ ↔ S.E _ _
    rw [Fin.snoc_last, Fin.snoc_castSucc]

theorem sub1_iff {V X : Set ZFSet.{u}} {δ : Ordinal.{u}} : (X ⊆ L V δ ∧ ∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → HasWitnesses V δ X φ) ↔ Sub1 V (Lev V δ) X := by
  constructor
  · rintro ⟨s, h⟩
    refine ⟨by rw [← L_eq]; exact s, fun n ψ => ?_⟩
    obtain ⟨φ, b, e⟩ := bd_of.{u+1} ψ
    exact (wit_iff s e).mp (h n φ b)
  · rintro ⟨s, h⟩
    have s : X ⊆ L V δ := by rw [L_eq]; exact s
    refine ⟨s, fun n φ b => ?_⟩
    obtain ⟨ψ, e⟩ := fm_of.{u} b
    exact (wit_iff s e).mpr (h n ψ)

/-- The collapse as an isomorphism. -/
theorem collapse_iso {V X : Set ZFSet.{u}} {δ d : Ordinal.{u}} (h : Cnd V X δ d) : ∃ i : (on X V).M → (lev (imgV V X) d).M, IsIso i ∧ ∀ x, (i x).1 = mos X x.1 := by
  let i : (on X V).M → (lev (imgV V X) d).M := fun x => ⟨mos X x.1, by rw [L_eq]; exact (h.lev _).mpr ⟨x.1, x.2, rfl⟩⟩
  refine ⟨i, ⟨⟨fun x y e => Subtype.ext (h.inj _ x.2 _ y.2 (congrArg Subtype.val e)), fun z => ?_⟩, fun x y => (h.mem _ x.2 _ y.2).symm, fun x => (h.big _ x.2).symm⟩, fun _ => rfl⟩
  obtain ⟨x, hx, e⟩ := (h.lev z.1).mp (by rw [← L_eq]; exact z.2)
  exact ⟨⟨x, hx⟩, Subtype.ext e⟩

theorem img_sub {V X : Set ZFSet.{u}} {δ d : Ordinal.{u}} (h : Cnd V X δ d) : imgV V X ⊆ L (imgV V X) d := by
  rintro _ ⟨x, hx, -, rfl⟩; rw [L_eq]; exact (h.lev _).mpr ⟨x, hx, rfl⟩

theorem limit_condensation : LimitCondensation.{u} := by
  classical
  obtain ⟨F, hF⟩ := MainCoitPart.Lal.condensation_all.{u}
  choose g b e using fun p : Σ n, Fm (n+1) => bd_of.{u+1} p.2
  refine ⟨F.map fun p => ⟨p.1, g p⟩, fun q hq => ?_, fun δ V X hδ sX w => ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hq; exact b p
  obtain ⟨d, h⟩ := hF V X δ hδ (by rw [← L_eq]; exact sX) fun p hp => (wit_iff sX (e p)).mp (w _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  obtain ⟨i, hi, ei⟩ := collapse_iso h
  exact ⟨d, h.le, h.limit, _, img_sub h, i, hi, fun Y s t x hx => (ei x).trans (MainCoitPart.Stg.mos_fix (fun a ha z hz => t a ha z hz) s _ hx)⟩

theorem limit_condensation_same : LimitCondensationSame.{u} := by
  intro κ δ V X hδ κδ hV sX hκ wit
  have w := sub1_iff.mp ⟨sX, wit⟩
  obtain ⟨F, hF⟩ := MainCoitPart.Lal.condensation_all.{u}
  obtain ⟨d, h⟩ := hF V X δ hδ w.1 (MainCoitPart.Low.wit_sub1 w F)
  have low : ∀ a < κ, a.toZFSet ∈ X := fun a ha => hκ a ha.le
  have fix {x : ZFSet.{u}} (hx : x ∈ X) (k : x ⊆ κ.toZFSet) : mos X x = x := MainCoitPart.Low.fix_low hV low hx k
  obtain ⟨ag, lv⟩ := MainCoitPart.Low.same_measure h w.1 hV low (MainCoitPart.Low.wit_sub1 w _) (hκ κ le_rfl)
  have κd : κ < d := (MainCoitPart.Rel.ord_mem (V := imgV V X) _ _).mp ((h.lev _).mpr ⟨_, hκ κ le_rfl, fix (hκ κ le_rfl) fun _ k => k⟩)
  obtain ⟨i, hi, ei⟩ := collapse_iso h
  have el : L (imgV V X) d = L V d := by rw [L_eq, L_eq]; exact lv d le_rfl
  let r : (lev (imgV V X) d).M → (lev V d).M := fun x => ⟨x.1, (Set.ext_iff.mp el x.1).mp x.2⟩
  have hr : IsIso r := ⟨⟨fun x y e => Subtype.ext (congrArg (fun z : (lev V d).M => z.1) e : (r x).1 = (r y).1), fun x => ⟨⟨x.1, (Set.ext_iff.mp el x.1).mpr x.2⟩, rfl⟩⟩, fun _ _ => Iff.rfl, fun x => ag x.1 (by rw [← L_eq]; exact x.2)⟩
  exact ⟨d, h.le, κd, h.limit, fun x => r (i x), hi.trans hr, fun x k => (ei x).trans (fix x.2 k), fun Y s t x hx => (ei x).trans (MainCoitPart.Stg.mos_fix (fun a ha z hz => t a ha z hz) s _ hx)⟩

/-- The earlier statement is a special case. -/
theorem condensation_of_limit (P : LimitCondensationSame.{u}) : Condensation.{u} := fun κ δ V X e κδ hV sX hκ wit =>
  P κ δ V X ((ample_of e).closed (pos_of_gt κδ)).limit κδ hV sX hκ wit

theorem limit_condensation_normal : LimitCondensationNormal.{u} := by
  intro κ δ V X hδ κδ H sX wit
  have H := (normal_iff _ _ _).mp H
  have w := sub1_iff.mp ⟨sX, wit⟩
  obtain ⟨d, κ', h, ek, κκ, κd, n⟩ := MainCoitPart.Lal.condensation_normal hδ κδ H w
  obtain ⟨i, hi, ei⟩ := collapse_iso h
  obtain ⟨s1, s2⟩ := MainCoitPart.Lal.same_iff hδ κδ H w h ek
  refine ⟨MainCoitPart.Lal.kap_in hδ κδ H w, κ', d, _, κκ, κd, h.le, h.limit, (normal_iff _ _ _).mpr n, img_sub h, ⟨i, hi, (ei _).trans ek⟩,
    fun e => MainCoitPart.Lal.cond_kap_omega hδ κδ H w e h ek, fun e => (MainCoitPart.Low.cond_omc ⟨hδ.bot_lt, e⟩ w h).2, fun low => ?_, fun l => ⟨(s2 l).1, (s2 l).2.1⟩⟩
  obtain ⟨k1, k2, k3⟩ := s1 low
  exact ⟨k1, fun a ha => by rw [L_eq, L_eq]; exact k3 a ha, fun y hy => k2 y (by rw [← L_eq]; exact hy)⟩

theorem limit_kappa_moves : LimitKappaMoves.{u} := by
  intro κ δ V P hδ κδ H big hP cP
  have H := (normal_iff _ _ _).mp H
  obtain ⟨X, p, w, d, κ', h, ek, lt, κd, n, -⟩ := MainCoitPart.Lal.small_part hδ κδ H big (by rw [← L_eq]; exact hP) cP
  obtain ⟨sX, wit⟩ := sub1_iff.mpr w
  obtain ⟨i, hi, ei⟩ := collapse_iso h
  exact ⟨X, p, sX, wit, MainCoitPart.Lal.kap_in hδ κδ H w, κ', d, _, lt, κd, h.le, h.limit, (normal_iff _ _ _).mpr n, img_sub h, i, hi, (ei _).trans ek⟩

/-! ### Two critical points -/

theorem succL_eq (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : succL V κ = MainCoitPart.Bnd.plus V κ := plusL_eq V κ

theorem limit_iterations_exist : LimitIterationsExist.{u} := by
  intro κ δ V hδ h K hK W _
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ (kap_of K hK) h
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∃ D : System (on X V) W, IsIteration (S₀ := on X V) K D := by
    rintro _ rfl K hK
    obtain rfl := kp_eqL hc K hK
    exact ⟨ofD (MainCoitPart.Dir.Ale.iterD hE H W), iter_of (MainCoitPart.Dir.Ale.iter_isIter hE H W)⟩
  exact key (L V δ) (by rw [L_eq, t]) K hK

theorem limit_two_kappas : LimitTwoKappas.{u} := by
  intro κ κ' a a' δ δ' V V' θ ha e ha' e' κκ hδ κδ' h h' l l' eθ K hK D hD
  have cl : MainCoitPart.Closed κ := MainCoitPart.closed_opow.mpr ⟨a, ha, e⟩
  have cl' : MainCoitPart.Closed κ' := MainCoitPart.closed_opow.mpr ⟨a', ha', e'⟩
  obtain ⟨c, hc, t, hE, H⟩ := dataL hδ (kap_of K hK) h
  have t' : typeLT δ'.ToType = δ' := type_toType _
  obtain ⟨c', hc'⟩ := place_onto (A := δ'.ToType) (κδ'.trans_eq t'.symm)
  have H' : NormalAt V' (place c') (typeLT δ'.ToType) := by rw [hc', t']; exact (normal_iff _ _ _).mp h'
  rw [succL_eq] at l l'
  have card : #(Iio c') = κ'.card := by
    rw [← hc']; exact (card_typein (r := ((· < ·) : δ'.ToType → δ'.ToType → Prop)) c').symm
  obtain ⟨w, b, k1, k2, k3⟩ := MainCoitPart.Dir.Ale.Low.level_two_plus hE H H' (by rw [hc]; exact cl) (by rw [hc']; exact cl') (by rw [hc, hc']; exact κκ)
    (by rw [hc, t]; exact l) (by rw [hc', t']; exact l') (θ := θ) (by rw [card]; exact eθ)
  choose i hi using toStage hc t hE H K hK hD
  haveI : ∀ a : MainCoit.Stage θ, WfI hE H (Iio a) := w
  have n : NormalFor (MainCoitPart.Dir.Ale.Stages.vv hE H b) κ' (MainCoitPart.Dir.Ale.Stages.dl hE H b) :=
    (normal_iff _ _ _).mpr (cast (congrArg (fun x => NormalAt (MainCoitPart.Dir.Ale.Stages.vv hE H b) x (MainCoitPart.Dir.Ale.Stages.dl hE H b)) (k1.trans hc')) (MainCoitPart.Dir.Ale.Stages.norI hE H (Iio b)))
  obtain ⟨q, q1, q2⟩ := stage_level hE H b (i b) (hi b)
  refine ⟨fun b => (i b).symm.wf (w b).wf, b, MainCoitPart.Dir.Ale.Stages.dl hE H b, MainCoitPart.Dir.Ale.Stages.vv hE H b,
    ⟨q, q1, q2.trans (congrArg Ordinal.toZFSet (k1.trans hc'))⟩, n, fun y hy hy' => k2 y (by rw [← L_eq]; exact hy) (by rw [t', ← L_eq]; exact hy'), fun e h1 h2 => ?_⟩
  rw [L_eq, L_eq]; exact k3 e h1 (by rw [t']; exact h2)

end LogicUnity.CrossRepo.PlainMeas
