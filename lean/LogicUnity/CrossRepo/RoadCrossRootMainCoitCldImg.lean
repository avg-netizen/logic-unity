import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldUnif

/-!
# The image of L_δ[V] is a level, for ω·δ = δ

T is transitive and j : L_δ[V] → T keeps bounded formulas in ∈ and V, V', and is cofinal. `image_levels`: for d < δ and Y = {L_β[V] : β < d} each element of j(Y) is a level of V'.
`image_lev`: j(L_β[V]) = L_{j(β)}[V'] for each β < δ. `image_level`: **T = L_δ'[V'] with ω·δ' = δ'**. `image_normal`: V' is normal at δ' if V is normal at δ.

The step that used a closed D between d and δ in `CoitDirImg` is replaced: the statement "Y is a set of levels" has certificates (`Crt`) in one level L_γ[V], γ < δ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel
open PlainMeas.Jh (Nice LL LL_mul FD fd_eq fd_knows hi_L sys_L exists_Y IsY S)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### x + ω^k, with bounded quantifiers -/

/-- b + ω^k ≤ g, for ordinals b and g. -/
def Ap : ℕ → ZFSet.{u} → ZFSet.{u} → Prop
  | 0, b, g => b ∈ g
  | k+1, b, g => b ∈ g ∧ ∀ x ∈ g, (x = b ∨ b ∈ x) → ∃ y ∈ g, Ap k x y

theorem bd_ap : ∀ k, ∃ φ : Fm 2, ∀ (V : Set ZFSet.{u}) (x : Fin 2 → ZFSet.{u}), Ap k (x 0) (x 1) ↔ φ.Sat (ZV V) x
  | 0 => ⟨.mem 0 1, fun _ _ => Iff.rfl⟩
  | k+1 => by
    obtain ⟨φ, h⟩ := bd_ap k
    have b0 : Bd.{u+1} 2 fun S x => φ.Sat S x := ⟨φ, fun _ _ => Iff.rfl⟩
    have b : Bd.{u+1} 2 fun S x => S.E (x 0) (x 1) ∧ ∀ y, S.E y (x 1) → (y = x 0 ∨ S.E (x 0) y) → ∃ z, S.E z (x 1) ∧ φ.Sat S ![y, z] := by
      refine Bd.and (by bdf) (Bd.all ⟨_, fun _ _ => rfl⟩ (Bd.imp (by bdf) (Bd.ex ⟨_, fun _ _ => rfl⟩ ?_)))
      refine (b0.rename ![2, 3]).congr fun S x => iff_of_eq (congrArg _ (funext fun i => ?_))
      fin_cases i <;> rfl
    obtain ⟨ψ, k'⟩ := b
    refine ⟨ψ, fun V x => Iff.trans ?_ (k' (ZV V) x)⟩
    refine and_congr Iff.rfl (forall_congr' fun y => imp_congr_right fun _ => imp_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => ?_)
    exact h V ![y, z]

theorem ap_sound : ∀ (k : ℕ) (b g : Ordinal.{u}), Ap k b.toZFSet g.toZFSet → b + ω ^ k ≤ g
  | 0, b, g, h => by rw [pow_zero, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (ozm.mp h)
  | k+1, b, g, ⟨h0, h⟩ => by
    have step (n : ℕ) : b + ω ^ k * n < g := by
      induction n with
      | zero => simpa using ozm.mp h0
      | succ n ih =>
        obtain ⟨y, hy, a⟩ := h _ (ozm.mpr ih) (by
          rcases (le_self_add : b ≤ b + ω ^ k * n).eq_or_lt with e | l
          · exact .inl (by rw [← e])
          · exact .inr (ozm.mpr l))
        obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        have := ap_sound k _ _ a
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        exact this.trans_lt ho
    refine le_of_forall_lt fun x hx => ?_
    rcases lt_or_ge x b with l | l
    · exact l.trans (ozm.mp h0)
    · obtain ⟨r, rfl⟩ := exists_add_of_le l
      rw [pow_succ] at hx
      obtain ⟨n, hn, l'⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp ((add_lt_add_iff_left _).mp hx)
      obtain ⟨n, rfl⟩ := lt_omega0.mp hn
      exact ((add_lt_add_iff_left b).mpr l').trans (step n)

theorem ap_exists : ∀ (k : ℕ) (b : Ordinal.{u}), Ap k b.toZFSet (b + ω ^ k).toZFSet
  | 0, b => ozm.mpr (by rw [pow_zero]; exact lt_add_of_pos_right _ one_pos)
  | k+1, b => by
    refine ⟨ozm.mpr (lt_add_of_pos_right _ (pow_pos omega0_pos _)), fun x hx c => ?_⟩
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    have l : b ≤ o := by
      rcases c with e | l
      · exact (Ordinal.toZFSet_injective e).ge
      · exact (ozm.mp l).le
    obtain ⟨r, rfl⟩ := exists_add_of_le l
    refine ⟨_, ozm.mpr ?_, ap_exists k _⟩
    have ho := (add_lt_add_iff_left _).mp ho
    rw [pow_succ] at ho ⊢
    obtain ⟨n, hn, l'⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp ho
    obtain ⟨n, rfl⟩ := lt_omega0.mp hn
    rw [add_assoc, add_lt_add_iff_left]
    calc r + ω ^ k ≤ ω ^ k * n + ω ^ k := add_le_add_left l'.le _
      _ = ω ^ k * ((n + 1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_succ, mul_add, mul_one]
      _ < ω ^ k * ω := (mul_lt_mul_iff_right₀ (pow_pos omega0_pos _)).mpr (natCast_lt_omega0 _)

/-! ### Sets of levels -/

theorem ud_allN {n m : ℕ} {R : ∀ (_ X : Set ZFSet.{u}), (Fin (n+m) → X) → Prop} (h : Ud (n+m) R) : Ud n fun V X v => ∀ x : Fin m → X, R V X (Fin.append v x) :=
  (Ud.exN h.not).not.congr fun _ _ _ _ => by simp

/-- Each element z of Y is the union of definable subsets of the elements of Y in z, with certificates. -/
def Gs (V X : Set ZFSet.{u}) (Y : ZFSet.{u}) : Prop := ∀ z : X, z.1 ∈ Y → ∀ y : X, y.1 ∈ z.1 → ∃ w : X, w.1 ∈ Y ∧ w.1 ∈ z.1 ∧ Crt V X y.1 w.1

theorem un_gs : Un.{u} 1 fun V X v => Gs V X (v 0).1 := by
  unfold Gs
  ul
  exact un_crt.ren ![2, 3]

/-- For one formula: the elements z of Y contain the subset of w that is defined, for w in Y and in z. -/
def Hs {m : ℕ} (ψ : Fm (m+2)) (V X : Set ZFSet.{u}) (Y : ZFSet.{u}) : Prop := ∀ z w : X, z.1 ∈ Y → w.1 ∈ Y → w.1 ∈ z.1 → ∀ p : Fin m → X, (∀ i, (p i).1 ∈ w.1) →
  ∃ y : X, y.1 ∈ z.1 ∧ ∀ x : X, x.1 ∈ y.1 ↔ x.1 ∈ w.1 ∧ ψ.Sat (ZV V) (Fin.snoc (Fin.snoc (fun i => (p i).1) x.1 : Fin (m+1) → ZFSet.{u}) w.1 : Fin (m+2) → ZFSet.{u})

theorem ud_hs {m : ℕ} (ψ : Fm (m+2)) : Ud.{u} 1 fun V X v => Hs ψ V X (v 0).1 := by
  unfold Hs
  refine Ud.all (Ud.all (Ud.imp (by udf) (Ud.imp (by udf) (Ud.imp (by udf) ?_))))
  let ρ : Fin (m+2) → Fin (3+m+2) := Fin.snoc (Fin.snoc (fun i => (Fin.natAdd 3 i).castSucc.castSucc) (Fin.last _) : Fin (m+1) → _) (Fin.castAdd m 2).castSucc.castSucc
  have h : Ud.{u} (3+m) fun V X v => (∀ i, (v (Fin.natAdd 3 i)).1 ∈ (v (Fin.castAdd m 2)).1) → ∃ y : X, y.1 ∈ (v (Fin.castAdd m 1)).1 ∧ ∀ x : X, x.1 ∈ y.1 ↔ x.1 ∈ (v (Fin.castAdd m 2)).1 ∧
      ψ.Sat (ZV V) fun i => ((Fin.snoc (Fin.snoc v y : Fin (3+m+1) → X) x : Fin (3+m+2) → X) (ρ i)).1 := by
    refine Ud.imp (Ud.allFin fun i => ?_) (Ud.ex (Q := fun V X v (y : X) => y.1 ∈ (v (Fin.castAdd m 1)).1 ∧ ∀ x : X, x.1 ∈ y.1 ↔ x.1 ∈ (v (Fin.castAdd m 2)).1 ∧
      ψ.Sat (ZV V) fun i => ((Fin.snoc (Fin.snoc v y : Fin (3+m+1) → X) x : Fin (3+m+2) → X) (ρ i)).1) (Ud.and ?_ (Ud.all (Q := fun V X (v : Fin (3+m+1) → X) (x : X) =>
        x.1 ∈ (v (Fin.last _)).1 ↔ x.1 ∈ (Fin.init v (Fin.castAdd m 2)).1 ∧ ψ.Sat (ZV V) fun i => ((Fin.snoc (Fin.snoc (Fin.init v) (v (Fin.last _)) : Fin (3+m+1) → X) x : Fin (3+m+2) → X) (ρ i)).1)
        (Ud.iff ?_ (Ud.and ?_ ((Ud.ren (Fm.ud ψ) ρ).congr fun V X _ v => ?_))))))
    · udf
    · udf
    · udf
    · udf
    · rw [Fin.snoc_init_self, Fin.snoc_init_self]
  refine (ud_allN h).congr fun V X _ v => forall_congr' fun p => ?_
  have e1 : Fin.append v p (Fin.castAdd m 1) = v 1 := Fin.append_left _ _ _
  have e2 : Fin.append v p (Fin.castAdd m 2) = v 2 := Fin.append_left _ _ _
  have e3 (i) : Fin.append v p (Fin.natAdd 3 i) = p i := Fin.append_right _ _ _
  simp only [e1, e2, e3]
  refine imp_congr Iff.rfl (exists_congr fun y => and_congr Iff.rfl (forall_congr' fun x => iff_congr Iff.rfl (and_congr Iff.rfl (iff_of_eq (congrArg _ (funext fun i => ?_))))))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [ρ, Fin.snoc_last, Fin.snoc_castSucc, e2]; rfl
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [ρ, Fin.snoc_last, Fin.snoc_castSucc]
    · simp only [ρ, Fin.snoc_castSucc, e3]

/-- **If Y has these properties in a nice set, then its elements are levels.** -/
theorem levels_of {V X : Set ZFSet.{u}} (N : Nice V X) {Y : ZFSet.{u}} (hY : Y ∈ X) (g : Gs V X Y)
    (h : ∀ (m : ℕ) (χ : F (m+1)), ∃ ψ : Fm (m+2), (∀ (V X : Set ZFSet.{u}) (x : Fin (m+2) → ZFSet.{u}) (v : Fin (m+1) → X), (∀ z, z ∈ x (Fin.last _) ↔ z ∈ X) →
      (∀ i, x (Fin.castSucc i) = (v i).1) → (ψ.Sat (ZV V) x ↔ In' V X χ v)) ∧ Hs ψ V X Y) (z : ZFSet.{u}) : z ∈ Y → ∃ β, ∀ x, x ∈ z ↔ x ∈ Lev V β := by
  classical
  induction z using ZFSet.inductionOn with
  | _ z ih =>
    intro hz
    have mz := N.tr _ hY _ hz
    let f (w : {w // w ∈ z}) : Ordinal.{u} := if c : w.1 ∈ Y then Order.succ (ih w.1 w.2 c).choose else 0
    have bdd : BddAbove (range f) := Ordinal.bddAbove_of_small
    refine ⟨⨆ w, f w, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨w, wY, wz, c⟩ := g ⟨z, mz⟩ hz ⟨x, N.tr _ mz _ hx⟩ hx
      have hw := (ih w.1 wz wY).choose_spec
      have := crt_sound N c
      rw [fd_eq (U := Lev V (ih w.1 wz wY).choose) hw (lev_transitive _), ← lev_succ] at this
      refine lev_mono ?_ this
      have e : f ⟨w.1, wz⟩ = Order.succ (ih w.1 wz wY).choose := dif_pos wY
      rw [← e]; exact le_ciSup bdd _
    · obtain ⟨b, hb, k⟩ := mem_lev.mp hx
      haveI : Nonempty {w // w ∈ z} := by
        by_contra c
        haveI := not_nonempty_iff.mp c
        rw [ciSup_of_empty] at hb; exact absurd hb not_lt_bot
      obtain ⟨⟨w, wz⟩, hw⟩ := exists_lt_of_lt_ciSup hb
      by_cases wY : w ∈ Y
      · have e : f ⟨w, wz⟩ = Order.succ (ih w wz wY).choose := dif_pos wY
        have hw' := (ih w wz wY).choose_spec
        rw [e] at hw
        have k : x ∈ Def V (Lev V (ih w wz wY).choose) := by
          rw [← lev_succ] at k ⊢
          exact lev_mono (Order.succ_le_succ_iff.mpr (Order.lt_succ_iff.mp hw)) k
        obtain ⟨m, χ, p, k⟩ := k
        obtain ⟨ψ, h1, h2⟩ := h m χ
        have mw := N.tr _ mz _ wz
        obtain ⟨y, hy, ky⟩ := h2 ⟨z, mz⟩ ⟨w, mw⟩ hz wY wz (fun i => ⟨(p i).1, N.tr _ mw _ ((hw' _).mpr (p i).2)⟩) fun i => (hw' _).mpr (p i).2
        have : x = y.1 := by
          refine ZFSet.ext fun q => ?_
          rw [k q]
          have sat (q : ZFSet.{u}) (hq : q ∈ Lev V (ih w wz wY).choose) := h1 V (Lev V (ih w wz wY).choose) (Fin.snoc (Fin.snoc (fun i => (p i).1) q : Fin (m+1) → ZFSet.{u}) w : Fin (m+2) → ZFSet.{u})
            (Fin.snoc p ⟨q, hq⟩) (fun x => by rw [Fin.snoc_last]; exact hw' x) (fun i => by
              rw [Fin.snoc_castSucc]
              refine Fin.lastCases ?_ (fun i => ?_) i
              · simp only [Fin.snoc_last]
              · simp only [Fin.snoc_castSucc])
          constructor
          · rintro ⟨hq, i⟩
            have qw := (hw' q).mpr hq
            exact (ky ⟨q, N.tr _ mw _ qw⟩).mpr ⟨qw, (sat q hq).mpr i⟩
          · intro hq
            obtain ⟨h3, h4⟩ := (ky ⟨q, N.tr _ y.2 _ hq⟩).mp hq
            exact ⟨(hw' q).mp h3, (sat q ((hw' q).mp h3)).mp h4⟩
        rw [this]; exact hy
      · have e : f ⟨w, wz⟩ = 0 := dif_neg wY
        rw [e] at hw; exact absurd hw not_lt_zero

/-- The set of the levels has these properties. -/
theorem gs_lev {V : Set ZFSet.{u}} {d γ : Ordinal.{u}} (hγ : LL γ) {Y : ZFSet.{u}} (hY : Y ∈ Lev V γ) (kY : IsY (Lev V) Y d) : Gs V (Lev V γ) Y := by
  have t := lev_transitive (V := V) γ
  intro z hz y hy
  obtain ⟨β, hβ, kz⟩ := (kY _).mp hz
  obtain ⟨b, hb, k⟩ := mem_lev.mp ((kz _).mp hy)
  obtain ⟨w, hw, kw⟩ := lev_set V b
  have wY : w ∈ Y := (kY _).mpr ⟨b, hb.trans hβ, kw⟩
  refine ⟨⟨w, t _ hY _ wY⟩, wY, (kz _).mpr (lev_mono (Order.succ_le_of_lt hb) hw), crt_exists hγ (t _ hY _ wY) ?_⟩
  rw [fd_eq (U := Lev V b) kw (lev_transitive _)]; exact k

theorem hs_lev {V : Set ZFSet.{u}} {d γ : Ordinal.{u}} {Y : ZFSet.{u}} (hY : Y ∈ Lev V γ) (kY : IsY (Lev V) Y d) {m : ℕ} {χ : F (m+1)} {ψ : Fm (m+2)}
    (h1 : ∀ (V X : Set ZFSet.{u}) (x : Fin (m+2) → ZFSet.{u}) (v : Fin (m+1) → X), (∀ z, z ∈ x (Fin.last _) ↔ z ∈ X) →
      (∀ i, x (Fin.castSucc i) = (v i).1) → (ψ.Sat (ZV V) x ↔ In' V X χ v)) : Hs ψ V (Lev V γ) Y := by
  have t := lev_transitive (V := V) γ
  intro z w hz hw wz p hp
  obtain ⟨β, hβ, kz⟩ := (kY _).mp hz
  obtain ⟨b, hb, kw⟩ := (kY _).mp hw
  have bβ : b < β := by
    by_contra c
    exact ZFSet.mem_irrefl w.1 ((kw _).mpr (lev_mono (not_lt.mp c) ((kz _).mp wz)))
  obtain ⟨y, hy, ky⟩ := lev_cut (V := V) (a := b) χ fun i => ⟨(p i).1, (kw _).mp (hp i)⟩
  have yz : y ∈ z.1 := (kz _).mpr (lev_mono (Order.succ_le_of_lt bβ) hy)
  refine ⟨⟨y, t _ z.2 _ yz⟩, yz, fun x => (ky x.1).trans ?_⟩
  have sat (q : ZFSet.{u}) (hq : q ∈ Lev V b) := h1 V (Lev V b) (Fin.snoc (Fin.snoc (fun i => (p i).1) q : Fin (m+1) → ZFSet.{u}) w.1 : Fin (m+2) → ZFSet.{u})
    (Fin.snoc (fun i => ⟨(p i).1, (kw _).mp (hp i)⟩) ⟨q, hq⟩) (fun x => by rw [Fin.snoc_last]; exact kw x) (fun i => by
      rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc])
  exact ⟨fun ⟨h, i⟩ => ⟨(kw _).mpr h, (sat _ h).mpr i⟩, fun ⟨h, i⟩ => ⟨(kw _).mp h, (sat _ _).mp i⟩⟩

/-! ### The image -/

section Image
variable {V V' T : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Omc δ)
variable {j : Lev V δ → T} (hj : Bdd V V' j)
include hδ hj

/-- **The image of a set of levels is a set of levels.** -/
theorem image_levels {d : Ordinal.{u}} (hd : d < δ) : ∃ Y : Lev V δ, IsY (Lev V) Y.1 d ∧ ∀ z ∈ (j Y).1, ∃ β, ∀ x, x ∈ z ↔ x ∈ Lev V' β := by
  obtain ⟨Y, hY, kY⟩ := exists_Y (sys_L V) (hi_L V) (fun _ g => fd_knows (hi_L V) g) d
  have LE := hδ.limit
  have hγ : LL (ω * ω * Order.succ d) := LL_mul (Order.bot_lt_succ d)
  have γδ : ω * ω * Order.succ d < δ := hδ.mulw (LE.succ_lt hd)
  generalize ω * ω * Order.succ d = γ at hY hγ γδ
  obtain ⟨B, hB, kB⟩ := lev_set V γ
  let B' : Lev V δ := ⟨B, lev_mono (LE.succ_lt γδ).le hB⟩
  let Y' : Lev V δ := ⟨Y, lev_mono γδ.le hY⟩
  have eB : Lev V γ = {z | z ∈ B'.1} := Set.ext fun z => (kB z).symm
  have N : Nice V {z | z ∈ B'.1} := eB ▸ (hi_L V).nice hγ.lim
  have YB : Y'.1 ∈ B'.1 := (kB _).mpr hY
  have g : Gs V {z | z ∈ B'.1} Y := eB ▸ gs_lev hγ hY kY
  refine ⟨Y', kY, levels_of (nice_image hj N) (hj.mem.mp YB) ((Un.transfer hj un_gs N (fun _ => Y') fun _ => YB).mp g) fun m χ => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_rel (m+1) χ (m+2) Fin.castSucc (Fin.last _)
  have h : Hs ψ V {z | z ∈ B'.1} Y := eB ▸ hs_lev hY kY hψ
  exact ⟨ψ, hψ, ((ud_hs ψ).transfer hj N.tr (fun _ => Y') fun _ => YB).mp h⟩

/-- **j(L_β[V]) = L_{j(β)}[V'].** -/
theorem image_lev {β : Ordinal.{u}} (hβ : β < δ) : ∃ β' : Ordinal.{u}, (j (od V hβ)).1 = β'.toZFSet ∧ ∀ B : Lev V δ, (∀ y, y ∈ B.1 ↔ y ∈ Lev V β) → ∀ y, y ∈ (j B).1 ↔ y ∈ Lev V' β' := by
  have LE := hδ.limit
  obtain ⟨Y, kY, h⟩ := image_levels hδ hj (LE.succ_lt hβ)
  obtain ⟨B, hB, kB⟩ := lev_set V β
  let B' : Lev V δ := ⟨B, lev_mono (LE.succ_lt hβ).le hB⟩
  have BY : B'.1 ∈ Y.1 := (kY _).mpr ⟨β, Order.lt_succ β, kB⟩
  obtain ⟨β', k'⟩ := h _ (hj.mem.mp BY)
  -- j(β) is an ordinal
  have tO : Trans' {z | z ∈ (od V (LE.succ_lt hβ)).1} := fun x hx y hy => ZFSet.IsOrdinal.mem_trans (ZFSet.isOrdinal_toZFSet _) hy hx
  have mO : (od V hβ).1 ∈ (od V (LE.succ_lt hβ)).1 := ozm.mpr (Order.lt_succ β)
  have o : (j (od V hβ)).1.IsOrdinal := ((show Ud 1 fun _ _ v => (v 0).1.IsOrdinal by udf).transfer hj tO (fun _ => od V hβ) fun _ => mO).mp (ZFSet.isOrdinal_toZFSet β)
  obtain ⟨β₁, e⟩ : ∃ o : Ordinal.{u}, (j (od V hβ)).1 = o.toZFSet := ⟨_, (ZFSet.IsOrdinal.toZFSet_rank_eq o).symm⟩
  have b1 : Bd.{u+1} 2 fun S x => (∀ z, S.E z (x 0) → S.E z (x 1)) ∧ ¬ S.E (x 0) (x 1) := by bdf
  have b2 := (hj.bd b1 ![od V hβ, B']).mp ⟨fun z hz => by
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact (kB _).mpr ((ord_mem _ _).mpr ho), fun c => lt_irrefl _ ((ord_mem _ _).mp ((kB _).mp c))⟩
  have b2 : (∀ z, z ∈ (j (od V hβ)).1 → z ∈ (j B').1) ∧ ¬ (j (od V hβ)).1 ∈ (j B').1 := b2
  rw [e] at b2
  have : β₁ = β' := le_antisymm (le_of_forall_lt fun x hx => (ord_mem _ _).mp ((k' _).mp (b2.1 _ (ozm.mpr hx)))) (not_lt.mp fun l => b2.2 ((k' _).mpr ((ord_mem _ _).mpr l)))
  refine ⟨β', by rw [e, this], fun B₁ h₁ y => ?_⟩
  have : B₁ = B' := Subtype.ext (ZFSet.ext fun z => (h₁ z).trans (kB z).symm)
  rw [this]; exact k' y

variable (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hκ : κ < δ) (tT : Trans' T) (hT : V' ⊆ T) (cof : ∀ y : T, ∃ x, y.1 ∈ (j x).1)

include hV hκ tT hT cof in
/-- **A transitive image of L_δ[V] is a level L_δ'[V'].** -/
theorem image_level : ∃ δ' κ' : Ordinal.{u}, Omc δ' ∧ T = Lev V' δ' ∧ κ' < δ' ∧ (j (od V hκ)).1 = κ'.toZFSet ∧ (∀ x ∈ V', x ⊆ κ'.toZFSet) ∧
    (∀ x < δ', ∃ D, ∃ hD : D < δ, κ < D ∧ Order.IsSuccLimit D ∧ ∃ D' < δ', x < D' ∧ (j (od V hD)).1 = D'.toZFSet) ∧
    ∀ D, ∀ hD : D < δ, ∃ D' < δ', (κ < D → κ' < D') ∧ (j (od V hD)).1 = D'.toZFSet ∧ ∀ B : Lev V δ, (∀ y, y ∈ B.1 ↔ y ∈ Lev V D) → ∀ y, y ∈ (j B).1 ↔ y ∈ Lev V' D' := by
  have LE := hδ.limit
  choose f f1 f2 using fun x : Iio δ => image_lev hδ hj x.2
  let δ' : Ordinal.{u} := ⨆ x, f x
  have bdd : BddAbove (range f) := Ordinal.bddAbove_of_small
  have mono {x y : Ordinal.{u}} (hx : x < δ) (hy : y < δ) (h : x < y) : f ⟨x, hx⟩ < f ⟨y, hy⟩ := by
    have := hj.mem.mp (show (od V hx).1 ∈ (od V hy).1 from ozm.mpr h)
    rw [f1 ⟨x, hx⟩, f1 ⟨y, hy⟩] at this; exact ozm.mp this
  have flt (x : Iio δ) : f x < δ' := (mono x.2 (LE.succ_lt x.2) (Order.lt_succ _)).trans_le (le_ciSup bdd ⟨_, LE.succ_lt x.2⟩)
  haveI : Nonempty (Iio δ) := ⟨⟨κ, hκ⟩⟩
  have up (x : Ordinal.{u}) (hx : x < δ') : ∃ y : Iio δ, x < f y := exists_lt_of_lt_ciSup hx
  have Bs {D : Ordinal.{u}} (hD : D < δ) : ∃ B : Lev V δ, ∀ y, y ∈ B.1 ↔ y ∈ Lev V D := by
    obtain ⟨B, hB, kB⟩ := lev_set V D
    exact ⟨⟨B, lev_mono (LE.succ_lt hD).le hB⟩, kB⟩
  refine ⟨δ', f ⟨κ, hκ⟩, omc_iff.mpr ⟨pos_of_gt (flt ⟨κ, hκ⟩), fun x hx k => ?_⟩, ?_, flt _, f1 ⟨κ, hκ⟩, ?_, fun x hx => ?_, fun D hD => ⟨f ⟨D, hD⟩, flt _, fun l => mono hκ hD l, f1 ⟨D, hD⟩, f2 ⟨D, hD⟩⟩⟩
  · obtain ⟨y, hy⟩ := up x hx
    have l := hδ.add y.2 k
    obtain ⟨φ, hφ⟩ := bd_ap.{u} k
    have a := (hφ V ![(od V y.2).1, (od V l).1]).mp (ap_exists k y.1)
    have a' := (hj 2 φ ![od V y.2, od V l]).mp (by convert a using 2 with i; fin_cases i <;> rfl)
    have a2 := (hφ V' _).mpr a'
    have a2 : Ap k (j (od V y.2)).1 (j (od V l)).1 := a2
    rw [f1 y, f1 ⟨_, l⟩] at a2
    refine lt_of_le_of_lt ?_ (flt ⟨_, l⟩)
    exact (add_le_add_left hy.le _).trans (ap_sound k _ _ a2)
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := cof ⟨y, hy⟩
      obtain ⟨b, hb, h2⟩ := lev_lt LE x.2
      obtain ⟨B, kB⟩ := Bs hb
      have tB : Trans' {z | z ∈ B.1} := fun x hx z hz => (kB z).mpr (lev_transitive (V := V) b x ((kB x).mp hx) z hz)
      exact lev_mono (flt ⟨b, hb⟩).le ((f2 ⟨b, hb⟩ B kB y).mp (hj.trans tB _ (hj.mem.mp ((kB _).mpr h2)) y hx))
    · intro hy
      obtain ⟨b, hb, h2⟩ := mem_lev.mp hy
      obtain ⟨x, hx⟩ := up b hb
      obtain ⟨B, kB⟩ := Bs x.2
      exact tT _ (j B).2 y ((f2 x B kB y).mpr (mem_lev.mpr ⟨b, hx, h2⟩))
  · rw [← f1 ⟨κ, hκ⟩]; exact image_sub hV hκ hT hj cof
  · obtain ⟨y, hy⟩ := up x hx
    obtain ⟨D, h1, h2, h3⟩ := hδ.lims (max y.1 κ) (max_lt y.2 hκ)
    exact ⟨D, h2, (le_max_right _ _).trans_lt h1, h3, _, flt ⟨D, h2⟩, hy.trans (mono y.2 h2 ((le_max_left _ _).trans_lt h1)), f1 ⟨D, h2⟩⟩

include hκ tT hT cof in
/-- **The image of a normal measure is a normal measure** on κ' for the sets and functions in L_δ'[V']. -/
theorem image_normal (H : NormalAt V κ δ) : ∃ δ' κ' : Ordinal.{u}, Omc δ' ∧ T = Lev V' δ' ∧ κ' < δ' ∧ (j (od V hκ)).1 = κ'.toZFSet ∧ NormalAt V' κ' δ' := by
  obtain ⟨δ', κ', h1, h2, h3, h4, h5, h6, h7⟩ := image_level hδ hj H.sub hκ tT hT cof
  refine ⟨δ', κ', h1, h2, h3, h4, normalAt_of_nr h5 (h2 ▸ hT) h1.limit h3 fun x hx => ?_⟩
  obtain ⟨D, hD, k1, k2, D', k3, k4, k6⟩ := h6 x hx
  obtain ⟨D₁, -, l, k7, k8⟩ := h7 D hD
  obtain rfl := Ordinal.toZFSet_injective (k6.symm.trans k7)
  have l := l k1
  refine ⟨D', l, k4, k3, ?_⟩
  obtain ⟨B₀, hB, kB⟩ := lev_set V D
  let B : Lev V δ := ⟨B₀, lev_mono (hδ.limit.succ_lt hD).le hB⟩
  have eB : Lev V D = {z | z ∈ B.1} := Set.ext fun z => (kB z).symm
  have eB' : Lev V' D' = {z | z ∈ (j B).1} := Set.ext fun z => (k8 B kB z).symm
  have tB : Trans' {z | z ∈ B.1} := eB ▸ lev_transitive D
  have q := nr_of_normal H k2 k1 hD.le
  have key {X Y : Set ZFSet.{u}} {W : Set ZFSet.{u}} (e : X = Y) {k : ZFSet.{u}} (h : k ∈ X) (h' : k ∈ Y) : NrX W X ⟨k, h⟩ ↔ NrX W Y ⟨k, h'⟩ := by subst e; exact Iff.rfl
  have kB' : κ.toZFSet ∈ B.1 := (kB _).mpr ((ord_mem _ _).mpr k1)
  have q1 := (key eB (od V k1).2 kB').mp q
  have q2 := (ud_nr.transfer hj tB (fun _ => od V hκ) fun _ => kB').mp q1
  have q3 : κ'.toZFSet ∈ (j B).1 := h4 ▸ hj.mem.mp (kB' : (od V hκ).1 ∈ B.1)
  refine (key eB' (od V' l).2 q3).mpr ?_
  convert q2 using 1
  exact Subtype.ext h4.symm
end Image

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
