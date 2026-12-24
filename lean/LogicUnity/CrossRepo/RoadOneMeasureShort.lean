import LogicUnity.CrossRepo.RoadCrossRootMainPlainLong

/-!
# One measure: a short first level on κ < κ', compared without moving the second level

κ' = θ is an uncountable regular cardinal, L_δ[V] a level with δ < θ any limit and V a normal measure on κ for it. Its iterate N of length θ, if well-founded, is a level L_e[C], where C (`clubSets θ`) are the
sets that contain a closed unbounded subset of θ, and κ goes to θ (`limit_ultrapower_theta`). V' is a normal measure on θ for L_δ'[V'], and this level is not iterated. `Stationary θ y`: y meets every closed unbounded subset of θ.

* **`agree_iff_stationary`**: for a limit δ' > θ, long or short: V' and C have the same elements among the sets in both levels exactly if every such set that is in V' is stationary. Then the levels are the same as far as both go (`agree_levels`).
* **`level_iff_stationary`**: for δ' ≥ θ⁺ of L[V']: N is isomorphic to L_e[V'], with κ ↦ θ, exactly if every element of V' in L_e[V'] is stationary.
* **`short_first`**: the two together, for the iterate of a short level. **`measure_stationary`**: a normal measure on all subsets of θ has only stationary elements; this is how `short_to_measure` fits in.

Not proved: that the elements of V' in L_e[V'] are stationary, without a measure on all subsets of θ; later `clubs_in` in `RoadOneMeasureBelow` proves it if some κ₀ < θ has a long measure. Not covered: κ' that is not a regular cardinal. No statement for iterates that are not well-founded.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal
open MainCoitPart (NormalAt)
open MainCoitPart.Rel (Lev)

set_option autoImplicit false

universe u

/-- y meets every closed unbounded subset of θ: the rest θ \ y contains none. -/
def Stationary (θ : Cardinal.{u}) (y : ZFSet.{u}) : Prop := θ.ord.toZFSet \ y ∉ clubSets θ

variable {θ : Cardinal.{u}} {V' : Set ZFSet.{u}} {e δ' : Ordinal.{u}}

theorem inter_rest (x y : ZFSet.{u}) : x ∩ (y \ x) = ∅ := (ZFSet.eq_empty _).mpr fun _ hz =>
  (ZFSet.mem_sdiff.mp (ZFSet.mem_inter.mp hz).2).2 (ZFSet.mem_inter.mp hz).1

theorem rest_mem {V : Set ZFSet.{u}} {d κ : Ordinal.{u}} (hd : Order.IsSuccLimit d) (l : κ < d) {x : ZFSet.{u}} (h : x ∈ L V d) : κ.toZFSet \ x ∈ L V d := by
  rw [L_eq] at h ⊢
  exact diff_lim hd ((MainCoitPart.Rel.ord_mem _ _).mpr l) h

theorem not_both {V : Set ZFSet.{u}} {d κ : Ordinal.{u}} (n : NormalFor V κ d) (hd : Order.IsSuccLimit d) (l : κ < d) {x : ZFSet.{u}} (h : x ∈ L V d) (k : x ∈ V) : κ.toZFSet \ x ∉ V := fun q => by
  have N := (normal_iff _ _ _).mp n
  have := N.inter x (by rw [← L_eq]; exact h) _ (by rw [← L_eq]; exact rest_mem hd l h) k q
  rw [inter_rest] at this
  exact N.empty this

theorem one_of {V : Set ZFSet.{u}} {d κ : Ordinal.{u}} (n : NormalFor V κ d) {x : ZFSet.{u}} (h : x ∈ L V d) (s : x ⊆ κ.toZFSet) : x ∈ V ∨ κ.toZFSet \ x ∈ V :=
  ((normal_iff _ _ _).mp n).ultra x (by rw [← L_eq]; exact h) s

/-- **V' and the clubs agree on the common sets exactly if the common elements of V' are stationary.** -/
theorem agree_iff_stationary (he : Order.IsSuccLimit e) (θe : θ.ord < e) (n : NormalFor (clubSets θ) θ.ord e) (hd : Order.IsSuccLimit δ') (θd : θ.ord < δ') (n' : NormalFor V' θ.ord δ') :
    (∀ y ∈ L (clubSets θ) e, y ∈ L V' δ' → (y ∈ clubSets θ ↔ y ∈ V')) ↔ ∀ y ∈ V', y ∈ L (clubSets θ) e → y ∈ L V' δ' → Stationary θ y := by
  constructor
  · intro h y k h1 h2 c
    exact not_both n he θe h1 ((h y h1 h2).mpr k) c
  · intro h y h1 h2
    constructor
    · intro c
      refine (one_of n' h2 c.1).resolve_right fun k => h _ k (rest_mem he θe h1) (rest_mem hd θd h2) ?_
      rwa [show θ.ord.toZFSet \ (θ.ord.toZFSet \ y) = y from ZFSet.ext fun z => by
        rw [ZFSet.mem_sdiff,ZFSet.mem_sdiff]
        exact ⟨fun q => by_contra fun m => q.2 ⟨q.1,m⟩,fun m => ⟨c.1 m,fun q => q.2 m⟩⟩]
    · intro k
      exact (one_of n h1 (n'.sub y k)).resolve_right (h y k h1 h2)

/-- Then the levels are the same as far as both go. -/
theorem agree_levels (h : ∀ y ∈ L (clubSets θ) e, y ∈ L V' δ' → (y ∈ clubSets θ ↔ y ∈ V')) : ∀ a ≤ e, a ≤ δ' → L (clubSets θ) a = L V' a := by
  intro a h1 h2
  rw [L_eq,L_eq]
  exact MainCoitPart.Stg.lev_common (fun x hx hx' => h x (by rw [L_eq]; exact hx) (by rw [L_eq]; exact hx')) a h1 h2

/-- From θ⁺ of L[V'] on, V' is normal for every length. -/
theorem long_all (hω : MainCoitPart.Closed θ.ord) (n' : NormalFor V' θ.ord δ') (l : succL V' θ.ord ≤ δ') (d : Ordinal.{u}) : NormalFor V' θ.ord d := by
  have p : 0 < MainCoitPart.Bnd.plus V' θ.ord :=
    (add_pos_of_pos_of_nonneg (omega0_pos.trans hω.omega_lt) zero_le).trans_le (MainCoitPart.Dir.Ale.plus_om hω.omega_lt.le)
  have l1 : MainCoitPart.Bnd.plus V' θ.ord ≤ δ' := by rw [← succL_eq V' θ.ord]; exact l
  exact (normal_iff _ _ _).mpr (MainCoitPart.Bnd.normal_plus hω ((normal_iff _ _ _).mp n') l1 (p.trans_le l1) d)

/-- An isomorphism to L_e[C] is one to L_e[V'] if the levels are the same and C and V' agree there. -/
theorem move_level {N : Str.{u+1}} {C : Set ZFSet.{u}} {k : N.M} {κ : Ordinal.{u}} (eL : L C e = L V' e) (g : ∀ x ∈ L C e, x ∈ C ↔ x ∈ V')
    (i : N.M → (lev C e).M) (hi : IsIso i) (hk : (i k).1 = κ.toZFSet) : ∃ f : N.M → (lev V' e).M, IsIso f ∧ (f k).1 = κ.toZFSet := by
  have key : ∀ X, X = L V' e → (∀ x ∈ X, x ∈ C ↔ x ∈ V') → (∃ f : N.M → (on X C).M, IsIso f ∧ (f k).1 = κ.toZFSet) → ∃ f : N.M → (lev V' e).M, IsIso f ∧ (f k).1 = κ.toZFSet := by
    rintro _ rfl g ⟨f,hf,q⟩
    exact ⟨f,⟨hf.bij,hf.mem,fun x => (hf.pred x).trans (g _ (f x).2)⟩,q⟩
  exact key _ eL g ⟨i,hi,hk⟩

/-- **A structure that is L_e[C] is also L_e[V'] exactly if the elements of V' in L_e[V'] are stationary.** V' is normal at e, for example because it is normal at a length from θ⁺ of L[V'] on. -/
theorem level_iff_stationary {N : Str.{u+1}} {k : N.M} (he : Order.IsSuccLimit e) (θe : θ.ord < e) (n : NormalFor (clubSets θ) θ.ord e) (n' : NormalFor V' θ.ord e)
    (i : N.M → (lev (clubSets θ) e).M) (hi : IsIso i) (hk : (i k).1 = θ.ord.toZFSet) :
    (∃ f : N.M → (lev V' e).M, IsIso f ∧ (f k).1 = θ.ord.toZFSet) ↔ ∀ y ∈ V', y ∈ L V' e → Stationary θ y := by
  constructor
  · rintro ⟨f,hf,-⟩ y hy h c
    obtain ⟨x,hx⟩ := hf.bij.2 ⟨y,h⟩
    have same : (i x).1 = y := (level_same hi hf x).trans (congrArg Subtype.val hx)
    have h1 : y ∈ L (clubSets θ) e := same ▸ (i x).2
    have p : N.P x := (hf.pred x).mpr (show (f x).1 ∈ V' by rw [hx]; exact hy)
    have p : (i x).1 ∈ clubSets θ := (hi.pred x).mp p
    rw [same] at p
    exact not_both n he θe h1 p c
  · intro h
    have g := (agree_iff_stationary he θe n he θe n').mpr fun y k _ h2 => h y k h2
    have eL := agree_levels g e le_rfl le_rfl
    exact move_level eL (fun x hx => g x hx (eL ▸ hx)) i hi hk

/-- **A short first level against a second one on θ, compared without moving the second.** δ < θ is any limit, θ an uncountable regular cardinal, and the iterate N of L_δ[V] of length θ is well-founded.
Then N is a level L_e[C], κ goes to θ, and for each V' that is normal on θ:
* at a limit δ' > θ, long or short: C and V' agree on the common sets, and then have the same levels as far as both go, exactly if the common elements of V' are stationary;
* at a length δ' ≥ θ⁺ of L[V']: N is L_e[V'], with κ ↦ θ, exactly if the elements of V' in L_e[V'] are stationary. -/
theorem short_first (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}) (hδ : Order.IsSuccLimit δ) (h : NormalFor V κ δ) (r : θ.IsRegular) (hθ : ℵ₀ < θ) (l : δ < θ.ord)
    (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) (N : Str.{u+1}) (j : (lev V δ).M → N.M) (hN : IsIterate K θ.ord.ToType N j) (wf : WellFounded N.E) :
    ∃ e : Ordinal.{u}, Order.IsSuccLimit e ∧ δ ≤ e ∧ θ.ord < e ∧ (∃ i : N.M → (lev (clubSets θ) e).M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet) ∧
      (∀ (V' : Set ZFSet.{u}) (δ' : Ordinal.{u}), Order.IsSuccLimit δ' → θ.ord < δ' → NormalFor V' θ.ord δ' →
        (((∀ y ∈ L (clubSets θ) e, y ∈ L V' δ' → (y ∈ clubSets θ ↔ y ∈ V')) ∧ ∀ a ≤ e, a ≤ δ' → L (clubSets θ) a = L V' a) ↔
          ∀ y ∈ V', y ∈ L (clubSets θ) e → y ∈ L V' δ' → Stationary θ y)) ∧
      ∀ (V' : Set ZFSet.{u}) (δ' : Ordinal.{u}), NormalFor V' θ.ord δ' → succL V' θ.ord ≤ δ' →
        ((∃ i : N.M → (lev V' e).M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet) ↔ ∀ y ∈ V', y ∈ L V' e → Stationary θ y) := by
  obtain ⟨e,e1,e2,e3,n,-,i,hi,hiK⟩ := limit_ultrapower_theta κ δ V θ hδ h r hθ l K hK N j hN wf
  refine ⟨e,e1,e2,e3,⟨i,hi,hiK⟩,fun V' δ' hd θd n' => ?_,fun V' δ' n' l' => ?_⟩
  · rw [← agree_iff_stationary e1 e3 n hd θd n']
    exact ⟨fun q => q.1,fun q => ⟨q,agree_levels q⟩⟩
  · have cl : MainCoitPart.Closed θ.ord := MainCoitPart.Dir.Ale.closed_lim e1 e3 ((normal_iff _ _ _).mp n)
    exact level_iff_stationary e1 e3 n (long_all cl n' l' e) i hi hiK

/-- The elements of a normal measure on all subsets of θ are stationary. -/
theorem measure_stationary (hθ : ℵ₀ ≤ θ) {V₀ : Set ZFSet.{u}} (h : NormalAll V₀ θ.ord) {y : ZFSet.{u}} (k : y ∈ V₀) : Stationary θ y := fun c => by
  have := h.inter _ k _ (clubs_large hθ h c)
  rw [inter_rest] at this
  exact h.empty this

end LogicUnity.CrossRepo.PlainMeas

#print axioms LogicUnity.CrossRepo.PlainMeas.agree_iff_stationary
#print axioms LogicUnity.CrossRepo.PlainMeas.agree_levels
#print axioms LogicUnity.CrossRepo.PlainMeas.level_iff_stationary
#print axioms LogicUnity.CrossRepo.PlainMeas.short_first
#print axioms LogicUnity.CrossRepo.PlainMeas.measure_stationary
