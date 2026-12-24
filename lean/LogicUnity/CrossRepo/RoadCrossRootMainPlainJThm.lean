import LogicUnity.CrossRepo.RoadCrossRootMainPlainJLev
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMoreProof

/-!
# Uniqueness from κ⁺ and condensation for the levels J

`one_measure_J`, `condensation_J`. The first needs that the levels J_β[V] below δ depend only on the part of V in J_δ[V] (`kj_local`). The second needs that the ordinal d of the collapse satisfies
ω·d = d (`collapse_closed`): the closed ordinals are unbounded in d, because the bounded formula that recognises levels gives a closed ordinal above each ordinal of the collapse.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Ordinal Cardinal

set_option autoImplicit false

universe u

/-! ### Ordinals -/

theorem omega_mul_of_opow {δ : Ordinal.{u}} (h : ω ^ δ = δ) : ω * δ = δ := by
  obtain ⟨l, -⟩ := eps_form h
  have w : ω ≤ δ := omega0_le_of_isSuccLimit l
  calc ω * δ = ω ^ (1 : Ordinal.{u}) * ω ^ δ := by rw [opow_one, h]
    _ = ω ^ (1 + δ) := (opow_add _ _ _).symm
    _ = δ := by rw [one_add_of_omega0_le w, h]

theorem omega_mul_plus {κ : Ordinal.{u}} (h : ω ≤ κ) : ω * (Order.succ κ.card).ord = (Order.succ κ.card).ord :=
  omega_mul_of_opow (card_eps (lt_of_le_of_lt (by rw [← card_omega0]; exact card_le_card h) (Order.lt_succ _)))

/-! ### Uniqueness -/

theorem normalIn_L {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} : NormalFor V κ δ ↔ NormalIn V (L V δ) κ :=
  ⟨fun h => ⟨h.sub, h.empty, h.inter, h.ultra, h.tail, h.normal⟩, fun h => ⟨h.sub, h.empty, h.inter, h.ultra, h.tail, h.normal⟩⟩

theorem normalIn_J {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (hδ : ω * δ = δ) : NormalIn V (J V δ) κ ↔ NormalFor V κ δ := by
  rw [levels_agree V δ hδ, normalIn_L]

namespace Jh

/-- Terms have the same values for V and V' as long as the values stay in a class W on which V and V' agree. -/
theorem val_local {V V' W : Set ZFSet.{u}} (N : Nice V W) (e : ∀ y ∈ W, y ∈ V ↔ y ∈ V') {t : Tm.{u}} {P : ZFSet.{u} → Prop} (cl : ∀ t, Cst P t → ∀ s ∈ W, val V t s ∈ W) (c : Cst P t) :
    ∀ s ∈ W, val V t s = val V' t s := by
  induction t with
  | con a => exact fun s _ => rfl
  | op o =>
    intro s hs
    cases o with
    | cap => ext z; exact ZFSet.mem_sep.trans ((and_congr_right fun hz => e z (N.tr _ hs _ hz)).trans ZFSet.mem_sep.symm)
    | _ => rfl
  | cmp t t' ih ih' =>
    intro s hs
    change val V t (val V t' s) = val V' t (val V' t' s)
    rw [← ih' c.2 s hs]; exact ih c.1 _ (cl t' c.2 s hs)
  | frk t t' ih ih' =>
    intro s hs
    change ZFSet.pair _ _ = ZFSet.pair _ _
    rw [ih c.1 s hs, ih' c.2 s hs]
  | uni t ih =>
    intro s hs
    ext z
    refine mem_big.trans (Iff.trans (exists_congr fun y => and_congr_right fun hy => ?_) mem_big.symm)
    rw [ih c _ (N.pair (N.tr _ (N.ps hs).1 _ hy) (N.ps hs).2)]

/-- **The levels below δ depend only on the part of V in J_δ[V].** -/
theorem kj_local {V V' : Set ZFSet.{u}} {δ : Ordinal.{u}} (g : LL δ) (e : ∀ y ∈ Kj V δ, y ∈ V ↔ y ∈ V') : ∀ β ≤ δ, Kj V β = Kj V' β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ
    ext y
    rw [mem_Kj, mem_Kj]
    refine exists_congr fun γ => and_congr_right fun hγ => ?_
    have l := hγ.trans_le hβ
    rw [← ih γ hγ l.le]
    obtain ⟨u, hu⟩ := kj_sets V γ
    rw [rudcl_iff hu, rudcl_iff hu]
    have N := (hi_J V).nice g.lim
    have uW : u ∈ Kj V δ := (hi_J V).mono (Order.succ_le_of_lt l) ((sys_J V).self hu)
    have low {t : Tm.{u}} (c : Cst (fun a => a ∈ u ∨ a = u) t) : Cst (fun a => a ∈ Kj V δ) t := c.mono fun a k => k.elim (N.tr _ uW a) fun e => e ▸ uW
    refine exists_congr fun t => and_congr_right fun c => ?_
    rw [val_local N e (P := fun a => a ∈ u ∨ a = u) (fun t c s hs => val_mem (hi_J V) g (.cmp t (.con s)) ⟨low c, hs⟩) c ∅ N.emp]
end Jh

/-- For κ < ω the hypothesis "normal at κ⁺" leaves only V = ∅. -/
theorem fin_normal {κ : Ordinal.{u}} {V : Set ZFSet.{u}} (l : κ < ω) (h : ∀ x ∈ V, x ⊆ κ.toZFSet) (h0 : ∅ ∉ V) (t : ∀ α < κ, cut κ (fun ξ => α < ξ) ∈ V) : V = ∅ := by
  obtain ⟨n, rfl⟩ := lt_omega0.mp l
  rcases n with _ | n
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => h0 ?_
    have : x = ∅ := (ZFSet.eq_empty x).mpr fun y hy => by simpa using h x hx hy
    exact this ▸ hx
  · refine absurd (t n (by exact_mod_cast n.lt_succ_self)) fun k => h0 ?_
    have : cut ((n+1 : ℕ) : Ordinal.{u}) (fun ξ => (n : Ordinal.{u}) < ξ) = ∅ := (ZFSet.eq_empty _).mpr fun y hy => by
      obtain ⟨ξ, h1, -, h2⟩ := mem_cut.mp hy
      rw [Nat.cast_succ, Order.lt_add_one_iff] at h1
      exact absurd h2 (not_lt.mpr h1)
    exact this ▸ k

theorem one_measure_J : OneMeasureJ.{u} := by
  intro κ V V' h h'
  rcases lt_or_ge κ ω with l | l
  · rw [fin_normal l h.sub h.empty h.tail, fin_normal l h'.sub h'.empty h'.tail]
    exact fun γ => ⟨rfl, fun y _ => Iff.rfl⟩
  have hp := omega_mul_plus l
  have key := one_measure_plus κ V V' ((normalIn_J hp).mp h) ((normalIn_J hp).mp h')
  intro γ
  -- a closed ordinal above γ
  let δ : Ordinal.{u} := ω ^ (ω : Ordinal.{u}) * Order.succ γ
  have p : 0 < ω ^ (ω : Ordinal.{u}) := opow_pos _ omega0_pos
  have hδ : ω * δ = δ := by
    change ω * (ω ^ (ω : Ordinal.{u}) * _) = ω ^ (ω : Ordinal.{u}) * _
    rw [← mul_assoc]; congr 1
    calc ω * ω ^ (ω : Ordinal.{u}) = ω ^ (1 : Ordinal.{u}) * ω ^ (ω : Ordinal.{u}) := by rw [opow_one]
      _ = ω ^ (ω : Ordinal.{u}) := by rw [← opow_add, one_add_omega0]
  have δ0 : 0 < δ := mul_pos p (Order.bot_lt_succ γ)
  have lγ : γ ≤ δ := (Order.le_succ γ).trans (le_mul_right _ p)
  have g : Jh.LL δ := by have := Jh.LL_mul δ0; rwa [mul_assoc, hδ, hδ] at this
  have eL : Jh.Kj V δ = L V δ := by rw [Jh.kj_eq V hδ, L_eq]
  have e : ∀ y ∈ Jh.Kj V δ, y ∈ V ↔ y ∈ V' := by rw [eL]; exact (key δ).2
  exact ⟨Jh.kj_local g e γ lγ, fun y hy => e y ((Jh.hi_J V).mono lγ hy)⟩

/-! ### Condensation -/

open MainCoitPart (Bd Fm ZV Closed Ample) in
open MainCoitPart.Rel (Lev lev_transitive lev_mono ord_mem) in
open MainCoitPart.Stg (Sub1 mos mos_low mem_mos mos_sat exists_levF) in
/-- **The closed ordinals are unbounded in the ordinal of the collapse.** -/
theorem collapse_closed {V X : Set ZFSet.{u}} {κ δ d : Ordinal.{u}} (h : Sub1 V (Lev V δ) X) (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) (hκ : ∀ a ≤ κ, a.toZFSet ∈ X) (hδ : Ample δ) (κδ : κ < δ)
    (main : ∀ z, z ∈ Lev V d ↔ ∃ x ∈ X, mos X x = z) : ∀ o < d, ∃ D, o < D ∧ D < d ∧ Closed D := by
  intro o ho
  obtain ⟨Θ, hΘ⟩ := exists_levF.{u}
  obtain ⟨so, co⟩ := hΘ V κ hV
  have L : Order.IsSuccLimit δ := (hδ.closed (pos_of_gt κδ)).limit
  have ek : mos X κ.toZFSet = κ.toZFSet := mos_low hκ (hκ κ le_rfl) fun _ h => h
  obtain ⟨x, hx, ex⟩ := (main _).mp ((ord_mem d o).mpr ho)
  obtain ⟨b, hb, xb⟩ := MainCoitPart.lev_lt L (h.1 hx)
  obtain ⟨D, h1, h2, w, hw, k⟩ := co δ hδ κδ b hb
  have k := k x (lev_mono h1.le xb)
  obtain ⟨-, D₀, T₀, e0, -, l0, m0, -, s0⟩ := so _ _ _ k
  have Dw : D.toZFSet ∈ w := by
    obtain rfl := Ordinal.toZFSet_injective e0
    exact (so _ _ _ k).1 _ m0 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l0)
  have B : Bd.{u+1} 4 fun S x => Θ.Sat S ![x 0, x 3, x 1, x 2] := (Bd.rename (Q := fun S x => Θ.Sat S x) ⟨Θ, fun _ _ => Iff.rfl⟩ ![0, 3, 1, 2]).congr fun S x =>
    iff_of_eq (congrArg _ (funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩⟩)))
  obtain ⟨w', w1, d', d1, d2⟩ := h.wit (Q := fun S x => ∃ d, S.E d (x 2) ∧ Θ.Sat S ![x 0, d, x 1, x 2]) (Bd.ex (Q := fun S x d => Θ.Sat S ![x 0, d, x 1, x 2]) ⟨2, fun _ _ => rfl⟩ B)
    ![x, κ.toZFSet] (Fin.forall_fin_two.mpr ⟨hx, hκ κ le_rfl⟩) ⟨w, hw, D.toZFSet, Dw, k⟩
  obtain ⟨d', d3, d4, d5⟩ := h.wit (Q := fun S x => S.E (x 3) (x 2) ∧ Θ.Sat S ![x 0, x 3, x 1, x 2]) ((Bd.mem ⟨3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩).and B)
    ![x, κ.toZFSet, w'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_two.mpr ⟨hκ κ le_rfl, w1⟩⟩) ⟨d', lev_transitive δ _ (h.1 w1) _ d1, d1, d2⟩
  have d5 : Θ.Sat (ZV V) ![x, d', κ.toZFSet, w'] := d5
  have := (mos_sat h hV hκ Θ ![x, d', κ.toZFSet, w'] (Fin.forall_fin_succ.mpr ⟨hx, Fin.forall_fin_succ.mpr ⟨d3, Fin.forall_fin_two.mpr ⟨hκ κ le_rfl, w1⟩⟩⟩)).mpr d5
  have e : (fun i => mos X (![x, d', κ.toZFSet, w'] i)) = ![mos X x, mos X d', κ.toZFSet, mos X w'] :=
    funext (Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_succ.mpr ⟨rfl, Fin.forall_fin_two.mpr ⟨ek, rfl⟩⟩⟩)
  rw [e] at this
  obtain ⟨-, D', T', -, c, l, m1, m2, -⟩ := so _ _ _ this
  rw [ex, ord_mem] at m2
  obtain ⟨y, -, y1, y2⟩ := mem_mos.mp m1
  exact ⟨D', m2, l.trans ((ord_mem d T').mp ((main _).mpr ⟨y, y1, y2⟩)), c⟩

theorem condensation_J : CondensationJ.{u} := by
  intro κ δ V X hδ κδ hV sX hκ wit
  have t : MainCoitPart.Rel.Trans' (L V δ) := by rw [L_eq]; exact MainCoitPart.Rel.lev_transitive δ
  have eJ := levels_agree V δ (omega_mul_of_opow hδ)
  have key : ∀ Y, J V δ = Y → X ⊆ Y ∧ ∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → ∀ v : Fin n → (on Y V).M, (∀ i, (v i).1 ∈ X) →
      (∃ y, Sat (on Y V) φ (Fin.snoc v y)) → ∃ y, y.1 ∈ X ∧ Sat (on Y V) φ (Fin.snoc v y) := by rintro _ rfl; exact ⟨sX, wit⟩
  obtain ⟨sX, wit⟩ := key _ eJ
  -- the elements of X as a part with witnesses, as in the proof of `condensation`
  have s1 : MainCoitPart.Stg.Sub1 V (L V δ) X := by
    refine ⟨sX, fun n ψ v hv ⟨y, hy, k⟩ => ?_⟩
    obtain ⟨φ, b, e⟩ := bd_of ψ
    let v' : Fin n → (on (L V δ) V).M := fun i => ⟨v i, sX (hv i)⟩
    have q (z : (on (L V δ) V).M) : Sat (on (L V δ) V) φ (Fin.snoc v' z) ↔ ψ.Sat (MainCoitPart.ZV V) (Fin.snoc v z.1 : Fin (n+1) → ZFSet.{u}) := by
      refine (e (on (L V δ) V) _).trans ((MainCoitPart.Stg.trans_sat t ψ _).trans (iff_of_eq (congrArg _ (funext fun i => ?_))))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact (congrArg Subtype.val (Fin.snoc_last (α := fun _ => (on (L V δ) V).M) z v')).trans (Fin.snoc_last (α := fun _ => ZFSet.{u}) z.1 v).symm
      · exact (congrArg Subtype.val (Fin.snoc_castSucc (α := fun _ => (on (L V δ) V).M) z v' i)).trans (Fin.snoc_castSucc (α := fun _ => ZFSet.{u}) z.1 v i).symm
    obtain ⟨z, hz, k'⟩ := wit n φ b v' hv ⟨⟨y, hy⟩, (q ⟨y, hy⟩).mpr k⟩
    exact ⟨z.1, hz, (q z).mp k'⟩
  rw [L_eq] at s1
  obtain ⟨d, h1, h2, h3, main, i, -, h4, h5⟩ := MainCoitPart.Stg.condensation s1 hV hκ (ample_of hδ) κδ
  have hd : ω * d = d := by
    refine le_antisymm ((mul_le_iff_of_isSuccLimit h3).mpr fun o ho => ?_) (le_mul_right _ omega0_pos)
    obtain ⟨D, o1, o2, c⟩ := collapse_closed s1 hV hκ (ample_of hδ) κδ main o ho
    obtain ⟨a, a0, rfl⟩ := MainCoitPart.closed_opow.mp c
    have w : (1 : Ordinal.{u}) + ω ^ a = ω ^ a := one_add_of_omega0_le (left_le_opow _ a0)
    calc ω * o ≤ ω * ω ^ (ω ^ a) := by gcongr
      _ = ω ^ (1 : Ordinal.{u}) * ω ^ (ω ^ a) := by rw [opow_one]
      _ = ω ^ (ω ^ a) := by rw [← opow_add, w]
      _ ≤ d := o2.le
  refine ⟨d, h1, h2, hd, ?_⟩
  have key : ∀ Y, Y = MainCoitPart.Rel.Lev V d → ∃ i : (on X V).M → (on Y V).M, IsIso i ∧ (∀ x, x.1 ⊆ κ.toZFSet → (i x).1 = x.1) ∧
      ∀ Y ⊆ X, (∀ x ∈ Y, ∀ y ∈ x, y ∈ Y) → ∀ x, x.1 ∈ Y → (i x).1 = x.1 := by
    rintro _ rfl
    exact ⟨i.e, iso_of (S := on X V) (T := on (MainCoitPart.Rel.Lev V d) V) i, h4, fun Y s t => h5 Y t s⟩
  exact key _ ((levels_agree V d hd).trans (L_eq V d))

end LogicUnity.CrossRepo.PlainMeas
