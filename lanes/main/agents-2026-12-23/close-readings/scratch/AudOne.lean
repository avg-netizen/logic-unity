import LogicUnity.CrossRepo.RoadCrossRootMainPlainClaProof
/-! Second reading of `PlainLal`, `PlainCla` and the table of `close-a`. Scratch, not part of the library. -/
namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto NormalAt Closed closed_opow)
open MainCoitPart.Dir.Ale.Stages (WfI)
set_option autoImplicit false
universe u

/-- **Well-founded iterates from κ⁺ of L[V] on**, along every well-order, for each limit δ. No measure on all subsets is needed. (The table had this only as a part of `two_kappas`.) -/
theorem wf_long {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (hδ : Order.IsSuccLimit δ) (h : NormalFor V κ δ) (l : succL V κ ≤ δ) : WfIterates V κ δ := by
  intro K hK W _ _ N j hN
  have κδ := kap_of K hK
  have cl : Closed κ := MainCoitPart.Dir.Ale.closed_lim hδ κδ ((normal_iff _ _ _).mp h)
  have all (δ' : Ordinal.{u}) : NormalFor V κ δ' := (normal_iff _ _ _).mpr (MainCoitPart.Bnd.normal_plus cl ((normal_iff _ _ _).mp h) (by rw [← succL_eq V κ]; exact l) hδ.bot_lt δ')
  let ν : Cardinal.{u} := Order.succ (max ℵ₀ δ.card)
  have r : ν.IsRegular := isRegular_succ (le_max_left _ _)
  have big : ℵ₀ < ν := Order.lt_succ_of_le (le_max_left _ _)
  have δν : δ < ν.ord := lt_ord.mpr (Order.lt_succ_of_le (le_max_right _ _))
  have lν : Order.IsSuccLimit ν.ord := isSuccLimit_ord big.le
  obtain ⟨c, hc, t, hE, H⟩ := dataL lν (κδ.trans δν) (all ν.ord)
  obtain ⟨c', hc', t', hE', H'⟩ := dataL hδ κδ h
  haveI : WfI hE H W := by
    obtain ⟨K1, hK1, ex⟩ := limit_iterates_exist κ ν.ord V lν (κδ.trans δν) (all ν.ord)
    obtain ⟨N1, j1, hN1⟩ := ex W
    obtain ⟨-, i, -⟩ := toLim hc t hE H K1 hK1 hN1
    exact ⟨i.wf (iterates_wf κ V ν ν r le_rfl big (all _) K1 hK1 W N1 j1 hN1)⟩
  have w' : WfI hE' H' W := MainCoitPart.Dir.Ale.Low.wf_len hE H hE' H' (hc'.trans hc.symm) (by rw [t, t']; exact δν.le)
  obtain ⟨-, i, -⟩ := toLim hc' t' hE' H' K hK hN
  exact i.symm.wf w'.wf

/-- **`KappaFormPlus` without "κ is infinite"**: the hypothesis is not needed. -/
theorem kappa_form_plus' (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (l : succL V κ ≤ δ) (h : NormalFor V κ δ) : ∃ a : Ordinal.{u}, 0 < a ∧ κ = ω ^ (ω ^ a) := by
  rcases le_or_gt ω κ with k | k
  · exact kappa_form_plus κ δ V k l h
  exfalso
  obtain ⟨n, rfl⟩ := lt_omega0.mp k
  have em (R : Ordinal.{u} → Prop) (no : ∀ ξ < (n : Ordinal.{u}), ¬ R ξ) : cut (n : Ordinal.{u}) R = ∅ := (ZFSet.eq_empty _).mpr fun z hz => by
    obtain ⟨ξ, l, -, k⟩ := mem_cut.mp hz; exact no ξ l k
  rcases n with _ | n
  · have p : 0 < δ := by
      refine lt_of_lt_of_le (pos_iff_ne_zero.mpr fun e => ?_) l
      have ne : {e | ¬ HasMap V ((0 : ℕ) : Ordinal.{u}) e}.Nonempty := ⟨1, fun ⟨_, _, _, _, q⟩ => by
        obtain ⟨a, ha, -⟩ := q 0 one_pos
        rw [Nat.cast_zero] at ha; exact not_lt_zero ha⟩
      have := csInf_mem ne
      rw [show sInf _ = (0 : Ordinal.{u}) from e] at this
      refine this ⟨Order.succ 0, ∅, ?_, fun a y y' h => absurd h (ZFSet.notMem_empty _), fun ξ hξ => absurd hξ not_lt_zero⟩
      have := (MainCoitPart.Rel.ord_mem (V := V) (Order.succ 0) 0).mpr (Order.lt_succ 0)
      rw [L_eq]; rwa [Ordinal.toZFSet_zero] at this
    have m : (∅ : ZFSet.{u}) ∈ L V δ := by
      have := (MainCoitPart.Rel.ord_mem (V := V) δ 0).mpr p
      rw [L_eq]; rwa [Ordinal.toZFSet_zero] at this
    have e (R : Ordinal.{u} → Prop) := em R fun ξ l => absurd l (by rw [Nat.cast_zero]; exact not_lt_zero)
    have := h.ultra (fun _ => True) (by rw [e]; exact m)
    rw [e, e] at this
    exact this.elim h.empty h.empty
  · have := h.tail n (by exact_mod_cast Nat.lt_succ_self n)
    rw [em _ fun ξ l => not_lt.mpr (by rw [Nat.cast_succ, ← Order.succ_eq_add_one] at l; exact Order.lt_succ_iff.mp l)] at this
    exact h.empty this

/-- **`short_same_kappa` and `short_to_measure` belong to different cases.** If κ < κ', κ' has a normal measure on all its subsets and |δ| ≤ |κ|, then δ < κ': so the bound δ < κ' is no restriction for a short
first level. (θ is a cardinal.) -/
theorem short_below {κ δ : Ordinal.{u}} {θ : Cardinal.{u}} (l : κ < θ.ord) (s : δ.card ≤ κ.card) : δ < θ.ord := lt_ord.mpr (s.trans_lt (lt_ord.mp l))

end LogicUnity.CrossRepo.PlainMeas
open LogicUnity.CrossRepo.PlainMeas in
#print axioms wf_long
open LogicUnity.CrossRepo.PlainMeas in
#print axioms kappa_form_plus'
