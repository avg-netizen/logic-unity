import LogicUnity.CrossRepo.RoadOneMeasureShortClub

/-!
# Recursion along the ordinals inside L[V]

`rec_mem`: S(σ, p) is a relation of an ordinal σ and an element p of B, and S(σ, ·) is given by one bounded formula from four parameters w, σ and the part of S below σ. For w, B ∈ L_a[V] the set of
the pairs (σ, p) with σ < ρ and S(σ, p) is in L_{a+ρ+ω}[V], for every V. At a limit ρ the parts below ρ are found by their property, as for the division in `RoadCrossRootMainCoitClaMul`.

`nat_eqn`: the form of the equation for a recursion along ω.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Inside
open Cardinal Ordinal Set
open MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale

set_option autoImplicit false

universe u

/-- The part of S below ρ, as a set. -/
noncomputable def rg (S : Ordinal.{u} → ZFSet.{u} → Prop) (B : ZFSet.{u}) (ρ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ σ < ρ, ∃ p ∈ B, z = ZFSet.pair σ.toZFSet p ∧ S σ p) (ZFSet.prod ρ.toZFSet B)

theorem mem_rg {S : Ordinal.{u} → ZFSet.{u} → Prop} {B z : ZFSet.{u}} {ρ : Ordinal.{u}} : z ∈ rg S B ρ ↔ ∃ σ < ρ, ∃ p ∈ B, z = ZFSet.pair σ.toZFSet p ∧ S σ p := by
  rw [rg, ZFSet.mem_sep]
  exact ⟨fun h => h.2, fun ⟨σ, h, p, hp, e, k⟩ => ⟨e ▸ ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr h, hp⟩, σ, h, p, hp, e, k⟩⟩

theorem pair_rg {S : Ordinal.{u} → ZFSet.{u} → Prop} {B p : ZFSet.{u}} {ρ σ : Ordinal.{u}} : ZFSet.pair σ.toZFSet p ∈ rg S B ρ ↔ σ < ρ ∧ p ∈ B ∧ S σ p := by
  rw [mem_rg]
  constructor
  · rintro ⟨σ', h, p', hp, e, k⟩
    obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.mp e
    obtain rfl := Ordinal.toZFSet_injective e1
    exact ⟨h, hp, k⟩
  · rintro ⟨h, hp, k⟩; exact ⟨σ, h, p, hp, rfl, k⟩

/-- g is the part below τ. -/
def Part (Q : Set ZFSet.{u} → (Fin 7 → ZFSet.{u}) → Prop) (V : Set ZFSet.{u}) (w : Fin 4 → ZFSet.{u}) (B τ g : ZFSet.{u}) : Prop :=
  (∀ z ∈ g, ∃ σ ∈ τ, ∃ p ∈ B, z = ZFSet.pair σ p) ∧ ∀ σ ∈ τ, ∀ p ∈ B, (ZFSet.pair σ p ∈ g ↔ Q V ![w 0, w 1, w 2, w 3, p, σ, g])

theorem uf_part {Q : Set ZFSet.{u} → (Fin 7 → ZFSet.{u}) → Prop} (hQ : Uf 7 Q) : Uf.{u} 7 fun V v => Part Q V ![v 0, v 1, v 2, v 3] (v 4) (v 5) (v 6) := by
  unfold Part
  uf
  exact hQ.sub (F := ![fun v => v 0, fun v => v 1, fun v => v 2, fun v => v 3, fun v => v 8, fun v => v 7, fun v => v 6]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩) |>.congr fun V v => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

variable {S : Ordinal.{u} → ZFSet.{u} → Prop} {Q : Set ZFSet.{u} → (Fin 7 → ZFSet.{u}) → Prop} {w : Fin 4 → ZFSet.{u}} {B : ZFSet.{u}}

/-- The equation of the recursion. -/
def Eqn (Q : Set ZFSet.{u} → (Fin 7 → ZFSet.{u}) → Prop) (V : Set ZFSet.{u}) (w : Fin 4 → ZFSet.{u}) (B : ZFSet.{u}) (S : Ordinal.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ σ g, (∀ σ' < σ, ∀ p ∈ B, (ZFSet.pair σ'.toZFSet p ∈ g ↔ S σ' p)) → ∀ p ∈ B, (S σ p ↔ Q V ![w 0, w 1, w 2, w 3, p, σ.toZFSet, g])

theorem part_sound {V : Set ZFSet.{u}} (h : Eqn Q V w B S) {τ : Ordinal.{u}} {g : ZFSet.{u}} (hg : Part Q V w B τ.toZFSet g) (σ : Ordinal.{u}) : σ < τ → ∀ p ∈ B, (ZFSet.pair σ.toZFSet p ∈ g ↔ S σ p) := by
  induction σ using WellFoundedLT.induction with
  | ind σ ih =>
    intro l p hp
    rw [hg.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) p hp, h σ g (fun σ' h' => ih σ' h' (h'.trans l)) p hp]

theorem part_rg {V : Set ZFSet.{u}} (h : Eqn Q V w B S) (τ : Ordinal.{u}) : Part Q V w B τ.toZFSet (rg S B τ) := by
  refine ⟨fun z hz => ?_, fun s hs p hp => ?_⟩
  · obtain ⟨σ, l, p, hp, rfl, -⟩ := mem_rg.mp hz
    exact ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, p, hp, rfl⟩
  · obtain ⟨σ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hs
    rw [pair_rg, ← h σ (rg S B τ) (fun σ' h' p' hp' => pair_rg.trans ⟨fun k => k.2.2, fun k => ⟨h'.trans l, hp', k⟩⟩) p hp]
    exact ⟨fun k => k.2.2, fun k => ⟨l, hp, k⟩⟩

/-- **Recursion along the ordinals stays inside L[V].** -/
theorem rec_mem {V : Set ZFSet.{u}} (hQ : Uf 7 Q) (h : Eqn Q V w B S) {a : Ordinal.{u}} (hw : ∀ i, w i ∈ Lev V a) (hB : B ∈ Lev V a) (ρ : Ordinal.{u}) : rg S B ρ ∈ Lev V (a + ρ + ω) := by
  induction ρ using WellFoundedLT.induction with
  | ind ρ ih =>
    have lim : Order.IsSuccLimit (a + ρ + ω) := isSuccLimit_add _ isSuccLimit_omega0
    haveI : Fact (Order.IsSuccLimit (a + ρ + ω)) := ⟨lim⟩
    have la : a ≤ a + ρ + ω := le_self_add.trans le_self_add
    have mw := fun i => lev_mono la (hw i)
    have mB := lev_mono la hB
    rcases Ordinal.zero_or_succ_or_isSuccLimit ρ with rfl | ⟨ζ, rfl⟩ | lρ
    · rw [show rg S B 0 = ∅ from (ZFSet.eq_empty _).mpr fun z hz => by obtain ⟨ζ, h, -⟩ := mem_rg.mp hz; exact not_lt_zero h]
      exact (BF.emp (k := 0)).into (v := Fin.elim0) fun i => i.elim0
    · have e : a + Order.succ ζ + ω = a + ζ + ω := by
        rw [Order.succ_eq_add_one, add_assoc, add_assoc, one_add_omega0, add_assoc]
      have h1 : rg S B ζ ∈ Lev V (a + Order.succ ζ + ω) := by rw [e]; exact ih ζ (Order.lt_succ ζ)
      have mζ : ζ.toZFSet ∈ Lev V (a + Order.succ ζ + ω) := (ord_mem _ _).mpr ((le_add_self.trans_lt (lt_add_of_pos_right _ omega0_pos)).trans_eq e.symm)
      have h2 : ZFSet.sep (fun p => Q V ![w 0, w 1, w 2, w 3, p, ζ.toZFSet, rg S B ζ]) B ∈ Lev V (a + Order.succ ζ + ω) := by
        refine set_mem (P := fun p => Q V ![w 0, w 1, w 2, w 3, p, ζ.toZFSet, rg S B ζ]) ?_ mB
        refine ((hQ.bq (V := V) (δ := a + Order.succ ζ + ω)).comp (F := ![fun _ => w 0, fun _ => w 1, fun _ => w 2, fun _ => w 3, fun v => v 0, fun _ => ζ.toZFSet, fun _ => rg S B ζ]) fun i => ?_).congr fun v => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
        fin_cases i
        · exact BF.cst (mw 0)
        · exact BF.cst (mw 1)
        · exact BF.cst (mw 2)
        · exact BF.cst (mw 3)
        · exact BF.vr' ⟨0, fun _ => rfl⟩
        · exact BF.cst mζ
        · exact BF.cst h1
      rw [show rg S B (Order.succ ζ) = rg S B ζ ∪ im (fun p => ZFSet.pair ζ.toZFSet p) (ZFSet.sep (fun p => Q V ![w 0, w 1, w 2, w 3, p, ζ.toZFSet, rg S B ζ]) B) from ZFSet.ext fun z => by
        have eq (p : ZFSet.{u}) (hp : p ∈ B) := h ζ (rg S B ζ) (fun σ' h' p' hp' => pair_rg.trans ⟨fun k => k.2.2, fun k => ⟨h', hp', k⟩⟩) p hp
        rw [ZFSet.mem_union, mem_rg, mem_rg, mem_im]
        constructor
        · rintro ⟨σ, l, p, hp, rfl, k⟩
          rcases (Order.lt_succ_iff.mp l).lt_or_eq with l | rfl
          · exact .inl ⟨σ, l, p, hp, rfl, k⟩
          · exact .inr ⟨p, ZFSet.mem_sep.mpr ⟨hp, (eq p hp).mp k⟩, rfl⟩
        · rintro (⟨σ, l, p, hp, rfl, k⟩ | ⟨p, hp, rfl⟩)
          · exact ⟨σ, l.trans (Order.lt_succ ζ), p, hp, rfl, k⟩
          · obtain ⟨hp, k⟩ := ZFSet.mem_sep.mp hp
            exact ⟨ζ, Order.lt_succ ζ, p, hp, rfl, (eq p hp).mpr k⟩]
      exact (BF.uni (k := 0) (.cst h1) (BF.im (h := fun _ p => ZFSet.pair ζ.toZFSet p) (.cst h2) (.pair (.cst mζ) (.vr' ⟨0, fun _ => rfl⟩)))).into (v := Fin.elim0) fun i => i.elim0
    · have ll : Order.IsSuccLimit (a + ρ) := isSuccLimit_add _ lρ
      have l1 : a + ρ < a + ρ + ω := lt_add_of_pos_right _ omega0_pos
      have mX : bx V (a + ρ) ∈ Lev V (a + ρ + ω) := lev_mono (lim.succ_lt l1).le (bx_mem V _)
      have mρ : ρ.toZFSet ∈ Lev V (a + ρ + ω) := (ord_mem _ _).mpr (le_add_self.trans_lt l1)
      let P (z : ZFSet.{u}) : Prop := ∃ g ∈ bx V (a + ρ), ∃ τ ∈ ρ.toZFSet, Part Q V w B τ g ∧ z ∈ g
      have hP : Bq V (a + ρ + ω) 1 fun v => P (v 0) := by
        have : Uf.{u} 8 fun V v => ∃ g ∈ v 1, ∃ τ ∈ v 2, Part Q V ![v 3, v 4, v 5, v 6] (v 7) τ g ∧ v 0 ∈ g := by
          uf
          exact (uf_part hQ).sub (F := ![fun v => v 3, fun v => v 4, fun v => v 5, fun v => v 6, fun v => v 7, fun v => v 9, fun v => v 8]) (fun i => by fin_cases i <;> exact ⟨_, fun _ => rfl⟩)
        have ew : w = ![w 0, w 1, w 2, w 3] := funext fun i => by fin_cases i <;> rfl
        refine ((this.bq (V := V) (δ := a + ρ + ω)).comp (F := ![fun v => v 0, fun _ => bx V (a + ρ), fun _ => ρ.toZFSet, fun _ => w 0, fun _ => w 1, fun _ => w 2, fun _ => w 3, fun _ => B]) fun i => by
          fin_cases i
          · exact BF.vr' ⟨0, fun _ => rfl⟩
          · exact BF.cst mX
          · exact BF.cst mρ
          · exact BF.cst (mw 0)
          · exact BF.cst (mw 1)
          · exact BF.cst (mw 2)
          · exact BF.cst (mw 3)
          · exact BF.cst mB).congr fun v => ?_
        change P (v 0) ↔ ∃ g ∈ bx V (a + ρ), ∃ τ ∈ ρ.toZFSet, Part Q V ![w 0, w 1, w 2, w 3] B τ g ∧ v 0 ∈ g
        rw [← ew]
      have := set_mem hP mX
      convert this using 1
      ext z
      rw [ZFSet.mem_sep, mem_rg]
      constructor
      · rintro ⟨σ, l, p, hp, rfl, k⟩
        have hs := lρ.succ_lt l
        have hg : rg S B (Order.succ σ) ∈ Lev V (a + ρ) := by
          refine lev_mono ?_ (ih _ hs)
          rw [add_assoc]
          exact (add_le_add_iff_left a).mpr (add_om hs lρ)
        have mz : ZFSet.pair σ.toZFSet p ∈ rg S B (Order.succ σ) := pair_rg.mpr ⟨Order.lt_succ σ, hp, k⟩
        exact ⟨mem_bx.mpr (lev_transitive _ _ hg _ mz), _, mem_bx.mpr hg, _, Ordinal.toZFSet_mem_toZFSet_iff.mpr hs, part_rg h _, mz⟩
      · rintro ⟨-, g, -, t, ht, hg, hz⟩
        obtain ⟨τ, lτ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ht
        obtain ⟨s, hs, p, hp, rfl⟩ := hg.1 z hz
        obtain ⟨σ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hs
        exact ⟨σ, l.trans lτ, p, hp, rfl, (part_sound h hg σ l p hp).mp hz⟩

/-- **Recursion along ω.** T(0, ·) is given by Z, and T(n+1, ·) by N from the set of the pairs (n, p) with T(n, p). -/
theorem nat_eqn {V : Set ZFSet.{u}} {T : ℕ → ZFSet.{u} → Prop} {Z : ZFSet.{u} → Prop} {N : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hQ : ∀ p σ g, Q V ![w 0, w 1, w 2, w 3, p, σ, g] ↔ (∀ z ∈ σ, False) ∧ Z p ∨ ∃ τ ∈ σ, (∀ z ∈ σ, z ∈ τ ∨ z = τ) ∧ N τ g p)
    (hz : ∀ p ∈ B, (T 0 p ↔ Z p)) (hs : ∀ (n : ℕ) g, (∀ p ∈ B, (ZFSet.pair (n : Ordinal.{u}).toZFSet p ∈ g ↔ T n p)) → ∀ p ∈ B, (T (n+1) p ↔ N (n : Ordinal.{u}).toZFSet g p))
    (hn : ∀ τ g p, (∀ p ∈ B, ¬ ZFSet.pair τ p ∈ g) → ¬ N τ g p) : Eqn Q V w B fun σ p => ∃ n : ℕ, σ = n ∧ T n p := by
  intro σ g hg p hp
  rw [hQ]
  have top {σ τ : Ordinal.{u}} (l : τ < σ) (k : ∀ z ∈ σ.toZFSet, z ∈ τ.toZFSet ∨ z = τ.toZFSet) : σ = Order.succ τ := by
    refine le_antisymm (not_lt.mp fun q => ?_) (Order.succ_le_of_lt l)
    rcases k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr q) with h | h
    · exact lt_asymm (Order.lt_succ τ) (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
    · exact (Order.lt_succ τ).ne' (Ordinal.toZFSet_injective h)
  constructor
  · rintro ⟨n, rfl, k⟩
    cases n with
    | zero => exact .inl ⟨fun z hz => by obtain ⟨o, h, -⟩ := Ordinal.mem_toZFSet_iff.mp hz; exact not_lt_zero (h.trans_eq Nat.cast_zero), (hz p hp).mp k⟩
    | succ n =>
      have l : (n : Ordinal.{u}) < ((n+1 : ℕ) : Ordinal.{u}) := Nat.cast_lt.mpr (Nat.lt_succ_self n)
      refine .inr ⟨_, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, fun z hz => ?_, (hs n g (fun p hp => (hg _ l p hp).trans ⟨fun ⟨n', e, h⟩ => Nat.cast_injective e ▸ h, fun h => ⟨n, rfl, h⟩⟩) p hp).mp k⟩
      obtain ⟨o, h, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [Nat.cast_succ, ← Order.succ_eq_add_one] at h
      rcases (Order.lt_succ_iff.mp h).lt_or_eq with h | rfl
      · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
      · exact .inr rfl
  · rintro (⟨h, k⟩ | ⟨t, ht, h, k⟩)
    · have : σ = 0 := by
        by_contra q
        exact h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (pos_iff_ne_zero.mpr q))
      exact ⟨0, this.trans Nat.cast_zero.symm, (hz p hp).mpr k⟩
    · obtain ⟨τ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ht
      by_cases q : ∃ n : ℕ, τ = n
      · obtain ⟨n, rfl⟩ := q
        refine ⟨n+1, by rw [Nat.cast_succ, ← Order.succ_eq_add_one]; exact top l h, ?_⟩
        exact (hs n g (fun p hp => (hg _ l p hp).trans ⟨fun ⟨n', e, h⟩ => Nat.cast_injective e ▸ h, fun h => ⟨n, rfl, h⟩⟩) p hp).mpr k
      · exact absurd k (hn _ g p fun p hp hh => q (((hg _ l p hp).mp hh).imp fun n h => h.1))

end LogicUnity.CrossRepo.PlainMeas.Inside

#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.rec_mem
#print axioms LogicUnity.CrossRepo.PlainMeas.Inside.nat_eqn
