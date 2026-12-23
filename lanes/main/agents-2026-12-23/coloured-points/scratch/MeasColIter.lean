import MeasColGrid
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMemSet

/-!
# Limit ordinals and points in the iterates

`KI hE H I`: the elements of the image of κ in M_I, with membership as order; `kpt i`: the point κ_i. The colours of x are "x is a limit"
(`Der 1 x`, a property of the order alone) and "x is a point". `ki_grid`: these form a `Grid`, for every linear order I. So the names of
`RoadCrossRootMainMeasColGrid` are names in M_I. `der_unb`: below κ there are multiples of ω^k, for every k; `pt_const`: what has a solution
below κ has a solution below each point.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal
open Rel MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-- `Der k` inside a structure. -/
def Str.Dr (S : Str.{v}) : ℕ → S.M → Prop
  | 0, x => ∃ y, S.E y x ∧ y = y
  | k+1, x => (∃ y, S.E y x ∧ y = y) ∧ ∀ y, S.E y x → ∃ z, S.E z x ∧ (S.E y z ∧ S.Dr k z)

theorem bd_dr (k : ℕ) : ∀ {n : ℕ} {f : ∀ S : Str.{v}, (Fin n → S.M) → S.M}, Vr n f → Bd n fun S x => S.Dr k (f S x) := by
  have ne {n : ℕ} {f : ∀ S : Str.{v}, (Fin n → S.M) → S.M} (hf : Vr n f) : Bd n fun S x => ∃ y, S.E y (f S x) ∧ y = y :=
    Bd.ex (Q := fun S x y => y = y) hf (.eq .last .last)
  induction k with
  | zero => exact fun hf => ne hf
  | succ k ih =>
    intro n f hf
    exact (ne hf).and (Bd.all (Q := fun S x y => ∃ z, S.E z (f S x) ∧ (S.E y z ∧ S.Dr k z)) hf
      (Bd.ex (Q := fun S x z => S.E (x (Fin.last n)) z ∧ S.Dr k z) hf.up ((Bd.mem Vr.last.up .last).and (ih .last))))

theorem drZ {V : Set ZFSet.{u}} (k : ℕ) : ∀ a : Ordinal.{u}, (ZV V).Dr k a.toZFSet ↔ Der k a := by
  have ne (a : Ordinal.{u}) : (∃ y, (ZV V).E y a.toZFSet ∧ y = y) ↔ ∃ y, y < a := by
    constructor
    · rintro ⟨y, hy, -⟩; obtain ⟨b, hb, -⟩ := Ordinal.mem_toZFSet_iff.mp hy; exact ⟨b, hb⟩
    · rintro ⟨b, hb⟩; exact ⟨b.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hb, rfl⟩
  induction k with
  | zero => exact ne
  | succ k ih =>
    intro a
    refine and_congr (ne a) ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · obtain ⟨z, hz, l, d⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hy)
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact ⟨b, hb, Ordinal.toZFSet_mem_toZFSet_iff.mp l, (ih b).mp d⟩
    · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      obtain ⟨z, hz, l, d⟩ := h b hb
      exact ⟨z.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hz, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, (ih z).mpr d⟩

/-- Limits in the usual sense. -/
theorem der_one (a : Ordinal.{u}) : Der 1 a ↔ Order.IsSuccLimit a := by
  rw [show Der 1 a ↔ Lim a from Iff.rfl, lim_iff]
  exact ⟨fun h => ⟨fun m => h.1 (le_antisymm (m zero_le) zero_le), isSuccPrelimit_iff_omega0_dvd.mpr h.2⟩,
    fun h => ⟨h.ne_bot, isSuccPrelimit_iff_omega0_dvd.mp h.2⟩⟩

section Iterates
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {I : Type u} [LinearOrder I]

/-- Below κ and below each point: solutions of bounded conditions. -/
theorem pt_const {Q : ∀ S : Str.{u+1}, S.M → S.M → Prop} (hQ : Bd 2 fun S x => Q S (x 0) (x 1))
    (h : ∀ a < place c, ∃ b < place c, Q (ZV V) a.toZFSet b.toZFSet) (i : I) :
    ∀ x, SIter.mem hE H I x (SIter.pt hE H i) → ∃ y, SIter.mem hE H I y (SIter.pt hE H i) ∧ Q (siterS hE H I) x y := by
  let σ : PUnit.{u+1} → I := fun _ => i
  have hσ : StrictMono σ := fun a b l => absurd l (lt_irrefl _)
  let ρ : PEmpty.{u+1} → PUnit.{u+1} := fun x => x.elim
  have hρ : StrictMono ρ := fun a => a.elim
  have hl : ∀ a, ρ a < PUnit.unit := fun a => a.elim
  have el (p) := seed_elements hE H hρ hl (fun j => .inl rfl) p
  have key : ∀ x, SIter.mem hE H _ x (SIter.pt hE H PUnit.unit.{u+1}) → ∃ y, SIter.mem hE H _ y (SIter.pt hE H PUnit.unit) ∧ Q (siterS hE H PUnit.{u+1}) x y := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := (el x).mp hx
    obtain ⟨⟨z, hz⟩, rfl⟩ := (cst_bijective hE H PEmpty.{u+1}).2 q
    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ((cst_mem hE H _ _).mp hq)
    obtain ⟨b, hb, k⟩ := h a ha
    refine ⟨SIter.cst hE H _ ⟨b.toZFSet, below_lev hb⟩, (el _).mpr ⟨SIter.cst hE H _ ⟨b.toZFSet, below_lev hb⟩,
      (cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb), rfl⟩, ?_⟩
    obtain ⟨φ, e⟩ := hQ
    refine (e _ ![_, _]).mpr ((iff_of_eq (congrArg (φ.Sat _) ?_)).mp ((cst_sat hE H φ ![⟨_, hz⟩, ⟨b.toZFSet, below_lev hb⟩]).mpr ((e _ _).mp k)))
    funext i; fin_cases i <;> rfl
  have b : Bd.{u+1} 1 fun S p => ∀ x, S.E x (p 0) → ∃ y, S.E y (p 0) ∧ Q S x y :=
    Bd.all (Q := fun S p x => ∃ y, S.E y (p 0) ∧ Q S x y) ⟨0, fun _ _ => rfl⟩
      (Bd.ex (Q := fun S p y => Q S (p (Fin.last 1)) y) ⟨Fin.castSucc 0, fun _ _ => rfl⟩
        ((Bd.sub (Q := fun S x => Q S (x 0) (x 1)) hQ (f := ![fun _ x => x 1, fun _ x => x 2])
          (Fin.cases ⟨1, fun _ _ => rfl⟩ (Fin.cases ⟨2, fun _ _ => rfl⟩ fun i => i.elim0))).congr fun S x => Iff.rfl))
  exact (map_bd hE H hσ b fun _ => SIter.pt hE H PUnit.unit).mpr key

include hE H in
/-- **Below κ there are multiples of ω^k above every ordinal.** -/
theorem der_unb (k : ℕ) : ∀ a < place c, ∃ b < place c, a < b ∧ Der k b := by
  induction k with
  | zero => exact fun a ha => ⟨_, kap_nomax hE H ha, Order.lt_succ a, a, Order.lt_succ a⟩
  | succ k ih =>
    intro a ha
    have h1 := pt_const hE H (I := PUnit.{u+1}) (Q := fun S x y => S.E x y ∧ S.Dr k y)
      ((Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).and (bd_dr k ⟨1, fun _ _ => rfl⟩)) (fun a ha => by
        obtain ⟨b, hb, l, d⟩ := ih a ha
        exact ⟨b, hb, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, (drZ k b).mpr d⟩) PUnit.unit
    have h2 : (siterS hE H PUnit.{u+1}).Dr (k+1) (SIter.pt hE H PUnit.unit) := by
      obtain ⟨z, hz⟩ := (pt_lim hE H (PUnit.unit.{u+1})).1
      exact ⟨⟨z, hz, rfl⟩, h1⟩
    have h3 := (los_bd hE H (bd_dr (k+1) (n := 1) ⟨0, fun _ _ => rfl⟩) (I := PUnit.{u+1}) ![⟨fun s => (place (s PUnit.unit).1).toZFSet, 1, _, fun _ => PUnit.unit,
      sfun_coord ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2 0, rfl⟩]).mp h2
    -- constants are below the point
    have h4 : SIter.mem hE H PUnit.{u+1} (SIter.cst hE H _ ⟨a.toZFSet, below_lev ha⟩) (SIter.pt hE H PUnit.unit) :=
      (seed_elements hE H (σ := fun x : PEmpty.{u+1} => x.elim) (fun a => a.elim) (fun a => a.elim) (fun j => .inl rfl) _).mpr
        ⟨SIter.cst hE H _ ⟨a.toZFSet, below_lev ha⟩, (cst_mem hE H _ _).mpr (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha), rfl⟩
    obtain ⟨s, h5, h6⟩ := (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).ae_ne (AE.inter h3 h4)
    exact ⟨_, place_lt.mpr (s PUnit.unit).2, Ordinal.toZFSet_mem_toZFSet_iff.mp h6, (drZ (V := V) (k+1) _).mp h5⟩

/-- κ_i as an element of the image of κ. -/
noncomputable def kpt (i : I) : KI hE H I := ⟨SIter.pt hE H i, pt_kap hE H i⟩
theorem kpt_mono : StrictMono (kpt hE H (I := I)) := fun _ _ h => pt_lt hE H h

/-- Elements of elements of the image of κ. -/
def KI.mk' {x : KI hE H I} {y : SIter hE H I} (h : SIter.mem hE H I y x.1) : KI hE H I := ⟨y, ((siter_rich hE H).tr _ _ x.2 h).1⟩

theorem dr_ki (k : ℕ) : ∀ x : KI hE H I, (siterS hE H I).Dr k x.1 ↔ Der k x := by
  have ne (x : KI hE H I) : (∃ y, (siterS hE H I).E y x.1 ∧ y = y) ↔ ∃ y, y < x :=
    ⟨fun ⟨y, h, _⟩ => ⟨KI.mk' hE H h, h⟩, fun ⟨y, h⟩ => ⟨y.1, h, rfl⟩⟩
  induction k with
  | zero => exact ne
  | succ k ih =>
    refine fun x => and_congr (ne x) ⟨fun h y hy => ?_, fun h y hy => ?_⟩
    · obtain ⟨z, h1, h2, h3⟩ := h y.1 hy
      exact ⟨KI.mk' hE H h1, h1, h2, (ih _).mp h3⟩
    · obtain ⟨z, h1, h2, h3⟩ := h (KI.mk' hE H hy) hy
      exact ⟨z.1, h1, h2, (ih z).mpr h3⟩

theorem ex_sc (x : WithBot (KI hE H I)) : ∃ y : KI hE H I, x < y ∧ ∀ z : KI hE H I, x < z → y ≤ z := by
  have R := siter_rich hE H (I := I)
  induction x using WithBot.recBotCoe with
  | bot =>
    obtain ⟨o, ho, k⟩ := R.zero
    exact ⟨⟨o, ho⟩, WithBot.bot_lt_coe _, fun z _ => not_lt.mp fun l => k _ l⟩
  | coe x =>
    obtain ⟨y, hy, k⟩ := R.sc x.1 x.2
    refine ⟨⟨y, hy⟩, WithBot.coe_lt_coe.mpr ((k _).mpr (.inr rfl)), fun z l => not_lt.mp fun l' => ?_⟩
    have l := WithBot.coe_lt_coe.mp l
    rcases (k z.1).mp l' with h | h
    · exact lt_asymm l h
    · exact lt_irrefl _ (Subtype.ext h ▸ l)

theorem ex_nl (x : WithBot (KI hE H I)) : ∃ y : KI hE H I, x < y ∧ Der 1 y ∧ ∀ z : KI hE H I, x < z → Der 1 z → y ≤ z := by
  have v {n : ℕ} (i : Fin n) : Vr.{u+1} n fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  induction x using WithBot.recBotCoe with
  | bot =>
    obtain ⟨y, hy, d, k⟩ := kap_true hE H (I := I) (Q := fun S k => ∃ y, S.E y k ∧ (S.Dr 1 y ∧ ∀ z, S.E z y → ¬ S.Dr 1 z))
      (Bd.ex (Q := fun S x y => S.Dr 1 y ∧ ∀ z, S.E z y → ¬ S.Dr 1 z) (v 0) ((bd_dr 1 .last).and (Bd.all (Q := fun S x z => ¬ S.Dr 1 z) .last (bd_dr 1 .last).not))) (by
        obtain ⟨b, hb, -, d⟩ := der_unb hE H 1 0 (kap_pos hE H)
        let T : Set Ordinal.{u} := {b | Der 1 b}
        have hT : T.Nonempty := ⟨b, d⟩
        have m := csInf_mem hT
        refine ⟨(sInf T).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ((csInf_le' (show b ∈ T from d)).trans_lt hb), (drZ 1 _).mpr m, fun z hz k => ?_⟩
        obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        exact notMem_of_lt_csInf' he ((drZ 1 e).mp k))
    refine ⟨⟨y, hy⟩, WithBot.bot_lt_coe _, (dr_ki hE H 1 _).mp d, fun z _ hz => not_lt.mp fun l => k z.1 l ((dr_ki hE H 1 z).mpr hz)⟩
  | coe x =>
    obtain ⟨y, hy, ⟨l, d⟩, k⟩ := kap_true hE H (I := I) (Q := fun S k => ∀ x, S.E x k → ∃ y, S.E y k ∧ ((S.E x y ∧ S.Dr 1 y) ∧ ∀ z, S.E z y → S.E x z → ¬ S.Dr 1 z))
      (Bd.all (Q := fun S p x => ∃ y, S.E y (p 0) ∧ ((S.E x y ∧ S.Dr 1 y) ∧ ∀ z, S.E z y → S.E x z → ¬ S.Dr 1 z)) (v 0)
        (Bd.ex (Q := fun S p y => (S.E (p 1) y ∧ S.Dr 1 y) ∧ ∀ z, S.E z y → S.E (p 1) z → ¬ S.Dr 1 z) (v 0)
          (((Bd.mem (v 1) (v 2)).and (bd_dr 1 (v 2))).and (Bd.all (Q := fun S p z => S.E (p 1) z → ¬ S.Dr 1 z) (v 2) ((Bd.mem (v 1) (v 3)).imp (bd_dr 1 (v 3)).not))))) (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨b, hb, l, d⟩ := der_unb hE H 1 a ha
        let T : Set Ordinal.{u} := {b | a < b ∧ Der 1 b}
        have hT : T.Nonempty := ⟨b, l, d⟩
        have m := csInf_mem hT
        refine ⟨(sInf T).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ((csInf_le' (show b ∈ T from ⟨l, d⟩)).trans_lt hb),
          ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr m.1, (drZ 1 _).mpr m.2⟩, fun z hz k1 k => ?_⟩
        obtain ⟨e, he, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        exact notMem_of_lt_csInf' he ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp k1, (drZ 1 e).mp k⟩) x.1 x.2
    exact ⟨⟨y, hy⟩, WithBot.coe_lt_coe.mpr l, (dr_ki hE H 1 _).mp d, fun z l' hz => not_lt.mp fun l2 => k z.1 l2 (WithBot.coe_lt_coe.mp l') ((dr_ki hE H 1 z).mpr hz)⟩

/-- The next element of the image of κ; the least one for ⊥. -/
noncomputable def ksc (x : WithBot (KI hE H I)) : KI hE H I := (ex_sc hE H x).choose
/-- The next limit; the least one for ⊥. -/
noncomputable def knl (x : WithBot (KI hE H I)) : KI hE H I := (ex_nl hE H x).choose

theorem pt_der (i : I) : Der 1 (kpt hE H i) := by
  refine (dr_ki hE H 1 _).mp ⟨(pt_lim hE H i).1.imp fun z h => ⟨h, rfl⟩, fun x hx => ?_⟩
  obtain ⟨y, h1, h2⟩ := (pt_lim hE H i).2 x hx
  exact ⟨y, h1, h2.1, x, h2.1, rfl⟩

/-- **The image of κ with limits and points**, along every I. -/
theorem ki_grid : Grid (fun x : KI hE H I => Der 1 x) (fun x => ∃ i, x = kpt hE H i) (ksc hE H) (knl hE H) := by
  have s1 (x : WithBot (KI hE H I)) := (ex_sc hE H x).choose_spec
  have n1 (x : WithBot (KI hE H I)) := (ex_nl hE H x).choose_spec
  refine ⟨fun x => (s1 x).1, fun x => (s1 x).2, fun x h => ?_, fun x => (n1 x).1, fun x y l hy => (n1 x).2.2 y l hy, fun x => (n1 x).2.1, ?_, ?_⟩
  · induction x using WithBot.recBotCoe with
    | bot => obtain ⟨⟨y, hy⟩, -⟩ := h; exact absurd ((s1 ⊥).2 y (WithBot.bot_lt_coe y)) (not_le.mpr hy)
    | coe x =>
      obtain ⟨z, h1, h2, -⟩ := h.2 x (WithBot.coe_lt_coe.mp (s1 x).1)
      exact absurd ((s1 x).2 z (WithBot.coe_lt_coe.mpr h2)) (not_le.mpr h1)
  · rintro _ ⟨i, rfl⟩; exact pt_der hE H i
  · rintro x _ ⟨i, rfl⟩ l
    have key (y : KI hE H I) (ly : y < kpt hE H i) : ∃ z : KI hE H I, z < kpt hE H i ∧ y < z ∧ Der 1 z := by
      obtain ⟨z, h1, h2, h3⟩ := pt_const hE H (I := I) (Q := fun S x y => S.E x y ∧ S.Dr 1 y)
        ((Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩).and (bd_dr 1 ⟨1, fun _ _ => rfl⟩)) (fun a ha => by
          obtain ⟨b, hb, l, d⟩ := der_unb hE H 1 a ha
          exact ⟨b, hb, Ordinal.toZFSet_mem_toZFSet_iff.mpr l, (drZ 1 b).mpr d⟩) i y.1 ly
      exact ⟨KI.mk' hE H (x := kpt hE H i) h1, h1, h2, (dr_ki hE H 1 _).mp h3⟩
    induction x using WithBot.recBotCoe with
    | bot =>
      obtain ⟨y, hy⟩ := (pt_der hE H i).1
      obtain ⟨z, h1, -, h3⟩ := key y hy
      exact ((n1 ⊥).2.2 z (WithBot.bot_lt_coe z) h3).trans_lt h1
    | coe x =>
      obtain ⟨z, h1, h2, h3⟩ := key x (WithBot.coe_lt_coe.mp l)
      exact ((n1 x).2.2 z (WithBot.coe_lt_coe.mpr h2) h3).trans_lt h1

end Iterates
end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.ki_grid
