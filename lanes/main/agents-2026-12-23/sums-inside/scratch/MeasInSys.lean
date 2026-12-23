import MeasInIter
import MeasInGrid
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpDef

/-!
# Two systems

`ki_sys`: the image of κ in M_I with its points κ_i, for every linear order I; the next indecomposable element is `knx`.
`plus_sys`: the iterate of the ordinals below θ with addition and the club filter, with the indecomposable points other than 1 and with the closed
points as points; the next one is x·ω. The names of the two systems differ by the shift ω^a ↦ ω^(a+1): the least name has the value 1 in M_I and ω in `plus`.
-/

namespace LogicUnity.CrossRepo.MainMeasIn
open Set Ordinal Cardinal
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasExp (Fx Built Full Cop Ind ind_iff ind_pt lt_mul zero_le add_mono pt_pos one_lt ex_mul)
open LogicUnity.CrossRepo.MainMeasCalc (Nm)
open LogicUnity.CrossRepo.MainMeasPat (lt_at eq_at)
open LogicUnity.CrossRepo.MainMeasSum

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### M_I -/

section Iterates
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainCoitPart.Rel
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

/-- x is a point. -/
def KP (x : KI hE H I) : Prop := ∃ i, x = kpt hE H i
/-- No condition. -/
def All {O : Type v} (_ : O) : Prop := True

/-- The next indecomposable element, as an element of the coloured order. -/
noncomputable def knW (x : WithBot (indW (kiS hE H I) (KP hE H I) All).O) : (indW (kiS hE H I) (KP hE H I) All).O :=
  ⟨knx hE H (x.recBotCoe (kz hE H I) Subtype.val), (knx_spec hE H _).2.1, trivial⟩
noncomputable def kpW (i : I) : (indW (kiS hE H I) (KP hE H I) All).O := ⟨kpt hE H i, pt_ind hE H i, trivial⟩

theorem ki_sys : Sys (kiS hE H I) (KP hE H I) All (knW hE H I) (kpW hE H I) := by
  have b (x : WithBot (indW (kiS hE H I) (KP hE H I) All).O) (y : (indW (kiS hE H I) (KP hE H I) All).O) (l : x < y) : (x.recBotCoe (kz hE H I) Subtype.val : KI hE H I) < y.1 := by
    induction x using WithBot.recBotCoe with
    | bot => exact y.2.1.1
    | coe x => have l' := WithBot.coe_lt_coe.mp l; exact l'
  refine ⟨⟨fun x => ?_, fun x y l => (knx_spec hE H _).2.2 y.1 (b x y l) y.2.1, ?_⟩, fun i j l => kpt_mono hE H l, fun y => exists_congr fun i => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩⟩
  · induction x using WithBot.recBotCoe with
    | bot => exact WithBot.bot_lt_coe _
    | coe x => exact WithBot.coe_lt_coe.mpr (knx_spec hE H _).1
  · rintro x ⟨y, hy⟩ ⟨i, rfl⟩ l
    exact knx_pt hE H _ i (b x _ l)
end Iterates

/-! ### The iterates with addition -/

section Plus
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (I : Type v) [LinearOrder I]

/-- **The laws of ordinal addition** in the iterate. -/
noncomputable def plS : Sums ((plus r h).Iter I) where
  z := pt r h []
  add := iadd r h
  zle := zero_le r h
  add_z x := by obtain ⟨L, rfl⟩ := all_named r h x; rw [iadd_pt, List.append_nil]
  z_add x := by obtain ⟨L, rfl⟩ := all_named r h x; rw [iadd_pt, List.nil_append]
  assoc x y t := by
    obtain ⟨L, rfl⟩ := all_named r h x
    obtain ⟨L', rfl⟩ := all_named r h y
    obtain ⟨K, rfl⟩ := all_named r h t
    simp only [iadd_pt, List.append_assoc]
  lt_right x y t l := by
    obtain ⟨L, rfl⟩ := all_named r h x
    obtain ⟨L', rfl⟩ := all_named r h y
    obtain ⟨K, rfl⟩ := all_named r h t
    obtain ⟨s, g⟩ := fine_nonempty r h (supp (L ++ L' ++ K))
    have o : ∀ t ∈ L ++ L' ++ K, Over (supp (L ++ L' ++ K)) t := fun t ht => over_supp _ ht
    simp only [List.mem_append] at o
    rw [lt_at r h g (fun t ht => o t (by tauto)) (fun t ht => o t (by tauto))] at l
    rw [iadd_pt, iadd_pt, lt_at r h g (fun t ht => o t (by have := List.mem_append.mp ht; tauto)) (fun t ht => o t (by have := List.mem_append.mp ht; tauto)), ev_append, ev_append]
    exact (add_lt_add_iff_left _).mpr l
  mono_left x y t l := add_mono r h l le_rfl
  absorb p q hp l := by
    obtain ⟨t, rfl⟩ := (ind_iff r h p).mp hp
    obtain ⟨L, rfl⟩ := all_named r h q
    obtain ⟨s, g⟩ := fine_nonempty r h (supp (L ++ [t]))
    have o : ∀ x ∈ L ++ [t], Over (supp (L ++ [t])) x := fun t ht => over_supp _ ht
    have o' := o
    simp only [List.mem_append] at o
    have e : ev s [t] = ω ^ ex s t := by rw [ev_sm h g fun t ht => o t (.inr ht)]; exact add_zero _
    rw [lt_at r h g (fun t ht => o t (.inl ht)) (fun t ht => o t (.inr ht)), e] at l
    rw [iadd_pt, eq_at r h g o' (fun t ht => o t (.inr ht)), ev_append, e]
    exact add_omega0_opow l

/-- 1. -/
noncomputable def one' : (plus r h).Iter I := pt r h [(none, [])]
/-- Not 1. -/
def Ne1 (x : (plus r h).Iter I) : Prop := x ≠ one' r h I

theorem one_le {p : (plus r h).Iter I} (hp : Ind r h p) : one' r h I ≤ p := by
  obtain ⟨t, rfl⟩ := (ind_iff r h p).mp hp
  obtain ⟨s, g⟩ := fine_nonempty r h (supp [((none, []) : Nm I), t])
  have o := fun x hx => over_supp [((none, []) : Nm I), t] (t := x) hx
  change pt r h [(none, [])] ≤ _
  rw [← not_lt, one_lt r h g (o _ (by simp)) (o _ (by simp))]
  exact not_lt.mpr (_root_.zero_le)

/-- x·ω, and ω for x = ⊥. -/
noncomputable def pnW (x : WithBot (indW (plS r h I) (Closed r h) (Ne1 r h I)).O) : (indW (plS r h I) (Closed r h) (Ne1 r h I)).O :=
  ⟨imul r h 0 (x.recBotCoe (one' r h I) Subtype.val), by
    have key (t : Nm I) : Ind r h (imul r h 0 (pt r h [t])) ∧ imul r h 0 (pt r h [t]) ≠ one' r h I := by
      have l := lt_mul r h 0 (ind_pt r h t).1.ne'
      refine ⟨?_, fun e => absurd (one_le r h I (ind_pt r h t)) (not_le.mpr (e ▸ l))⟩
      obtain ⟨o, l⟩ := t
      rw [imul_pt]; exact ind_pt r h _
    induction x using WithBot.recBotCoe with
    | bot => exact key _
    | coe x => obtain ⟨t, e⟩ := (ind_iff r h x.1).mp x.2.1; change Ind r h (imul r h 0 x.1) ∧ imul r h 0 x.1 ≠ one' r h I; rw [e]; exact key t⟩

noncomputable def ppW (i : I) : (indW (plS r h I) (Closed r h) (Ne1 r h I)).O :=
  ⟨pt r h [(some i, [])], ind_pt r h _, fun e => by
    have := (pt_eq_iff r h _ _).mp e
    have : ([(some i, [])] : Tm I) = [(none, [])] := this
    simp at this⟩

theorem plus_sys : Sys (plS r h I) (Closed r h) (Ne1 r h I) (pnW r h I) (ppW r h I) := by
  have b (x : WithBot (indW (plS r h I) (Closed r h) (Ne1 r h I)).O) (y : (indW (plS r h I) (Closed r h) (Ne1 r h I)).O) (l : x < y) :
      (x.recBotCoe (one' r h I) Subtype.val : (plus r h).Iter I) < y.1 ∧ ∃ t, (x.recBotCoe (one' r h I) Subtype.val : (plus r h).Iter I) = pt r h [t] := by
    induction x using WithBot.recBotCoe with
    | bot =>
      exact ⟨lt_of_le_of_ne (one_le r h I y.2.1) (Ne.symm y.2.2), _, rfl⟩
    | coe x => have l' := WithBot.coe_lt_coe.mp l; exact ⟨l', (ind_iff r h x.1).mp x.2.1⟩
  refine ⟨⟨fun x => ?_, fun x y l => ?_, fun x y hy l => hy 0 _ (b x y l).1⟩, fun i j l => ?_, fun y => ?_⟩
  · induction x using WithBot.recBotCoe with
    | bot => exact WithBot.bot_lt_coe _
    | coe x => exact WithBot.coe_lt_coe.mpr (lt_mul r h 0 x.2.1.1.ne')
  · obtain ⟨l, t, e⟩ := b x y l
    obtain ⟨t', e'⟩ := (ind_iff r h y.1).mp y.2.1
    change imul r h 0 _ ≤ y.1
    rw [e, e'] at l
    rw [e, e']
    obtain ⟨o, w⟩ := t
    rw [imul_pt]
    obtain ⟨s, g⟩ := fine_nonempty r h (supp [((o, w) : Nm I), t', (o, w ++ [0])])
    have ov := fun x hx => over_supp [((o, w) : Nm I), t', (o, w ++ [0])] (t := x) hx
    rw [one_lt r h g (ov _ (by simp)) (ov _ (by simp))] at l
    rw [← not_lt, one_lt r h g (ov _ (by simp)) (ov _ (by simp)), not_lt]
    have e2 : ex s (o, w ++ [0]) = ex s (o, w) + 1 := by
      rw [ex_mul s (o, w) 0]; congr 1
    rw [e2]; exact Order.add_one_le_of_lt l
  · change pt r h [(some i, [])] < pt r h [(some j, [])]
    obtain ⟨s, g⟩ := fine_nonempty r h (supp [((some i, []) : Nm I), (some j, [])])
    have ov := fun x hx => over_supp [((some i, []) : Nm I), (some j, [])] (t := x) hx
    rw [one_lt r h g (ov _ (by simp)) (ov _ (by simp))]
    change (s i : Ordinal.{u}) + 0 < s j + 0
    rw [add_zero, add_zero]
    exact g.2 i (ov (some i, []) (by simp) i rfl) j (ov (some j, []) (by simp) j rfl) l
  · constructor
    · intro hy
      rcases (closed_iff r h y.1).mp hy with e | e | ⟨i, e⟩
      · exact absurd e y.2.1.1.ne'
      · exact absurd e y.2.2
      · exact ⟨i, Subtype.ext (e.trans (pt_seed r h i).symm)⟩
    · rintro ⟨i, rfl⟩; exact closed_base r h (some i)
end Plus

end LogicUnity.CrossRepo.MainMeasIn
#print axioms LogicUnity.CrossRepo.MainMeasIn.ki_sys
#print axioms LogicUnity.CrossRepo.MainMeasIn.plus_sys
