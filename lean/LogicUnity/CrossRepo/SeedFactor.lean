import LogicUnity.CrossRepo.SeedQuotient

/-!
Factor a critical cycle at any precision k. The row operations descend
unconditionally. For the action, only repeated live heights need to be
tested. All indices at overflow have representatives in one row class.
-/

namespace LogicUnity.CrossRepo.Seed
namespace CriticalCycle

variable {A X : Type} {T : CriticalAction A X} {n k l : ℕ} (C : CriticalCycle T n)

/-- Collapse the critical indices at and above k to one overflow index. -/
def cut (k : ℕ) (x : X) : Fin (k+1) := ⟨min k (C.height x), Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem cut_row (hk : k ≤ n) (a j : ℕ) (hj : j ≤ k) :
    j ≤ (C.cut k (T.crit (C.row a))).val ↔ 2^j ∣ a := by
  change j ≤ min k _ ↔ _
  rw [le_min_iff, and_iff_right hj, C.valuation _ _ (hj.trans hk)]

theorem cut_power (hk : k ≤ n) (i : Fin (k+1)) :
    C.cut k (T.crit (C.row (2^i.val))) = i := by
  apply Fin.ext
  have eq (j : ℕ) (hj : j ≤ k) :
      j ≤ (C.cut k (T.crit (C.row (2^i.val)))).val ↔ j ≤ i.val := by
    rw [C.cut_row hk _ _ hj, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
  exact le_antisymm ((eq _ (Nat.le_of_lt_succ (Fin.isLt _))).mp le_rfl)
    ((eq _ (Nat.le_of_lt_succ i.isLt)).mpr le_rfl)

theorem cut_surjective (hk : k ≤ n) : Function.Surjective (C.cut k) :=
  fun i => ⟨_, C.cut_power hk i⟩

theorem cut_crit_congr (hk : k ≤ n) {a b : A} (e : C.project k a = C.project k b) :
    C.cut k (T.crit a) = C.cut k (T.crit b) := by
  obtain ⟨i,rfl⟩ := C.onto a
  obtain ⟨j,rfl⟩ := C.onto b
  have h : i ≡ j [MOD 2^k] := by
    rw [Fin.ext_iff, C.project_row hk, C.project_row hk] at e
    exact e
  have eq (t : ℕ) (ht : t ≤ k) :
      t ≤ (C.cut k (T.crit (C.row i))).val ↔ t ≤ (C.cut k (T.crit (C.row j))).val := by
    rw [C.cut_row hk _ _ ht, C.cut_row hk _ _ ht]
    exact h.dvd_iff (Nat.pow_dvd_pow _ ht)
  exact Fin.ext (le_antisymm ((eq _ (min_le_left _ _)).mp le_rfl)
    ((eq _ (min_le_left _ _)).mpr le_rfl))

theorem project_overflow (hk : k ≤ n) (x : X) (hx : k ≤ C.height x) :
    C.project k (T.rep x) = C.project k (C.row 0) := by
  obtain ⟨i,hi⟩ := C.onto (T.rep x)
  have d := (C.valuation i k hk).mp (by rwa [hi, T.section_eq])
  rw [← hi, Fin.ext_iff, C.project_row hk, C.project_row hk, Nat.zero_mod]
  exact Nat.mod_eq_zero_of_dvd d

/-- At a live height, all indices with that height must have the same
truncated image under each row. -/
def Stable (k : ℕ) : Prop :=
  ∀ a x y, C.height x < k → C.height x = C.height y →
    C.cut k (T.act a x) = C.cut k (T.act a y)

theorem stable_of_injective (h : Function.Injective C.height) (k : ℕ) : C.Stable k :=
  fun _ _ _ _ e => by rw [h e]

theorem cut_act_congr (hk : k ≤ n) (s : C.Stable k) (a : A) {x y : X}
    (e : C.cut k x = C.cut k y) : C.cut k (T.act a x) = C.cut k (T.act a y) := by
  have h : min k (C.height x) = min k (C.height y) := congrArg Fin.val e
  by_cases hx : C.height x < k
  · exact s a x y hx (by omega)
  · exact C.cut_crit_congr hk (C.project_app hk rfl
      ((C.project_overflow hk x (by omega)).trans (C.project_overflow hk y (by omega)).symm))

noncomputable section

def lowerApp (k : ℕ) (a b : Fin (2^k)) : Fin (2^k) :=
  C.project k (T.app (C.row a.val) (C.row b.val))

def lowerComp (k : ℕ) (a b : Fin (2^k)) : Fin (2^k) :=
  C.project k (T.comp (C.row a.val) (C.row b.val))

def lowerCrit (k : ℕ) (a : Fin (2^k)) : Fin (k+1) :=
  C.cut k (T.crit (C.row a.val))

def lowerRep (k : ℕ) (i : Fin (k+1)) : Fin (2^k) := C.project k (C.row (2^i.val))

theorem lowerApp_project (hk : k ≤ n) (a b : A) :
    C.lowerApp k (C.project k a) (C.project k b) = C.project k (T.app a b) :=
  C.project_app hk (C.project_lift hk _) (C.project_lift hk _)

theorem lowerComp_project (hk : k ≤ n) (a b : A) :
    C.lowerComp k (C.project k a) (C.project k b) = C.project k (T.comp a b) :=
  C.project_comp hk (C.project_lift hk _) (C.project_lift hk _)

theorem lowerCrit_project (hk : k ≤ n) (a : A) :
    C.lowerCrit k (C.project k a) = C.cut k (T.crit a) :=
  C.cut_crit_congr hk (C.project_lift hk _)

theorem lower_act (hk : k ≤ n) (s : C.Stable k) (a : A) (x : X) :
    C.lowerCrit k (C.lowerApp k (C.project k a) (C.lowerRep k (C.cut k x))) =
      C.cut k (T.act a x) := by
  unfold lowerRep
  rw [C.lowerApp_project hk, C.lowerCrit_project hk, T.descent]
  exact C.cut_act_congr hk s a (C.cut_power hk _)

/-- The factor has canonical power-of-two representatives. The original
choice of representatives is immaterial to the induced action. -/
def factor (hk : k ≤ n) (s : C.Stable k) : CriticalAction (Fin (2^k)) (Fin (k+1)) where
  app := C.lowerApp k
  comp := C.lowerComp k
  crit := C.lowerCrit k
  rep := C.lowerRep k
  section_eq i := (C.lowerCrit_project hk _).trans (C.cut_power hk i)
  descent a b := by
    obtain ⟨x,rfl⟩ := C.project_surjective hk a
    obtain ⟨y,rfl⟩ := C.project_surjective hk b
    rw [C.lowerApp_project hk, C.lowerCrit_project hk, C.lowerCrit_project hk,
      C.lower_act hk s, T.descent]
    rfl
  compose a b c := by
    obtain ⟨x,rfl⟩ := C.project_surjective hk a
    obtain ⟨y,rfl⟩ := C.project_surjective hk b
    obtain ⟨z,rfl⟩ := C.project_surjective hk c
    simp only [C.lowerComp_project hk, C.lowerApp_project hk, T.compose]
  exchange a b := by
    obtain ⟨x,rfl⟩ := C.project_surjective hk a
    obtain ⟨y,rfl⟩ := C.project_surjective hk b
    simp only [C.lowerComp_project hk, C.lowerApp_project hk, T.exchange]

theorem factor_act (hk : k ≤ n) (s : C.Stable k) (a : A) (x : X) :
    (C.factor hk s).act (C.project k a) (C.cut k x) = C.cut k (T.act a x) :=
  C.lower_act hk s a x

/-- Stability is necessary even if we ask only for an action function. -/
theorem stable_iff (hk : k ≤ n) :
    C.Stable k ↔ ∃ f : Fin (2^k) → Fin (k+1) → Fin (k+1),
      ∀ a x, f (C.project k a) (C.cut k x) = C.cut k (T.act a x) := by
  refine ⟨fun s => ⟨_, C.factor_act hk s⟩, ?_⟩
  rintro ⟨f,h⟩ a x y _ e
  rw [← h, ← h, show C.cut k x = C.cut k y from Fin.ext (congrArg (min k) e)]

def factorCycle (hk : k ≤ n) (s : C.Stable k) : CriticalCycle (C.factor hk s) k where
  row a := C.project k (C.row a)
  onto a := ⟨_, C.project_lift hk a⟩
  period a b e := by rw [Fin.ext_iff, C.project_row hk, C.project_row hk]; exact e
  gen := C.project k C.gen
  next a := (C.lowerApp_project hk _ _).trans (congrArg (C.project k) (C.next a))
  height := Fin.val
  valuation a j hj := by
    change j ≤ (C.lowerCrit k _).val ↔ _
    rw [C.lowerCrit_project hk, C.cut_row hk _ _ hj]

theorem factor_stable (hk : k ≤ n) (s : C.Stable k) (l : ℕ) :
    (C.factorCycle hk s).Stable l :=
  (C.factorCycle hk s).stable_of_injective Fin.val_injective l

theorem cut_cut (hk : k ≤ n) (s : C.Stable k) (hl : l ≤ k) (x : X) :
    (C.factorCycle hk s).cut l (C.cut k x) = C.cut l x :=
  Fin.ext (show min l (min k (C.height x)) = min l (C.height x) by
    rw [← min_assoc, min_eq_left hl])

theorem stable_down (hk : k ≤ n) (s : C.Stable k) (hl : l ≤ k) : C.Stable l := by
  intro a x y hx e
  rw [← C.cut_cut hk s hl, ← C.cut_cut hk s hl (T.act a y), s a x y (hx.trans_le hl) e]

theorem factor_project (hk : k ≤ n) (s : C.Stable k) (hl : l ≤ k) (a : A) :
    (C.factorCycle hk s).project l (C.project k a) = C.project l a := by
  obtain ⟨i,rfl⟩ := C.onto a
  exact Fin.ext (((C.factorCycle hk s).project_row hl i).trans
    (C.project_row (hl.trans hk) i).symm)

/-- The whole critical action, including its chosen representatives, is
unchanged if we first factor through any intermediate stable precision. -/
theorem factor_factor (hk : k ≤ n) (s : C.Stable k) (hl : l ≤ k) :
    (C.factorCycle hk s).factor hl (C.factor_stable hk s l) =
      C.factor (hl.trans hk) (C.stable_down hk s hl) := by
  unfold factor
  rw [CriticalAction.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext a b
    change (C.factorCycle hk s).project l
      (C.lowerApp k (C.project k (C.row a.val)) (C.project k (C.row b.val))) = _
    rw [C.lowerApp_project hk, C.factor_project hk s hl]
    rfl
  · funext a b
    change (C.factorCycle hk s).project l
      (C.lowerComp k (C.project k (C.row a.val)) (C.project k (C.row b.val))) = _
    rw [C.lowerComp_project hk, C.factor_project hk s hl]
    rfl
  · funext a
    change (C.factorCycle hk s).cut l (C.lowerCrit k (C.project k (C.row a.val))) = _
    rw [C.lowerCrit_project hk, C.cut_cut hk s hl]
    rfl
  · funext i
    exact C.factor_project hk s hl (C.row (2^i.val))

end
end CriticalCycle

namespace A4

noncomputable def level {k : ℕ} (hk : k ≤ 4) :=
  cycle.factorCycle hk (cycle.stable_of_injective Fin.val_injective k)

theorem level_act {k : ℕ} (hk : k ≤ 4) (a : Fin 16) (x : Fin 5) :
    ((cycle.factor hk (cycle.stable_of_injective Fin.val_injective k)).act
      (cycle.project k a) (cycle.cut k x)).val = min k (act a x).val := by
  rw [cycle.factor_act hk]
  rfl

/-- Executable evaluation of the smaller tables on their own row and
index types. The same sixteen-row lookup suffices for all five levels. -/
def levelRead {k : ℕ} (hk : k ≤ 4) (a : Fin (2^k)) (x : Fin (k+1)) : Fin (k+1) :=
  cycle.cut k (act (cycle.row a.val) ⟨x.val, by omega⟩)

theorem levelRead_eq {k : ℕ} (hk : k ≤ 4) :
    levelRead hk = (cycle.factor hk (cycle.stable_of_injective Fin.val_injective k)).act := by
  funext a x
  let y : Fin 5 := ⟨x.val, by omega⟩
  have e : cycle.cut k y = x := Fin.ext (min_eq_right (Nat.le_of_lt_succ x.isLt))
  have h := cycle.factor_act hk (cycle.stable_of_injective Fin.val_injective k) (cycle.row a.val) y
  rw [cycle.project_lift hk, e] at h
  exact h.symm

/-- Refine the indices all the way to individual rows and rotate the
numbering by two. This leaves both operations unchanged. -/
def refined : CriticalAction (Fin 16) (Fin 16) where
  app := app
  comp := comp
  crit := id
  rep := id
  section_eq _ := rfl
  descent _ _ := rfl
  compose := composition
  exchange := braid

def rotated : CriticalCycle refined 4 where
  row i := cycle.row i + 2
  onto a := ⟨(a-2).val, by
    have h : cycle.row (a-2).val = a-2 := Fin.ext (Nat.mod_eq_of_lt (a-2).isLt)
    change cycle.row (a-2).val + 2 = a
    rw [h, show ∀ x : Fin 16, x-2+2 = x by decide +kernel]⟩
  period a b h := by rw [cycle.period a b h]
  gen := 1
  next a := by
    change app _ 1 = _
    have e : cycle.row (a+1) = cycle.row a + 1 :=
      (cycle.next a).symm.trans (successor _)
    rw [successor, e, show ∀ x : Fin 16, x+2+1 = x+1+2 by decide +kernel]
  height x := (crit (x-2)).val
  valuation a j hj := by
    change j ≤ (crit (cycle.row a + 2 - 2)).val ↔ _
    rw [show ∀ x : Fin 16, x+2-2 = x by decide +kernel]
    exact cycle.valuation a j hj

/-- Equal live heights can split under application even though both row
operations descend. Row 1 sends indices 1 and 3 to 2 and 14. -/
theorem rotated_obstruction :
    ¬ ∃ f : Fin (2^3) → Fin (3+1) → Fin (3+1),
      ∀ a x, f (rotated.project 3 a) (rotated.cut 3 x) = rotated.cut 3 (refined.act a x) := by
  rw [← rotated.stable_iff (by decide : 3 ≤ 4)]
  intro s
  have e := s 1 1 3 (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel :
    rotated.cut 3 (refined.act 1 1) ≠ rotated.cut 3 (refined.act 1 3)) e

end A4
end LogicUnity.CrossRepo.Seed
