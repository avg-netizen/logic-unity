import LogicUnity.CrossRepo.Wilken2021W56ClosedRoofBaseChange

namespace LogicUnity.CrossRepo.Wilken2021W57NativePrefixAttachment
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal
open LogicUnity.CrossRepo.Wilken2021 (epsMult₁₉)
open LogicUnity.CrossRepo.RnSerialCalibration (P P_pos rows2_rows1)
open LogicUnity.CrossRepo.RnLimitAtoms
open LogicUnity.CrossRepo.RnUpperWitness
open LogicUnity.CrossRepo.RnTopPointUnconditional (IsoBelow)
open LogicUnity.CrossRepo.RnSharedExact (relative_shift)
open LogicUnity.CrossRepo.Wilken2021W55NativeClosedRoof
open LogicUnity.CrossRepo.Wilken2021W56ClosedRoofBaseChange

noncomputable section

variable {R : Rows}

def padding (z : Ord) : Ord := P+1+(z-1)
def put (k : ℕ) (z : Ord) : Ord := bigE*(k:Ord)+padding z
def relocate (k n : ℕ) (a : Ord) : Ord := put k (X (smallE n)+patch n a)

theorem small_roof_lt (n : ℕ) : Y (smallE n) < bigE := by
  let a := smallE n
  have e := small_lt_big n
  have p := eps_principal ω
  have M : IsPrincipal (·*·) bigE := (epsMult₁₉ (omega0_opow_epsilon ω)).1
  exact p (M e (omega0_lt_epsilon ω)) e

private theorem padding_room (n : ℕ) : P+1+Y (smallE n)< bigE :=
  (eps_principal ω) ((eps_principal ω) P_lt_eps_omega one_lt_eps_omega) (small_roof_lt n)

private theorem padding_lt {z : Ord} {n : ℕ} (h : z≤ Y (smallE n)) : padding z< bigE :=
  ((add_le_add_iff_left _).2 ((Ordinal.sub_le_self _ _).trans h)).trans_lt (padding_room n)

theorem put_between (k : ℕ) {n : ℕ} {z : Ord} (h : z≤ Y (smallE n)) :
    bigE*(k:Ord) ≤ put k z ∧ put k z< X bigE := by
  have hstep : put k z< bigE*((k+1:ℕ):Ord) := by
    rw [put, Nat.cast_succ, mul_add_one]
    exact (add_lt_add_iff_left _).2 (padding_lt h)
  exact ⟨le_self_add,hstep.trans ((mul_lt_mul_iff_right₀ (epsilon_pos _)).2 (natCast_lt_omega0 _))⟩

theorem put_order (k : ℕ) {z w : Ord} (hz : 1≤ z) (hw : 1≤ w) :
    put k z< put k w ↔ z< w := by
  rw [put,put,padding,padding,add_lt_add_iff_left,add_lt_add_iff_left,
    ← add_lt_add_iff_left (1:Ord),Ordinal.add_sub_cancel_of_le hz,Ordinal.add_sub_cancel_of_le hw]

theorem put_chart (hR : presents (· ≤ 2) false R) {k : ℕ} (hk : 1≤ k) (n : ℕ)
    {z w : Ord} (hz : 1≤ z) (h : z≤ w) (hw : w≤ Y (smallE n)) :
    (R 1 (put k z) (put k w) ↔ R 1 z w) ∧
    (R 2 (put k z) (put k w) ↔ R 2 z w) := by
  let D := blockData_eps_omega hR
  have eLev : bigE < ε_ (ω ^ ((2:ℕ):Ord)) := (Ordinal.le_mul_left _ omega0_pos).trans_lt D.lev
  have A : IsoBelow R (bigE*(k:Ord)) bigE bigE :=
    blockIso_lt hR D.hm D.lim ((D.mul_nat_lt_omega k).trans D.lev)
      eLev (D.blocks hR k hk).2 D.reach
  have B := relative_shift hR D.ow (D.isoE hR) (B := Y (smallE n)) (fun q hq hq' => by
    have eq := Ordinal.add_sub_cancel_of_le hq
    rw [← eq] at hq' ⊢
    rw [add_assoc,add_assoc] at hq'
    exact D.reach _ (((add_lt_add_iff_left bigE).1 hq').trans (by simpa only [add_assoc] using padding_room n)))
  have e : 1≤ w := hz.trans h
  have ord : z-1≤ w-1 := by rwa [← add_le_add_iff_left (1:Ord),Ordinal.add_sub_cancel_of_le hz,Ordinal.add_sub_cancel_of_le e]
  have A' := A (padding z) (padding w) ((add_le_add_iff_left _).2 ord) (padding_lt hw)
  have B' := B (z-1) (w-1) ord (Order.lt_add_one_iff.2 ((Ordinal.sub_le_self _ _).trans hw))
  rw [Ordinal.add_sub_cancel_of_le hz,Ordinal.add_sub_cancel_of_le e] at B'
  have C1 : bigE+P+1+(z-1)=bigE+padding z := by simp [padding,add_assoc]
  have C2 : bigE+P+1+(w-1)=bigE+padding w := by simp [padding,add_assoc]
  rw [C1,C2] at B'
  exact ⟨A'.1.trans B'.1,A'.2.trans B'.2⟩

def oldRoot (u : Ord) : Prop := ∃ j : ℕ, 1≤ j ∧ u=bigE*(j:Ord)

theorem past_finite (hR : presents (· ≤ 2) false R) {k : ℕ} (hk : 1≤ k)
    {u z : Ord} (hu : u < bigE*(k:Ord)) (hlo : bigE*(k:Ord)≤ z)
    (hhi : z< bigE*(k:Ord)+bigE) : (R 1 u z ↔ oldRoot u) ∧ ¬ R 2 u z := by
  let D := blockData_eps_omega hR
  have r : R 1 u z → oldRoot u := fun h =>
    D.reacher_eq hR hu hlo (D.hYmul_nat u hu) (hu.trans (D.mul_nat_lt_omega k)) h
  constructor
  · exact ⟨r,by
      rintro ⟨j,hj,rfl⟩
      exact (D.hroot_nat hR hk j hj hu z hlo hhi).1⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := r (rows2_rows1 hR h)
    exact (D.hroot_nat hR hk j hj hu z hlo hhi).2 h

theorem past_top (hR : presents (· ≤ 2) false R) {u z : Ord}
    (hu : u< X bigE) (hlo : X bigE≤ z) (hhi : z≤ Y bigE) :
    (R 1 u z ↔ oldRoot u) ∧ ¬ R 2 u z := by
  let D := blockData_eps_omega hR
  have top : ∀ a< bigE+1, R 1 (X bigE) (X bigE+a) := by
    intro a ha
    rcases (Order.lt_add_one_iff.1 ha).eq_or_lt with e|e
    · subst a
      exact rows2_rows1 hR (by simpa [mul_add_one] using D.pair hR)
    · exact D.top hR a e
  have hi : z < X bigE+(bigE+1) := by
    rw [← add_assoc]
    exact hhi.trans_lt (lt_add_one _)
  have r : R 1 u z → oldRoot u := fun h =>
    D.reacher_eq hR hu hlo (D.hYmul_omega u hu) hu h
  constructor
  · exact ⟨r,by
      rintro ⟨j,hj,rfl⟩
      exact (D.hroot_omega hR top j hj hu z hlo hi).1⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := r (rows2_rows1 hR h)
    exact (D.hroot_omega hR top j hj hu z hlo hi).2 h

private theorem add_patch_scope (n : ℕ) {a : Ord} (h : offsets n a) :
    1≤ X (smallE n)+patch n a ∧ X (smallE n)+patch n a≤ Y (smallE n) := by
  have h1 : (1:Ord)≤ X (smallE n) :=
    (Order.one_le_iff_pos.2 (epsilon_pos _)).trans (Ordinal.le_mul_left _ omega0_pos)
  refine ⟨h1.trans le_self_add,?_⟩
  apply (add_le_add_iff_left _).2
  rcases h with lo|rfl
  · simpa [patch,(lo.trans (small_lt_big n)).ne] using lo.le
  · simp [patch]

theorem relocate_order (k n : ℕ) {a b : Ord} (ha : offsets n a) (hb : offsets n b) :
    relocate k n a < relocate k n b ↔ a< b := by
  rw [relocate,relocate,put_order k (add_patch_scope _ ha).1 (add_patch_scope _ hb).1,
    add_lt_add_iff_left,patch_order _ ha hb]

theorem relocate_signed (hR : presents (· ≤ 2) false R) {k : ℕ} (hk : 1≤ k)
    (n : ℕ) {a b : Ord} (ha : offsets n a) (hb : offsets n b) (h : a≤ b) :
    (R 1 (X bigE+a) (X bigE+b) ↔ R 1 (relocate k n a) (relocate k n b)) ∧
    (R 2 (X bigE+a) (X bigE+b) ↔ R 2 (relocate k n a) (relocate k n b)) := by
  have hab : patch n a ≤ patch n b := le_of_not_gt (fun z => h.not_gt ((patch_order _ hb ha).1 z))
  have s := put_chart hR hk n (add_patch_scope _ ha).1 ((add_le_add_iff_left _).2 hab)
    (add_patch_scope _ hb).2
  have t := base_change_chart hR n ha hb h
  exact ⟨t.1.trans s.1.symm,t.2.trans s.2.symm⟩

theorem relocate_attached (hR : presents (· ≤ 2) false R) {k : ℕ} (hk : 1≤ k)
    {u : Ord} (hu : u< bigE*(k:Ord)) (n : ℕ) {a : Ord} (ha : offsets n a) :
    (R 1 u (X bigE+a) ↔ R 1 u (relocate k n a)) ∧
    (R 2 u (X bigE+a) ↔ R 2 u (relocate k n a)) := by
  let D := blockData_eps_omega hR
  have top : X bigE+a≤ Y bigE := by
    apply (add_le_add_iff_left _).2
    rcases ha with h|rfl
    · exact (h.trans (small_lt_big n)).le
    · exact le_rfl
  have a1 := past_top hR (hu.trans (D.mul_nat_lt_omega k)) le_self_add top
  have a2 := past_finite hR hk hu le_self_add
    ((add_lt_add_iff_left _).2 (padding_lt (add_patch_scope _ ha).2))
  exact ⟨a1.1.trans a2.1.symm,iff_of_false a1.2 a2.2⟩

theorem relocate_bounds (k n : ℕ) {a : Ord} (ha : offsets n a) :
    bigE*(k:Ord) ≤ relocate k n a ∧ relocate k n a< X bigE :=
  put_between k (add_patch_scope _ ha).2

theorem attached_exists (hR : presents (· ≤ 2) false R) {g : Ord} (hg : g< X bigE) :
    ∃ k : ℕ, 1≤ k ∧ g< bigE*(k:Ord) := by
  obtain ⟨j,hj⟩ := (blockData_eps_omega hR).exists_block_above hg
  exact ⟨j+1,by omega,hj⟩

end
end LogicUnity.CrossRepo.Wilken2021W57NativePrefixAttachment

open LogicUnity.CrossRepo.Wilken2021W57NativePrefixAttachment
#print axioms small_roof_lt
#print axioms put_between
#print axioms put_order
#print axioms put_chart
#print axioms past_finite
#print axioms past_top
#print axioms relocate_order
#print axioms relocate_signed
#print axioms relocate_attached
#print axioms relocate_bounds
#print axioms attached_exists
