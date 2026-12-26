-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatMatRefl; 274 of 334 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Finite reflection with the relations to the target

Let `R` present patterns (pure or additive) with the rows `1, …, n` admitted, `R n α β`, `α < β`. For finitely many
points `x i < α` and `α ≤ y j < β` there are `y' j < α`, above all `x i`, in the same order as the `y j`, that keep
all relations of the rows `1, …, K` from the `x i` to the `y j` and among the `y j`; and `R m (y j) β` gives
`R m (y' j) α` for `1 ≤ m < n` (`reflect`).

The last part is the point: `R m · β` for `m < n` is expressed inside `β` by a formula with `m` blocks (`CP`), and
this is correct in `α` and in `β` (`CP_iff`). The class `Sg` of predicates given by one formula with `k` blocks for
all bounds is closed under finite disjunction, renaming, padding and one more block.
-/

namespace LogicUnity.CrossRepo.PatMat

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open Proofs.N61 hiding push

open Order (IsSuccLimit)

open LogicUnity.CrossRepo.RnSerialCalibration (push_lt push_ge)

open LogicUnity.CrossRepo.RnFirstPairWitness (push)

open LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence (renameMat renameMat_inScope eval_renameMat liftRen liftRen_inScope sigma_cons sigma_rename_lift sigma_and_or)

open LogicUnity.CrossRepo.RnAllRowCore313 (strict_row_target_isLimit)

open LogicUnity.CrossRepo.RnRowKComponents (rowK_preds_related rowK_closed_right_of_chain)

open LogicUnity.CrossRepo.RnGeneralCoreHierarchy (strict_higher_incoming_rowM)

variable {R : Rows} {A : ℕ → Prop} {b : Bool}

/-! ### Predicates given by one formula with `k` blocks -/

/-- `S L v` is given, for every bound `L > 0`, by one formula with `k` blocks and the parameters `v 0, …, v (r-1)`. -/
def Sg (R : Rows) (A : ℕ → Prop) (b : Bool) (k r : ℕ) (S : Ord → (ℕ → Ord) → Prop) : Prop :=
  ∃ (bs : List ℕ) (p : Matrix), bs.length = k ∧ p.inScope (bs.sum + r) ∧
    ∀ L, 0 < L → ∀ v, (S L v ↔ sigma R A b L p bs v)

theorem Sg.congr {k r : ℕ} {S T : Ord → (ℕ → Ord) → Prop} (h : Sg R A b k r S)
    (e : ∀ L, 0 < L → ∀ v, (T L v ↔ S L v)) : Sg R A b k r T := by
  obtain ⟨bs, p, h1, h2, h3⟩ := h
  exact ⟨bs, p, h1, h2, fun L hL v => (e L hL v).trans (h3 L hL v)⟩

theorem Sg.atom {r : ℕ} (p : Matrix) (hp : p.inScope r) : Sg R A b 0 r (fun _ v => p.eval R A b v) :=
  ⟨[], p, rfl, by simpa using hp, fun _ _ _ => Iff.rfl⟩

theorem Sg.or {k r : ℕ} {S T : Ord → (ℕ → Ord) → Prop} (hS : Sg R A b k r S) (hT : Sg R A b k r T) :
    Sg R A b k r (fun L v => S L v ∨ T L v) := by
  obtain ⟨bs, p, h1, h2, h3⟩ := hS
  obtain ⟨cs, q, g1, g2, g3⟩ := hT
  obtain ⟨_, po, _, ho, H⟩ := sigma_and_or (R := R) (A := A) (b := b) bs cs (h1.trans g1.symm) r p q h2 g2
  exact ⟨_, po, by simp [h1, g1], ho, fun L hL v => (or_congr (h3 L hL v) (g3 L hL v)).trans (H hL v).2.symm⟩

theorem Sg.ren {k r r' : ℕ} {S : Ord → (ℕ → Ord) → Prop} (hS : Sg R A b k r S) (f : ℕ → ℕ)
    (hf : ∀ i < r, f i < r') : Sg R A b k r' (fun L v => S L (v ∘ f)) := by
  obtain ⟨bs, p, h1, h2, h3⟩ := hS
  exact ⟨bs, renameMat (liftRen bs.sum f) p, h1,
    renameMat_inScope _ p h2 (liftRen_inScope bs.sum f hf),
    fun L hL v => (h3 L hL _).trans (sigma_rename_lift bs p f v).symm⟩

theorem sigma_pad (L : Ord) (p : Matrix) : ∀ (bs : List ℕ) (v : ℕ → Ord),
    sigma R A b L (.neg p) (bs ++ [0]) v ↔ sigma R A b L p bs v
  | [], v => by
    rw [List.nil_append, sigma_cons]
    constructor
    · rintro ⟨a, _, h⟩
      have e : push 0 a v = v := by funext i; rw [push_ge a v (Nat.zero_le _)]; rfl
      rw [e] at h
      exact not_not.1 h
    · intro h
      refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
      have e : push 0 (fun i : Fin 0 => (i.elim0 : Ord)) v = v := by
        funext i; rw [push_ge _ v (Nat.zero_le _)]; rfl
      rw [e]
      exact not_not.2 h
  | m :: bs, v => by
    rw [List.cons_append, sigma_cons, sigma_cons]
    exact exists_congr fun a => and_congr_right fun _ => not_congr (sigma_pad L p bs _)

theorem Sg.pad {k r : ℕ} {S : Ord → (ℕ → Ord) → Prop} (hS : Sg R A b k r S) : Sg R A b (k + 1) r S := by
  obtain ⟨bs, p, h1, h2, h3⟩ := hS
  exact ⟨bs ++ [0], .neg p, by simp [h1], by simpa [Matrix.inScope] using h2,
    fun L hL v => by rw [sigma_pad, h3 L hL]⟩

theorem Sg.mono {k l r : ℕ} {S : Ord → (ℕ → Ord) → Prop} (hS : Sg R A b k r S) (h : k ≤ l) : Sg R A b l r S := by
  induction l, h using Nat.le_induction with
  | base => exact hS
  | succ l _ ih => exact ih.pad

theorem Sg.ex {k m r : ℕ} {S : Ord → (ℕ → Ord) → Prop} (hS : Sg R A b k (m + r) S) :
    Sg R A b (k + 1) r (fun L v => ∃ a : Fin m → Ord, (∀ i, a i < L) ∧ ¬ S L (push m a v)) := by
  obtain ⟨bs, p, h1, h2, h3⟩ := hS
  refine ⟨m :: bs, p, by simp [h1], ?_, fun L hL v => ?_⟩
  · have e : (m :: bs).sum + r = bs.sum + (m + r) := by simp [List.sum_cons]; omega
    rwa [e]
  · rw [sigma_cons]
    exact exists_congr fun a => and_congr_right fun _ => not_congr (h3 L hL _)

theorem Sg.false {k r : ℕ} (hr : 0 < r) : Sg R A b k r (fun _ _ => False) :=
  ((Sg.atom (.neg (.eqn 0 0)) ⟨hr, hr⟩).congr (fun _ _ v => by simp [Matrix.eval])).mono (Nat.zero_le k)

theorem Sg.and_const {k r : ℕ} (hr : 0 < r) (c : Prop) {S : Ord → (ℕ → Ord) → Prop} (hS : Sg R A b k r S) :
    Sg R A b k r (fun L v => c ∧ S L v) := by
  by_cases hc : c
  · exact hS.congr fun _ _ _ => by simp [hc]
  · exact (Sg.false hr).congr fun _ _ _ => by simp [hc]

theorem Sg.exFin {k r : ℕ} (hr : 0 < r) : ∀ {n : ℕ} {S : Fin n → Ord → (ℕ → Ord) → Prop},
    (∀ i, Sg R A b k r (S i)) → Sg R A b k r (fun L v => ∃ i, S i L v)
  | 0, _, _ => (Sg.false hr).congr fun _ _ _ => by simp
  | n + 1, S, h => ((h 0).or (Sg.exFin hr (fun i : Fin n => h i.succ))).congr fun _ _ _ => by
      rw [Fin.exists_fin_succ]

/-- `R n α β` carries the predicates with at most `n` blocks. -/
theorem Sg.transfer {k r n : ℕ} {S : Ord → (ℕ → Ord) → Prop} (hS : Sg R A b k r S) (hR : presents A b R)
    (hn : 0 < n) (hA : A n) (hk : k ≤ n) {α β : Ord} (h0 : 0 < α) (h : R n α β) (v : ℕ → Ord)
    (hv : ∀ i < r, v i < α) : S α v ↔ S β v := by
  obtain ⟨bs, p, h1, h2, h3⟩ := hS
  have H := (hR.2 n hn hA α β).1 h
  rw [h3 α h0, h3 β (h0.trans_le H.1)]
  exact H.2 bs (h1 ▸ hk) r p h2 v hv

theorem sg_le {r i j : ℕ} (k : ℕ) (hi : i < r) (hj : j < r) : Sg R A b k r (fun _ v => v i ≤ v j) :=
  ((Sg.atom (.le i j) ⟨hi, hj⟩).congr fun _ _ _ => Iff.rfl).mono (Nat.zero_le k)

theorem sg_row {r i j q : ℕ} (k : ℕ) (hq : A q) (hi : i < r) (hj : j < r) :
    Sg R A b k r (fun _ v => R q (v i) (v j)) :=
  ((Sg.atom (.row q i j) ⟨hi, hj⟩).congr fun _ _ _ => by simp [Matrix.eval, hq]).mono (Nat.zero_le k)

theorem sg_not_row {r i j q : ℕ} (k : ℕ) (hq : A q) (hi : i < r) (hj : j < r) :
    Sg R A b k r (fun _ v => ¬ R q (v i) (v j)) :=
  ((Sg.atom (.neg (.row q i j)) ⟨hi, hj⟩).congr fun _ _ _ => by simp [Matrix.eval, hq]).mono (Nat.zero_le k)

/-! ### `R m · L` expressed inside `L` -/

/-- `CP R L m w`: inside `L`, the point `w` behaves as one with `R m w L`. -/
def CP (R : Rows) (L : Ord) : ℕ → Ord → Prop
  | 0, _ => True
  | 1, w => ∀ z < L, w < z → R 1 w z
  | m + 2, w => ∀ z < L, w < z → CP R L (m + 1) z → R (m + 2) w z

theorem sg_not_CP : ∀ m, 1 ≤ m → (∀ r, 1 ≤ r → r ≤ m → A r) →
    Sg R A b m 1 (fun L v => ¬ CP R L m (v 0))
  | 0, h, _ => absurd h (by decide)
  | 1, _, hA => by
    refine (Sg.ex (m := 1) ((sg_le 0 (i := 0) (j := 1) (by omega) (by omega)).or
      (sg_row 0 (q := 1) (i := 1) (j := 0) (hA 1 le_rfl le_rfl) (by omega) (by omega)))).congr fun L _ v => ?_
    simp only [CP, not_forall]
    constructor
    · rintro ⟨z, hz, hw, h⟩
      refine ⟨fun _ => z, fun _ => hz, ?_⟩
      rw [push_lt _ v Nat.one_pos, push_ge _ v le_rfl]
      exact not_or.2 ⟨not_le.2 hw, h⟩
    · rintro ⟨a, ha, h⟩
      rw [push_lt _ v Nat.one_pos, push_ge _ v le_rfl, not_or] at h
      exact ⟨_, ha _, not_le.1 h.1, h.2⟩
  | m + 2, _, hA => by
    have ih := sg_not_CP (m + 1) (by omega) (fun r h1 h2 => hA r h1 (by omega))
    refine (Sg.ex (m := 1) (((sg_le (m + 1) (i := 0) (j := 1) (by omega) (by omega)).or
      (ih.ren (r' := 1 + 1) (fun i => i) (fun i hi => by omega))).or
      (sg_row (m + 1) (q := m + 2) (i := 1) (j := 0) (hA _ (by omega) le_rfl) (by omega) (by omega)))).congr
        fun L _ v => ?_
    simp only [CP, not_forall, Function.comp_apply]
    constructor
    · rintro ⟨z, hz, hw, hc, h⟩
      refine ⟨fun _ => z, fun _ => hz, ?_⟩
      rw [push_lt _ v Nat.one_pos, push_ge _ v le_rfl]
      exact not_or.2 ⟨not_or.2 ⟨not_le.2 hw, not_not.2 hc⟩, h⟩
    · rintro ⟨a, ha, h⟩
      rw [push_lt _ v Nat.one_pos, push_ge _ v le_rfl, not_or, not_or, not_not] at h
      exact ⟨_, ha _, not_le.1 h.1.1, h.1.2, h.2⟩

/-- Correctness of `CP` at a limit in which the lower rows are cofinal. -/
theorem CP_iff_of_cofinal (hR : presents A b R) {L : Ord} (hL : IsSuccLimit L) :
    ∀ (m : ℕ), 1 ≤ m → (∀ r, 1 ≤ r → r ≤ m → A r) →
      (∀ r, 1 ≤ r → r < m → ∀ p < L, ∃ w < L, p < w ∧ CP R L r w) →
      ∀ w < L, CP R L m w ↔ R m w L
  | 0, hm, _, _, _, _ => absurd hm (by decide)
  | 1, _, hA, _, w, hwL => by
    constructor
    · intro hc
      exact rowOne_right_at_limit hR (hA 1 le_rfl le_rfl) hwL
        (fun q hq => hL.isSuccPrelimit.lt_iff_exists_lt.mp hq) (fun z hwz hzL => by
          rcases lt_or_eq_of_le hwz with hlt | rfl
          · exact hc z hzL hlt
          · exact row_reflexive hR Nat.one_pos (hA 1 le_rfl le_rfl) w)
    · intro h1wL z hzL hwz
      exact rowOne_between hR (hA 1 le_rfl le_rfl) hwz.le hzL.le h1wL
  | m + 2, _, hA, hcof, w, hwL => by
    have hprev : ∀ z < L, CP R L (m + 1) z ↔ R (m + 1) z L :=
      CP_iff_of_cofinal hR hL (m + 1) (by omega) (fun r hr1 hr2 => hA r hr1 (by omega))
        (fun r hr1 hr2 => hcof r hr1 (by omega))
    constructor
    · intro hc
      let S : Set Ord := {z | z < L ∧ w < z ∧ CP R L (m + 1) z}
      have hSne : S.Nonempty := by
        obtain ⟨z, hzL, hwz, hcz⟩ := hcof (m + 1) (by omega) (by omega) w hwL
        exact ⟨z, hzL, hwz, hcz⟩
      have hSbdd : BddAbove S := ⟨L, fun z hz => hz.1.le⟩
      have hsSup : sSup S = L := by
        apply le_antisymm (csSup_le hSne fun z hz => hz.1.le)
        by_contra hlt
        have hlt' : sSup S < L := lt_of_not_ge hlt
        obtain ⟨z, hzL, hgz, hcz⟩ := hcof (m + 1) (by omega) (by omega) (max w (sSup S))
          (max_lt hwL hlt')
        have hzS : z ∈ S := ⟨hzL, (le_max_left _ _).trans_lt hgz, hcz⟩
        exact ((le_max_right _ _).trans_lt hgz).not_ge (le_csSup hSbdd hzS)
      rw [← hsSup]
      refine rowK_closed_right_of_chain hR (m + 2) (by omega) hA hSne hSbdd
        (fun z hz => hc z hz.1 hz.2.1 hz.2.2) ?_
      intro _ y hy z hz hyz
      exact rowK_preds_related hR (by omega) (fun r hr1 hr2 => hA r hr1 (by omega)) hyz
        ((hprev y hy.1).1 hy.2.2) ((hprev z hz.1).1 hz.2.2)
    · intro hmwL z hzL hwz hcz
      exact R3FirstLaws.row_succ_respects hR (by omega)
        (hA (m + 1) (by omega) (by omega)) (hA (m + 2) (by omega) le_rfl)
        hwz.le hmwL ((hprev z hzL).1 hcz)

/-- For `R n α β`, `α < β`: `CP` is correct for the rows below `n`, in `α` and in `β`. -/
theorem CP_iff (hR : presents A b R) {n : ℕ} (hA : ∀ r, 1 ≤ r → r ≤ n → A r) {α β : Ord} (hαβ : α < β)
    (h : R n α β) {m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (∀ w < α, CP R α m w ↔ R m w α) ∧ (∀ w < β, CP R β m w ↔ R m w β) := by
  have hAn : A n := hA n (by omega) le_rfl
  have hα : IsSuccLimit α := strict_row_source_isLimit hR (by omega) hAn hαβ h
  have hβ : IsSuccLimit β := strict_row_target_isLimit hR (hA 2 (by omega) (by omega)) (by omega) hAn hαβ h
  have cofα : ∀ r, 1 ≤ r → r < n → ∀ q < α, ∃ w < α, q < w ∧ CP R α r w := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ihr =>
      intro h1 h2 q hq
      obtain ⟨w, hw, hqw, hr⟩ := strict_higher_incoming_rowM hR r h1 (fun s g1 g2 => hA s g1 (by omega))
        (by omega) hAn hαβ h q hq
      exact ⟨w, hw, hqw, (CP_iff_of_cofinal hR hα r h1 (fun s g1 g2 => hA s g1 (by omega))
        (fun s g1 g2 => ihr s g2 g1 (by omega)) w hw).2 hr⟩
  have cofβ : ∀ r, 1 ≤ r → r + 2 ≤ n → ∀ q < β, ∃ w < β, q < w ∧ CP R β r w := by
    intro r h1 h2
    have s1 : Sg R A b (r + 1) 1 (fun L v => ∃ a : Fin 1 → Ord, (∀ i, a i < L) ∧
        ¬ (push 1 a v 0 ≤ push 1 a v 1 ∨ ¬ CP R L r (push 1 a v 0))) :=
      Sg.ex (m := 1) ((sg_le r (i := 0) (j := 1) (by omega) (by omega)).or
        ((sg_not_CP r h1 (fun s g1 g2 => hA s g1 (by omega))).ren (r' := 1 + 1) (fun i => i)
          (fun i hi => by omega)))
    have s2 := Sg.ex (m := 1) (r := 0) s1
    have key : ∀ L : Ord, (¬ ∃ a : Fin 1 → Ord, (∀ i, a i < L) ∧ ¬ ∃ c : Fin 1 → Ord, (∀ i, c i < L) ∧
        ¬ (push 1 c (push 1 a fun _ => 0) 0 ≤ push 1 c (push 1 a fun _ => 0) 1 ∨
          ¬ CP R L r (push 1 c (push 1 a fun _ => 0) 0))) ↔ ∀ q < L, ∃ w < L, q < w ∧ CP R L r w := by
      intro L
      constructor
      · intro H q hq
        by_contra hn
        refine H ⟨fun _ => q, fun _ => hq, ?_⟩
        rintro ⟨c, hc, h'⟩
        rw [push_lt c _ Nat.one_pos, push_ge c _ le_rfl, push_lt _ _ Nat.one_pos, not_or, not_not] at h'
        exact hn ⟨_, hc _, not_le.1 h'.1, h'.2⟩
      · rintro H ⟨a, ha, h'⟩
        obtain ⟨w, hw, hqw, hc⟩ := H _ (ha 0)
        refine h' ⟨fun _ => w, fun _ => hw, ?_⟩
        rw [push_lt _ _ Nat.one_pos, push_ge _ _ le_rfl, push_lt a _ Nat.one_pos, not_or, not_not]
        exact ⟨not_le.2 hqw, hc⟩
    refine (key β).1 fun H => (key α).2 (cofα r h1 (by omega)) ?_
    exact (s2.transfer hR (by omega) hAn (by omega) hα.bot_lt h (fun _ => 0)
      (fun i hi => absurd hi (Nat.not_lt_zero _))).2 H
  exact ⟨CP_iff_of_cofinal hR hα m hm (fun r g1 g2 => hA r g1 (by omega)) (fun r g1 g2 => cofα r g1 (by omega)),
    CP_iff_of_cofinal hR hβ m hm (fun r g1 g2 => hA r g1 (by omega)) (fun r g1 g2 => cofβ r g1 (by omega))⟩

/-! ### Reflection -/

/-- **Finite reflection with the relations to the target.** -/
theorem reflect (hR : presents A b R) {n : ℕ} (hn : 1 ≤ n) (hA : ∀ r, 1 ≤ r → r ≤ n → A r) {α β : Ord}
    (hαβ : α < β) (h : R n α β) {s t K : ℕ} (hK : ∀ r, 1 ≤ r → r ≤ K → A r) (x : Fin s → Ord) (y : Fin t → Ord)
    (hx : ∀ i, x i < α) (hy : ∀ j, α ≤ y j) (hyβ : ∀ j, y j < β) :
    ∃ y' : Fin t → Ord, (∀ j, y' j < α) ∧ (∀ i j, x i < y' j) ∧ (∀ i j, y i < y j → y' i < y' j) ∧
      (∀ k, 1 ≤ k → k ≤ K → ∀ i j, R k (x i) (y j) → R k (x i) (y' j)) ∧
      (∀ k, 1 ≤ k → k ≤ K → ∀ i j, R k (y i) (y j) → R k (y' i) (y' j)) ∧
      ∀ m, 1 ≤ m → m < n → ∀ j, R m (y j) β → R m (y' j) α := by
  have hAn : A n := hA n hn le_rfl
  have hα : IsSuccLimit α := strict_row_source_isLimit hR (by omega) hAn hαβ h
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨y, fun j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0, fun _ _ _ _ j => j.elim0,
      fun _ _ _ _ j => j.elim0, fun _ _ _ j => j.elim0⟩
  have hr : 0 < t + s := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  -- what may be wrong with a choice of the new points
  have b1 : Sg R A b k (t + s) (fun _ v => ∃ i : Fin s, ∃ j : Fin t, v j ≤ v (t + i)) :=
    Sg.exFin hr fun i => Sg.exFin hr fun j => sg_le k (by omega) (by omega)
  have b2 : Sg R A b k (t + s) (fun _ v => ∃ i : Fin t, ∃ j : Fin t, y i < y j ∧ v j ≤ v i) :=
    Sg.exFin hr fun i => Sg.exFin hr fun j => (sg_le k (by omega) (by omega)).and_const hr _
  have b3 : Sg R A b k (t + s) (fun _ v => ∃ q : Fin (K + 1), ∃ i : Fin s, ∃ j : Fin t,
      (1 ≤ q.val ∧ R q (x i) (y j)) ∧ ¬ R q (v (t + i)) (v j)) :=
    Sg.exFin hr fun q => Sg.exFin hr fun i => Sg.exFin hr fun j => by
      by_cases hq : 1 ≤ q.val
      · exact (sg_not_row k (hK q hq (by omega)) (by omega) (by omega)).and_const hr _
      · exact (Sg.false hr).congr fun _ _ _ => by simp [hq]
  have b4 : Sg R A b k (t + s) (fun _ v => ∃ q : Fin (K + 1), ∃ i : Fin t, ∃ j : Fin t,
      (1 ≤ q.val ∧ R q (y i) (y j)) ∧ ¬ R q (v i) (v j)) :=
    Sg.exFin hr fun q => Sg.exFin hr fun i => Sg.exFin hr fun j => by
      by_cases hq : 1 ≤ q.val
      · exact (sg_not_row k (hK q hq (by omega)) (by omega) (by omega)).and_const hr _
      · exact (Sg.false hr).congr fun _ _ _ => by simp [hq]
  have b5 : Sg R A b k (t + s) (fun L v => ∃ m : Fin (k + 1), ∃ j : Fin t,
      (1 ≤ m.val ∧ R m (y j) β) ∧ ¬ CP R L m (v j)) :=
    Sg.exFin hr fun m => Sg.exFin hr fun j => by
      by_cases hm : 1 ≤ m.val
      · exact ((((sg_not_CP m hm (fun r g1 g2 => hA r g1 (by omega))).ren (r' := t + s) (fun _ => j.val)
          (fun _ _ => by omega)).mono (by omega : m.val ≤ k)).congr fun _ _ _ => Iff.rfl).and_const hr _
      · exact (Sg.false hr).congr fun _ _ _ => by simp [hm]
  have B := Sg.ex (m := t) ((((b1.or b2).or b3).or b4).or b5)
  let v : ℕ → Ord := fun i => if hi : i < s then x ⟨i, hi⟩ else 0
  have hv : ∀ i < s, v i < α := fun i hi => by simp only [v, hi, dif_pos]; exact hx _
  have ev1 : ∀ (a : Fin t → Ord) (j : Fin t), push t a v j = a j := fun a j => push_lt a v j.isLt
  have ev2 : ∀ (a : Fin t → Ord) (i : Fin s), push t a v (t + i) = x i := fun a i => by
    rw [push_ge a v (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; simp [v]
  have T := (B.transfer hR (by omega) hAn le_rfl hα.bot_lt h v hv).2 ⟨y, hyβ, by
    simp only [ev1, ev2, not_or]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro ⟨i, j, hij⟩; exact (hij.trans_lt (hx i)).not_ge (hy j)
    · rintro ⟨i, j, h1, h2⟩; exact h1.not_ge h2
    · rintro ⟨q, i, j, h1, h2⟩; exact h2 h1.2
    · rintro ⟨q, i, j, h1, h2⟩; exact h2 h1.2
    · rintro ⟨m, j, h1, h2⟩
      exact h2 (((CP_iff hR hA hαβ h h1.1 m.isLt).2 _ (hyβ j)).2 h1.2)⟩
  obtain ⟨y', hy', T⟩ := T
  simp only [ev1, ev2, not_or] at T
  obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := T
  refine ⟨y', hy', fun i j => ?_, fun i j hij => ?_, fun q h1 h2 i j hq => ?_, fun q h1 h2 i j hq => ?_,
    fun m h1 h2 j hm => ?_⟩
  · by_contra hc; exact t1 ⟨i, j, not_lt.1 hc⟩
  · by_contra hc; exact t2 ⟨i, j, hij, not_lt.1 hc⟩
  · by_contra hc; exact t3 ⟨⟨q, by omega⟩, i, j, ⟨h1, hq⟩, hc⟩
  · by_contra hc; exact t4 ⟨⟨q, by omega⟩, i, j, ⟨h1, hq⟩, hc⟩
  · by_contra hc
    exact t5 ⟨⟨m, h2⟩, j, ⟨h1, hm⟩, fun hcp => hc (((CP_iff hR hA hαβ h h1 h2).1 _ (hy' j)).1 hcp)⟩

end LogicUnity.CrossRepo.PatMat
