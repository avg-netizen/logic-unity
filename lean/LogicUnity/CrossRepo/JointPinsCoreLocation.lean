import LogicUnity.CrossRepo.JointPinsCore
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Countable.Small

/-! Locating the least core point `C_E` of the joint-pin relation `E`.

Addresses all three questions of active target `JOINTPINS` in `ROADMAP.md` (after A-R1514):

1. **Countability, ZFC existence, and invariance (Question 2):**
   In any `OmegaRegular` well-order (in particular `Ordinal.{0}` or any well-order carrying a
   `NormalMeasure`), a countable core point exists in ZFC with no large-cardinal hypothesis
   (`exists_core_countable`), so the least core point `C_E` exists and has countable predecessors
   (`exists_least_core_zfc`, `least_core_lt_omega1`, `normalMeasure_least_core_countable`).
   Moreover, `Core a` for countable `a` is absolute under initial-segment embeddings between
   `OmegaRegular` well-orders (`core_initial_iff`, `least_core_invariant`).

2. **Finite positive demands and exact `ω`-stage closure (Question 1):**
   `Core a` holds iff `a` is closed under least tops of realizable finite positive `E`-demands
   with finite parameters below `a` (`core_iff_param_demands`). Iterating this one-step closure
   `ω` times from the bottom element gives `C_E` exactly (`least_core_eq_iterCore`), with stage 1
   equal to the unparameterized least-top supremum `S_top ≤ C_E` (`leastTop_lt_core`,
   `pointwiseLeast_lt_core`). Under the two hypotheses `PLAll` (every realizable finite positive
   demand has a pointwise-least copy) and `PLDown` (every point below the pointwise-least
   supremum occurs in a pointwise-least copy), `S_PL = S_top = C_E` (`core_of_pl`).

3. **Comparison with the ranks of Qi's clean patterns (Question 3):**
   Every valid clean Qi pattern with a `JointPins` certificate in `Ordinal.{0}` has raw rank at
   most the certificate's top (`hasRankRaw_le_cert_top`), hence strictly below every core point
   and in particular strictly below `C_E` (`hasRankRaw_lt_core`). Under a normal measure anywhere,
   every valid clean Qi pattern is ranked and has raw rank strictly below `C_E`
   (`clean_rank_lt_least_core_of_normalMeasure`). -/
namespace LogicUnity.CrossRepo.JointPinsCoreLocation

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ReflectionCertificates.CleanRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawCallOrder
open RawMacroLeaves RawTransientClosure RawAffineTransient
open LogicUnity.Lanes.AstraA8
open Ordinal

set_option linter.unusedSectionVars false

universe u v

/-! ### 1. `ω`-regular well-orders -/

/-- Every countable subset has a strict upper bound. -/
def OmegaRegular (Ω : Type u) [LinearOrder Ω] : Prop :=
  ∀ S : Set Ω, S.Countable → ∃ b : Ω, ∀ x ∈ S, x < b

section OmegaRegularBasic
variable {Ω : Type u} [LinearOrder Ω]

theorem OmegaRegular.nonempty (h : OmegaRegular Ω) : Nonempty Ω := by
  obtain ⟨b, _⟩ := h ∅ Set.countable_empty
  exact ⟨b⟩

theorem OmegaRegular.noMaxOrder (h : OmegaRegular Ω) : NoMaxOrder Ω :=
  ⟨fun a => by
    obtain ⟨b, hb⟩ := h {a} (Set.countable_singleton a)
    exact ⟨b, hb a rfl⟩⟩

theorem OmegaRegular.uncountable (h : OmegaRegular Ω) : Uncountable Ω := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨b, hb⟩ := h Set.univ Set.countable_univ
  exact lt_irrefl b (hb b trivial)

/-- Any well-order carrying a `NormalMeasure` is `ω`-regular. -/
theorem normalMeasure_omegaRegular (M : NormalMeasure Ω) : OmegaRegular Ω := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨b, _⟩ := M.U.nonempty_of_mem Filter.univ_mem
    exact ⟨b, by simp⟩
  · obtain ⟨f, hf⟩ := hS.exists_eq_range hne
    have hmem : (⋂ n : ℕ, Set.Ioi (f n)) ∈ M.U := M.countable _ (fun n => M.tail (f n))
    obtain ⟨b, hb⟩ := M.U.nonempty_of_mem hmem
    refine ⟨b, fun x hx => ?_⟩
    rw [hf] at hx
    obtain ⟨n, rfl⟩ := hx
    exact Set.mem_iInter.mp hb n

end OmegaRegularBasic

/-- `Ordinal.{0}` is `ω`-regular. -/
theorem ordinal_omegaRegular : OmegaRegular Ordinal.{0} := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
    refine ⟨⨆ n : ℕ, (f n + 1), fun x hx => ?_⟩
    obtain ⟨n, rfl⟩ := hx
    exact (lt_add_one (f n)).trans_le (Ordinal.le_iSup (fun m : ℕ => f m + 1) n)

/-- A countable initial segment in `Ordinal.{0}` lies strictly below `ω₁`. -/
theorem lt_omega1_of_countable_Iio {a : Ordinal.{0}} (h : (Set.Iio a).Countable) :
    a < (Cardinal.aleph 1).ord := by
  rw [Cardinal.lt_ord]
  induction a using Ordinal.inductionOn with
  | type α r =>
    haveI : Countable (Set.Iio (Ordinal.type r)) := h.to_subtype
    have hinj : Function.Injective
        (fun x : α => (⟨Ordinal.typein r x, Ordinal.typein_lt_type r x⟩ :
          Set.Iio (Ordinal.type r))) := fun x y hxy =>
      (Ordinal.typein_inj r).mp (congrArg Subtype.val hxy)
    haveI : Countable α := hinj.countable
    calc (Ordinal.type r).card = Cardinal.mk α := Ordinal.card_type r
      _ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
      _ < Cardinal.aleph 1 := by
          rw [← Cardinal.aleph_zero]
          exact Cardinal.aleph_lt_aleph.mpr (by norm_num)

/-! ### 2. Initial-segment fixing and parameterized countable hull -/

section ParamHull
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- An initial-segment embedding from a subset `B ⊇ Set.Iio a` into `Ω` fixes every element
below `a` pointwise. -/
theorem initialSeg_fix_of_Iio {B : Set Ω} {a : Ω} (sub : Set.Iio a ⊆ B)
    (f : InitialSeg ((· < ·) : B → B → Prop) ((· < ·) : Ω → Ω → Prop)) :
    ∀ (x : B), x.1 < a → f x = x.1 := by
  suffices H : ∀ (z : Ω), ∀ (hz : z ∈ B), z < a → f ⟨z, hz⟩ = z from
    fun x hx => H x.1 x.2 hx
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
  intro hz za
  apply le_antisymm
  · by_contra! lt
    obtain ⟨y, hy⟩ := f.mem_range_of_rel lt
    have yz : y < ⟨z, hz⟩ := f.map_rel_iff.mp (hy.symm ▸ lt)
    have eq := ih y.1 yz y.2 (lt_trans yz za)
    rw [eq] at hy
    exact (lt_irrefl z) (hy ▸ yz)
  · by_contra! lt
    have fza : f ⟨z, hz⟩ < a := lt.trans za
    have fzB : f ⟨z, hz⟩ ∈ B := sub fza
    have eq := ih (f ⟨z, hz⟩) lt fzB fza
    have inj : (⟨f ⟨z, hz⟩, fzB⟩ : B) = ⟨z, hz⟩ := f.injective eq
    have eqz : f ⟨z, hz⟩ = z := congrArg Subtype.val inj
    rw [eqz] at lt
    exact lt_irrefl z lt

/-- An initial-segment embedding `g : B ↪i Λ` where `B ⊆ Ω` contains `f '' Set.Iio a` for an
initial-segment embedding `f : Λ ↪i Ω` sends `f x` back to `x` for all `x < a`. -/
theorem initialSeg_pullback_fix {Λ : Type v} [LinearOrder Λ] [WellFoundedLT Λ]
    (f : InitialSeg ((· < ·) : Λ → Λ → Prop) ((· < ·) : Ω → Ω → Prop))
    {B : Set Ω} {a : Λ} (sub : f '' Set.Iio a ⊆ B)
    (g : InitialSeg ((· < ·) : B → B → Prop) ((· < ·) : Λ → Λ → Prop)) :
    ∀ (x : Λ) (hx : x < a), g ⟨f x, sub ⟨x, hx, rfl⟩⟩ = x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  intro hx
  apply le_antisymm
  · by_contra! lt
    obtain ⟨y, hy⟩ := g.mem_range_of_rel lt
    have yx : y < ⟨f x, sub ⟨x, hx, rfl⟩⟩ := g.map_rel_iff.mp (hy.symm ▸ lt)
    have yf : y.1 < f x := yx
    obtain ⟨z, hz⟩ := f.mem_range_of_rel yf
    have zx : z < x := f.map_rel_iff.mp (hz.symm ▸ yf)
    have hyeq : y = ⟨f z, sub ⟨z, zx.trans hx, rfl⟩⟩ := Subtype.ext hz.symm
    have eq := ih z zx (zx.trans hx)
    rw [hyeq, eq] at hy
    exact lt_irrefl x (hy ▸ zx)
  · by_contra! lt
    have gxa : g ⟨f x, sub ⟨x, hx, rfl⟩⟩ < a := lt.trans hx
    have eq := ih (g ⟨f x, sub ⟨x, hx, rfl⟩⟩) lt gxa
    have inj : (⟨f (g ⟨f x, sub ⟨x, hx, rfl⟩⟩), sub ⟨_, gxa, rfl⟩⟩ : B) =
        ⟨f x, sub ⟨x, hx, rfl⟩⟩ := g.injective eq
    have feq : f (g ⟨f x, sub ⟨x, hx, rfl⟩⟩) = f x := congrArg Subtype.val inj
    have eqx : g ⟨f x, sub ⟨x, hx, rfl⟩⟩ = x := f.injective feq
    rw [eqx] at lt
    exact lt_irrefl x lt

/-- Given a countable initial segment `Set.Iio a` and a finite set `F` in an uncountable
well-order `Ω`, there is a countable initial segment `Set.range f` and a map `h : Ω → Ω` sending
`F` into `Set.range f`, fixing `F ∩ Set.Iio a`, preserving `<`, and preserving/reflecting all
`E`-rows on `F`. -/
theorem reflect_param_countable [Uncountable Ω] {a : Ω} (ha : (Set.Iio a).Countable)
    (F : Finset Ω) (hne : F.Nonempty) :
    ∃ (B : Set Ω) (f : InitialSeg ((· < ·) : B → B → Prop) ((· < ·) : Ω → Ω → Prop)) (h : Ω → Ω),
      B.Countable ∧ (∀ p ∈ F, p ∈ B) ∧
      (∀ p ∈ F, h p ∈ Set.range f) ∧
      (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
      (∀ p ∈ F, p < a → h p = p) ∧
      (∀ m u v, (∀ i ≤ m, u i ∈ F ∧ v i ∈ F) → (E m u v ↔ E m (h ∘ u) (h ∘ v))) := by
  classical
  let A : Set Ω := Set.Iio a ∪ (F : Set Ω)
  have cA : A.Countable := ha.union F.countable_toSet
  have neA : A.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, Or.inr hp⟩
  obtain ⟨B, sub, cB, cl⟩ := countable_hull cA neA
  haveI : Countable B := cB.to_subtype
  rcases InitialSeg.total (α := B) (β := Ω) (· < ·) (· < ·) with f | f
  · have monoF : StrictMono f := fun x y h => f.map_rel_iff.mpr h
    have initF : ∀ x p, p < f x → p ∈ Set.range f := fun x p h => f.mem_range_of_rel h
    have monoV : StrictMono (Subtype.val : B → Ω) := fun _ _ h => h
    have subIio : Set.Iio a ⊆ B := fun x hx => sub (Or.inl hx)
    have subF : ∀ p ∈ F, p ∈ B := fun p hp => sub (Or.inr hp)
    obtain ⟨p₀, hp₀⟩ := hne
    let h : Ω → Ω := fun p => if hp : p ∈ B then f ⟨p, hp⟩ else p₀
    refine ⟨B, f, h, cB, subF, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [h, dif_pos (subF p hp)]
      exact ⟨⟨p, subF p hp⟩, rfl⟩
    · intro p hp q hq pq
      simp only [h, dif_pos (subF p hp), dif_pos (subF q hq)]
      exact monoF pq
    · intro p hp pa
      simp only [h, dif_pos (subF p hp)]
      exact initialSeg_fix_of_Iio subIio f ⟨p, subF p hp⟩ pa
    · intro m u v inF
      let uB : ℕ → B := fun i => if hi : i ≤ m then ⟨u i, subF _ (inF i hi).1⟩ else ⟨p₀, subF p₀ hp₀⟩
      let vB : ℕ → B := fun i => if hi : i ≤ m then ⟨v i, subF _ (inF i hi).2⟩ else ⟨p₀, subF p₀ hp₀⟩
      have eu : ∀ i ≤ m, (Subtype.val ∘ uB) i = u i := fun i hi => by simp [uB, hi]
      have ev : ∀ i ≤ m, (Subtype.val ∘ vB) i = v i := fun i hi => by simp [vB, hi]
      have ehu : ∀ i ≤ m, (f ∘ uB) i = (h ∘ u) i := fun i hi => by
        simp [uB, hi, h, dif_pos (subF _ (inF i hi).1)]
      have ehv : ∀ i ≤ m, (f ∘ vB) i = (h ∘ v) i := fun i hi => by
        simp [vB, hi, h, dif_pos (subF _ (inF i hi).2)]
      have c1 : E m u v ↔ E m (Subtype.val ∘ uB) (Subtype.val ∘ vB) :=
        ⟨fun H => H.congr (fun i hi => (eu i hi).symm) (fun i hi => (ev i hi).symm),
         fun H => H.congr eu ev⟩
      have c2 : E m uB vB ↔ E m (Subtype.val ∘ uB) (Subtype.val ∘ vB) :=
        E_closed monoV cl m uB vB
      have c3 : E m uB vB ↔ E m (f ∘ uB) (f ∘ vB) :=
        E_initial monoF initF m uB vB
      have c4 : E m (f ∘ uB) (f ∘ vB) ↔ E m (h ∘ u) (h ∘ v) :=
        ⟨fun H => H.congr ehu ehv,
         fun H => H.congr (fun i hi => (ehu i hi).symm) (fun i hi => (ehv i hi).symm)⟩
      exact c1.trans (c2.symm.trans (c3.trans c4))
  · exact absurd f.injective.countable (not_countable (α := Ω))

end ParamHull

/-! ### 3. Finite positive demands and exact `ω`-stage closure for `C_E` -/

section Demands
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A single positive `E`-row constraint on `k` points (width `m < k`). -/
abbrev RowReq (k : ℕ) := Σ m : Fin k, (Fin (m.1 + 1) → Fin k) × (Fin (m.1 + 1) → Fin k)

/-- A finite positive `E`-demand on `k` points. -/
abbrev PosDemand (k : ℕ) := Finset (RowReq k)

/-- Pad a finite tuple `Fin (m + 1) → Fin k` into `ℕ → Ω` via `v : Fin k → Ω`. -/
def padIdx {k m : ℕ} (v : Fin k → Ω) (d : Ω) (φ : Fin (m + 1) → Fin k) (i : ℕ) : Ω :=
  if hi : i < m + 1 then v (φ ⟨i, hi⟩) else d

/-- `v : Fin k → Ω` realizes the finite positive `E`-demand `D`. -/
def Realizes {k : ℕ} (D : PosDemand k) (v : Fin k → Ω) : Prop :=
  StrictMono v ∧ ∀ r ∈ D,
    E r.1.1 (padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
      (padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2)

/-- A finite positive `E`-demand on `k` points with fixed parameters below `a`. -/
abbrev ParamDemand (a : Ω) (k : ℕ) := (Fin k → Option (Set.Iio a)) × PosDemand k

/-- `v : Fin k → Ω` realizes the parameterized demand `q`. -/
def RealizesParam {a : Ω} {k : ℕ} (q : ParamDemand a k) (v : Fin k → Ω) : Prop :=
  Realizes q.2 v ∧ ∀ i p, q.1 i = some p → v i = p.1

/-- `t` is the least top among all realizations of `D`. -/
def LeastTop {k : ℕ} (D : PosDemand (k + 1)) (t : Ω) : Prop :=
  (∃ v, Realizes D v ∧ v (Fin.last k) = t) ∧ ∀ v, Realizes D v → t ≤ v (Fin.last k)

/-- `t` is the least top among all realizations of the parameterized demand `q`. -/
def LeastTopParam {a : Ω} {k : ℕ} (q : ParamDemand a (k + 1)) (t : Ω) : Prop :=
  (∃ v, RealizesParam q v ∧ v (Fin.last k) = t) ∧ ∀ v, RealizesParam q v → t ≤ v (Fin.last k)

/-- `v` is a pointwise-least realization of `D`. -/
def PointwiseLeast {k : ℕ} (D : PosDemand k) (v : Fin k → Ω) : Prop :=
  Realizes D v ∧ ∀ w, Realizes D w → ∀ i, v i ≤ w i

theorem exists_leastTopParam {a : Ω} {k : ℕ} {q : ParamDemand a (k + 1)}
    (h : ∃ v, RealizesParam q v) : ∃ t, LeastTopParam q t := by
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨t, ⟨v, hv, rfl⟩, min⟩ := (@wellFounded_lt Ω _ _).has_min
    {t : Ω | ∃ v, RealizesParam q v ∧ v (Fin.last k) = t} ⟨v₀ (Fin.last k), v₀, hv₀, rfl⟩
  exact ⟨v (Fin.last k), ⟨v, hv, rfl⟩, fun w hw => not_lt.mp (min _ ⟨w, hw, rfl⟩)⟩

theorem exists_leastTop {k : ℕ} {D : PosDemand (k + 1)} (h : ∃ v : Fin (k + 1) → Ω, Realizes D v) :
    ∃ t : Ω, LeastTop D t := by
  obtain ⟨v₀, hv₀⟩ := h
  obtain ⟨t, ⟨v, hv, rfl⟩, min⟩ := (@wellFounded_lt Ω _ _).has_min
    {t : Ω | ∃ v, Realizes D v ∧ v (Fin.last k) = t} ⟨v₀ (Fin.last k), v₀, hv₀, rfl⟩
  exact ⟨v (Fin.last k), ⟨v, hv, rfl⟩, fun w hw => not_lt.mp (min _ ⟨w, hw, rfl⟩)⟩

theorem Realizes.map {k : ℕ} {D : PosDemand k} {v : Fin k → Ω} (hv : Realizes D v)
    {F : Finset Ω} {h : Ω → Ω}
    (sub : ∀ i : Fin k, v i ∈ F)
    (mono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    (keep : ∀ m u w, E m u w → (∀ i ≤ m, u i ∈ F ∧ w i ∈ F) → E m (h ∘ u) (h ∘ w)) :
    Realizes D (h ∘ v) := by
  refine ⟨fun i j ij => mono _ (sub i) _ (sub j) (hv.1 ij), fun r hr => ?_⟩
  have hE := hv.2 r hr
  have inF : ∀ i ≤ r.1.1,
      padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1 i ∈ F ∧
      padIdx v (v ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2 i ∈ F := by
    intro i hi
    have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
    simp only [padIdx, dif_pos hi']
    exact ⟨sub _, sub _⟩
  refine (keep r.1.1 _ _ hE inF).congr (fun i hi => ?_) (fun i hi => ?_)
  · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
    simp only [Function.comp_apply, padIdx, dif_pos hi']
  · have hi' : i < r.1.1 + 1 := Nat.lt_succ_of_le hi
    simp only [Function.comp_apply, padIdx, dif_pos hi']

/-- Every realizable finite positive demand has its least top strictly below every core point. -/
theorem leastTop_lt_core [NoMaxOrder Ω] {a : Ω} (core : Core a) {k : ℕ}
    {D : PosDemand (k + 1)} {t : Ω} (ht : LeastTop D t) : t < a := by
  classical
  obtain ⟨v, hv, rfl⟩ := ht.1
  let F : Finset Ω := Finset.univ.image v
  have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
  obtain ⟨h, mono, -, bound, keep⟩ := core.reflect F
  have hv' : Realizes D (h ∘ v) := hv.map sub mono keep
  exact (ht.2 (h ∘ v) hv').trans_lt (bound _ (sub (Fin.last k)))

/-- Every pointwise-least copy of a finite positive demand lies strictly below every core point. -/
theorem pointwiseLeast_lt_core [NoMaxOrder Ω] {a : Ω} (core : Core a) {k : ℕ}
    {D : PosDemand k} {v : Fin k → Ω} (hv : PointwiseLeast D v) : ∀ i, v i < a := by
  classical
  let F : Finset Ω := Finset.univ.image v
  have sub (i : Fin k) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
  obtain ⟨h, mono, -, bound, keep⟩ := core.reflect F
  have hv' : Realizes D (h ∘ v) := hv.1.map sub mono keep
  intro i
  exact (hv.2 (h ∘ v) hv' i).trans_lt (bound _ (sub i))

/-- **Exact characterization of `Core a` via parameterized finite positive demands.**
`Core a` holds iff every realizable finite positive demand with fixed parameters `< a` has its
least top strictly below `a`. -/
theorem core_iff_param_demands [NoMaxOrder Ω] {a : Ω} :
    Core a ↔ ∀ k (q : ParamDemand a (k + 1)) t, LeastTopParam q t → t < a := by
  classical
  constructor
  · intro core k q t ht
    obtain ⟨v, hv, rfl⟩ := ht.1
    let F : Finset Ω := Finset.univ.image v
    have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
    obtain ⟨h, mono, fix, bound, keep⟩ := core.reflect F
    have hv' : RealizesParam q (h ∘ v) := by
      refine ⟨hv.1.map sub mono keep, fun i p hp => ?_⟩
      have eq := hv.2 i p hp
      change h (v i) = p.1
      rw [eq]
      exact fix p.1 (eq ▸ sub i) p.2
    exact (ht.2 (h ∘ v) hv').trans_lt (bound _ (sub (Fin.last k)))
  · intro closed c ac
    refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => ac.le⟩, fun F low => ?_⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp, by simp, by simp, fun _ _ _ h _ => h⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
      let e : Fin (k + 1) ↪o Ω := F.orderEmbOfFin hk
      have memF (i : Fin (k + 1)) : e i ∈ F := Finset.orderEmbOfFin_mem F hk i
      have surjF : ∀ p ∈ F, ∃ i : Fin (k + 1), e i = p := by
        intro p hp
        have hmem : p ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hp
        exact hmem
      let ps : Fin (k + 1) → Option (Set.Iio a) :=
        fun i => if h : e i < a then some ⟨e i, h⟩ else none
      let D : PosDemand (k + 1) :=
        Finset.univ.filter (fun r : RowReq (k + 1) =>
          E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
            (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
      have realE : RealizesParam (ps, D) e := by
        refine ⟨⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩, fun i p hp => ?_⟩
        simp only [ps] at hp
        split_ifs at hp with hlt
        exact congrArg Subtype.val (Option.some.inj hp)
      obtain ⟨t, ht⟩ := exists_leastTopParam ⟨e, realE⟩
      have ta : t < a := closed k (ps, D) t ht
      obtain ⟨w, hw, hwt⟩ := ht.1
      have w_lt_a (i : Fin (k + 1)) : w i < a := by
        rcases (Fin.le_last i).eq_or_lt with rfl | hlt
        · rwa [hwt]
        · exact (hw.1.1 hlt).trans (hwt ▸ ta)
      let h : Ω → Ω := fun p => if hp : p ∈ F then w (surjF p hp).choose else p
      have he (i : Fin (k + 1)) : h (e i) = w i := by
        have hp : e i ∈ F := memF i
        simp only [h, dif_pos hp]
        have eq := (surjF (e i) hp).choose_spec
        rw [e.injective eq]
      refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp q hq pq
        obtain ⟨i, rfl⟩ := surjF p hp
        obtain ⟨j, rfl⟩ := surjF q hq
        rw [he i, he j]
        exact hw.1.1 (e.strictMono.lt_iff_lt.mp pq)
      · intro p hp pa
        obtain ⟨i, rfl⟩ := surjF p hp
        rw [he i]
        exact hw.2 i ⟨e i, pa⟩ (by simp [ps, pa])
      · intro i hi hcF
        exact absurd (low _ hcF) (lt_irrefl _)
      · intro p hp
        obtain ⟨i, rfl⟩ := surjF p hp
        rw [he i]
        exact w_lt_a i
      · intro m u v hE inF
        have mk : m < k + 1 := by
          let g : Fin (m + 1) → Fin (k + 1) := fun i => (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose
          have ginj : Function.Injective g := by
            intro i j hij
            have eq1 := (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
            have eq2 := (surjF (u j.1) (inF j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
            have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
            by_contra hne'
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
            · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
            · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
          have hcard := Fintype.card_le_of_injective g ginj
          simpa using hcard
        let φ : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjF (u i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).1).choose
        let ψ : Fin (m + 1) → Fin (k + 1) :=
          fun i => (surjF (v i.1) (inF i.1 (Nat.le_of_lt_succ i.2)).2).choose
        have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
          (surjF (u i) (inF i hi).1).choose_spec
        have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = v i :=
          (surjF (v i) (inF i hi).2).choose_spec
        let r : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
        have hr : r ∈ D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
          refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
          · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
          · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
        have hEw := hw.1.2 r hr
        refine hEw.congr (fun i hi => ?_) (fun i hi => ?_)
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
          rw [← eφ i hi, he]
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
          rw [← eψ i hi, he]

/-- Every least top of a parameterized demand over a countable `Set.Iio a` has countable
predecessors. -/
theorem leastTopParam_countable [Uncountable Ω] {a : Ω} (ha : (Set.Iio a).Countable)
    {k : ℕ} {q : ParamDemand a (k + 1)} {t : Ω} (ht : LeastTopParam q t) :
    (Set.Iio t).Countable := by
  classical
  obtain ⟨v, hv, hvt⟩ := ht.1
  let F : Finset Ω := Finset.univ.image v
  have sub (i : Fin (k + 1)) : v i ∈ F := Finset.mem_image_of_mem v (Finset.mem_univ i)
  have hne : F.Nonempty := ⟨v 0, sub 0⟩
  obtain ⟨B, f, h, cB, -, inR, mono, fix, eqE⟩ := reflect_param_countable ha F hne
  have hv' : RealizesParam q (h ∘ v) := by
    refine ⟨hv.1.map sub mono (fun m u w hE inF => (eqE m u w inF).mp hE), fun i p hp => ?_⟩
    have eq := hv.2 i p hp
    change h (v i) = p.1
    rw [eq]
    exact fix p.1 (eq ▸ sub i) p.2
  have tle : t ≤ h (v (Fin.last k)) := ht.2 (h ∘ v) hv'
  have hmem : h (v (Fin.last k)) ∈ Set.range f := inR _ (sub (Fin.last k))
  obtain ⟨b, hb⟩ := hmem
  have subR : Set.Iio t ⊆ Set.range f := fun x hx =>
    f.mem_range_of_rel (hb.symm ▸ (hx.trans_le tle))
  haveI : Countable B := cB.to_subtype
  exact (Set.countable_range f).mono subR

end Demands

/-! ### 4. ZFC existence, countability, `ω`-stage closure, and absoluteness of `C_E` -/

section CoreLocation
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Downward-closed set of all points below `a` or at/below the least top of a realizable
parameterized demand over `Set.Iio a`. -/
def stepCoreSet (a : Ω) : Set Ω :=
  Set.Iio a ∪ ⋃ (p : Σ k : ℕ, ParamDemand a (k + 1)),
    {x : Ω | ∃ t, LeastTopParam p.2 t ∧ x ≤ t}

theorem stepCoreSet_downward {a x y : Ω} (hx : x ∈ stepCoreSet a) (yx : y ≤ x) :
    y ∈ stepCoreSet a := by
  rcases hx with h | h
  · exact Or.inl (yx.trans_lt h)
  · refine Or.inr ?_
    obtain ⟨_, ⟨p, rfl⟩, t, ht, xt⟩ := h
    exact Set.mem_iUnion.mpr ⟨p, t, ht, yx.trans xt⟩

theorem stepCoreSet_countable [Uncountable Ω] {a : Ω} (ha : (Set.Iio a).Countable) :
    (stepCoreSet a).Countable := by
  haveI : Countable (Set.Iio a) := ha.to_subtype
  refine ha.union (Set.countable_iUnion fun p => ?_)
  by_cases hex : ∃ t, LeastTopParam p.2 t
  · obtain ⟨t, ht⟩ := hex
    have hsub : {x : Ω | ∃ t', LeastTopParam p.2 t' ∧ x ≤ t'} ⊆ insert t (Set.Iio t) := by
      rintro x ⟨t', ht', xt'⟩
      have eq : t' = t := le_antisymm
        (let ⟨v, hv, hvt⟩ := ht.1; hvt ▸ ht'.2 v hv)
        (let ⟨v, hv, hvt⟩ := ht'.1; hvt ▸ ht.2 v hv)
      subst eq
      rcases xt'.eq_or_lt with rfl | lt
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ lt
    exact ((leastTopParam_countable ha ht).insert t).mono hsub
  · have hemp : {x : Ω | ∃ t, LeastTopParam p.2 t ∧ x ≤ t} = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ht, _⟩; exact hex ⟨t, ht⟩
    rw [hemp]
    exact Set.countable_empty

/-- Least strict upper bound of a countable downward-closed set in an `OmegaRegular` well-order. -/
noncomputable def leastStrictBound (hreg : OmegaRegular Ω) {S : Set Ω} (hS : S.Countable) : Ω :=
  (wellFounded_lt.has_min {b : Ω | ∀ x ∈ S, x < b} (hreg S hS)).choose

theorem leastStrictBound_gt (hreg : OmegaRegular Ω) {S : Set Ω} (hS : S.Countable) :
    ∀ x ∈ S, x < leastStrictBound hreg hS :=
  (wellFounded_lt.has_min {b : Ω | ∀ x ∈ S, x < b} (hreg S hS)).choose_spec.1

theorem leastStrictBound_le (hreg : OmegaRegular Ω) {S : Set Ω} (hS : S.Countable) {b : Ω}
    (hb : ∀ x ∈ S, x < b) : leastStrictBound hreg hS ≤ b :=
  not_lt.mp ((wellFounded_lt.has_min {b : Ω | ∀ x ∈ S, x < b} (hreg S hS)).choose_spec.2 b hb)

theorem Iio_leastStrictBound_eq (hreg : OmegaRegular Ω) {S : Set Ω} (hS : S.Countable)
    (down : ∀ {x y}, x ∈ S → y ≤ x → y ∈ S) :
    Set.Iio (leastStrictBound hreg hS) = S := by
  ext y
  constructor
  · intro hy
    have hnot : ¬ ∀ x ∈ S, x < y := fun hall =>
      (not_lt_of_ge (leastStrictBound_le hreg hS hall)) hy
    push Not at hnot
    obtain ⟨x, hx, yx⟩ := hnot
    exact down hx yx
  · intro hy
    exact leastStrictBound_gt hreg hS y hy

/-- One-step parameterized least-top closure on countable initial segments. -/
noncomputable def stepCore (hreg : OmegaRegular Ω) (a : Ω) (ha : (Set.Iio a).Countable) :
    {b : Ω // (Set.Iio b).Countable} :=
  haveI : Uncountable Ω := hreg.uncountable
  let hS := stepCoreSet_countable ha
  ⟨leastStrictBound hreg hS, by
    rw [Iio_leastStrictBound_eq hreg hS (fun hx yx => stepCoreSet_downward hx yx)]
    exact hS⟩

theorem le_stepCore (hreg : OmegaRegular Ω) (a : Ω) (ha : (Set.Iio a).Countable) :
    a ≤ (stepCore hreg a ha).1 := by
  by_contra! lt
  haveI : Uncountable Ω := hreg.uncountable
  have hmem : (stepCore hreg a ha).1 ∈ stepCoreSet a := Or.inl lt
  exact lt_irrefl _ (leastStrictBound_gt hreg (stepCoreSet_countable ha) _ hmem)

theorem stepCore_le_core (hreg : OmegaRegular Ω) {a b : Ω} (ha : (Set.Iio a).Countable)
    (ab : a ≤ b) (hb : Core b) : (stepCore hreg a ha).1 ≤ b := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  haveI : Uncountable Ω := hreg.uncountable
  refine leastStrictBound_le hreg (stepCoreSet_countable ha) (fun x hx => ?_)
  rcases hx with h | h
  · exact h.trans_le ab
  · obtain ⟨_, ⟨⟨k, q⟩, rfl⟩, t, ht, xt⟩ := h
    let q' : ParamDemand b (k + 1) :=
      (fun i => (q.1 i).map (fun p => ⟨p.1, p.2.trans_le ab⟩), q.2)
    have hreal : ∀ v, RealizesParam q v ↔ RealizesParam q' v := by
      intro v
      constructor
      · rintro ⟨hv, hp⟩
        refine ⟨hv, fun i p' hp' => ?_⟩
        simp only [q', Option.map_eq_some_iff] at hp'
        obtain ⟨p, hqp, rfl⟩ := hp'
        exact hp i p hqp
      · rintro ⟨hv, hp⟩
        refine ⟨hv, fun i p hqp => ?_⟩
        exact hp i ⟨p.1, p.2.trans_le ab⟩ (by simp [q', hqp])
    have ht' : LeastTopParam q' t :=
      ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
       fun v hv => ht.2 v ((hreal v).mpr hv)⟩
    exact xt.trans_lt (core_iff_param_demands.mp hb k q' t ht')

private theorem univ_nonempty (hreg : OmegaRegular Ω) : (Set.univ : Set Ω).Nonempty :=
  let ⟨x₀⟩ := hreg.nonempty; ⟨x₀, trivial⟩

/-- Least element of a nonempty well-order. -/
noncomputable def botElem (hreg : OmegaRegular Ω) : Ω :=
  ((@wellFounded_lt Ω _ _).has_min Set.univ (univ_nonempty hreg)).choose

theorem botElem_le (hreg : OmegaRegular Ω) (x : Ω) : botElem hreg ≤ x :=
  not_lt.mp (((@wellFounded_lt Ω _ _).has_min Set.univ (univ_nonempty hreg)).choose_spec.2 x trivial)

theorem Iio_botElem_empty (hreg : OmegaRegular Ω) : Set.Iio (botElem hreg) = ∅ := by
  ext x
  simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
  exact botElem_le hreg x

/-- `ω`-stage iteration of `stepCore` from `botElem`. -/
noncomputable def iterCore (hreg : OmegaRegular Ω) : ℕ → {b : Ω // (Set.Iio b).Countable}
  | 0 => ⟨botElem hreg, by rw [Iio_botElem_empty hreg]; exact Set.countable_empty⟩
  | n + 1 => stepCore hreg (iterCore hreg n).1 (iterCore hreg n).2

theorem iterCore_mono (hreg : OmegaRegular Ω) :
    Monotone (fun n => (iterCore hreg n).1) :=
  monotone_nat_of_le_succ fun n => le_stepCore hreg (iterCore hreg n).1 (iterCore hreg n).2

theorem iterCore_le_core (hreg : OmegaRegular Ω) {b : Ω} (hb : Core b) :
    ∀ n, (iterCore hreg n).1 ≤ b
  | 0 => botElem_le hreg b
  | n + 1 => stepCore_le_core hreg (iterCore hreg n).2 (iterCore_le_core hreg hb n) hb

/-- The limit of the `ω`-stage parameterized least-top closure. -/
noncomputable def coreLimit (hreg : OmegaRegular Ω) : Ω :=
  leastStrictBound hreg
    (Set.countable_iUnion fun n => (iterCore hreg n).2)

theorem Iio_coreLimit_eq (hreg : OmegaRegular Ω) :
    Set.Iio (coreLimit hreg) = ⋃ n : ℕ, Set.Iio (iterCore hreg n).1 := by
  refine Iio_leastStrictBound_eq hreg (Set.countable_iUnion fun n => (iterCore hreg n).2) ?_
  intro x y hx yx
  obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hx
  exact Set.mem_iUnion.mpr ⟨n, yx.trans_lt hxn⟩

theorem coreLimit_countable (hreg : OmegaRegular Ω) :
    (Set.Iio (coreLimit hreg)).Countable := by
  rw [Iio_coreLimit_eq hreg]
  exact Set.countable_iUnion fun n => (iterCore hreg n).2

theorem coreLimit_isCore (hreg : OmegaRegular Ω) : Core (coreLimit hreg) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  haveI : Uncountable Ω := hreg.uncountable
  rw [core_iff_param_demands]
  intro k q t ht
  have fin_stage : ∃ N : ℕ, ∀ i : Fin (k + 1), ∀ p, q.1 i = some p → p.1 < (iterCore hreg N).1 := by
    have each (i : Fin (k + 1)) : ∃ n : ℕ, ∀ p, q.1 i = some p → p.1 < (iterCore hreg n).1 := by
      cases hq : q.1 i with
      | none => exact ⟨0, by simp⟩
      | some p =>
        have hmem : p.1 ∈ ⋃ n : ℕ, Set.Iio (iterCore hreg n).1 := by
          rw [← Iio_coreLimit_eq hreg]; exact p.2
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
        exact ⟨n, fun p' hp' => by cases Option.some.inj hp'; exact hn⟩
    choose f hf using each
    refine ⟨Finset.univ.sup f, fun i p hp => ?_⟩
    exact (hf i p hp).trans_le (iterCore_mono hreg (Finset.le_sup (Finset.mem_univ i)))
  obtain ⟨N, hN⟩ := fin_stage
  let qN : ParamDemand (iterCore hreg N).1 (k + 1) :=
    (fun i => match h : q.1 i with
      | none => none
      | some p => some ⟨p.1, hN i p h⟩, q.2)
  have hreal : ∀ v, RealizesParam q v ↔ RealizesParam qN v := by
    intro v
    constructor
    · rintro ⟨hv, hp⟩
      refine ⟨hv, fun i p' hp' => ?_⟩
      simp only [qN] at hp'
      split at hp'
      · cases hp'
      · rename_i p hq
        have := Option.some.inj hp'
        rw [← this]
        exact hp i p hq
    · rintro ⟨hv, hp⟩
      refine ⟨hv, fun i p hq => ?_⟩
      have hp' : qN.1 i = some ⟨p.1, hN i p hq⟩ := by
        dsimp only [qN]
        split
        · simp_all
        · rename_i p' heq'
          have hpeq : p' = p := Option.some.inj (heq'.symm.trans hq)
          subst hpeq
          rfl
      exact hp i ⟨p.1, hN i p hq⟩ hp'
  have htN : LeastTopParam qN t :=
    ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
     fun v hv => ht.2 v ((hreal v).mpr hv)⟩
  have t_lt_next : t < (iterCore hreg (N + 1)).1 :=
    leastStrictBound_gt hreg (stepCoreSet_countable (iterCore hreg N).2) t
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, qN⟩, t, htN, le_rfl⟩))
  have next_le : (iterCore hreg (N + 1)).1 ≤ coreLimit hreg := by
    by_contra! lt
    exact lt_irrefl _ (leastStrictBound_gt hreg (Set.countable_iUnion fun n => (iterCore hreg n).2)
      (coreLimit hreg) (Set.mem_iUnion.mpr ⟨N + 1, lt⟩))
  exact t_lt_next.trans_le next_le

theorem coreLimit_least (hreg : OmegaRegular Ω) {b : Ω} (hb : Core b) :
    coreLimit hreg ≤ b := by
  refine leastStrictBound_le hreg (Set.countable_iUnion fun n => (iterCore hreg n).2) ?_
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact hn.trans_le (iterCore_le_core hreg hb n)

/-- **ZFC existence and countability of the least core point `C_E`.**
In any `ω`-regular well-order (in particular `Ordinal.{0}` and any well-order carrying a normal
measure), the least core point exists in ZFC, has countable predecessors, and equals the
`ω`-stage parameterized least-top closure `coreLimit`. -/
theorem exists_least_core_zfc (hreg : OmegaRegular Ω) :
    ∃ c : Ω, Core c ∧ (∀ b, Core b → c ≤ b) ∧ (Set.Iio c).Countable :=
  ⟨coreLimit hreg, coreLimit_isCore hreg, fun _ hb => coreLimit_least hreg hb,
    coreLimit_countable hreg⟩

/-- **Countability of `C_E` in `Ordinal.{0}`**: the least core point of `E` in `Ordinal.{0}`
exists in ZFC and lies strictly below `ω₁`. -/
theorem exists_least_core_ordinal_lt_omega1 :
    ∃ c : Ordinal.{0}, Core c ∧ (∀ b, Core b → c ≤ b) ∧ c < (Cardinal.aleph 1).ord := by
  obtain ⟨c, hc, hleast, hcnt⟩ := exists_least_core_zfc ordinal_omegaRegular
  exact ⟨c, hc, hleast, lt_omega1_of_countable_Iio hcnt⟩

/-- **Countability of the normal-measure least core point (A-R1514).** -/
theorem normalMeasure_least_core_countable (M : NormalMeasure Ω) {a : Ω}
    (ha : Core a) (hleast : ∀ b, Core b → a ≤ b) : (Set.Iio a).Countable := by
  have hreg := normalMeasure_omegaRegular M
  have eq : a = coreLimit hreg :=
    le_antisymm (hleast _ (coreLimit_isCore hreg)) (coreLimit_least hreg ha)
  rw [eq]
  exact coreLimit_countable hreg

/-- **No core point is the minimum element.** -/
theorem core_ne_bot (hreg : OmegaRegular Ω) {a : Ω} (ha : Core a) : botElem hreg < a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra! hle
  have eq : a = botElem hreg := le_antisymm hle (botElem_le hreg a)
  subst eq
  obtain ⟨c, hc⟩ := exists_gt (botElem hreg)
  obtain ⟨h, R⟩ := (ha c hc).respond {botElem hreg} (by simp [hc])
  have hlt : h (botElem hreg) < botElem hreg := R.bound _ (Finset.mem_singleton_self _)
  exact (not_lt_of_ge (botElem_le hreg _)) hlt

/-- **No core point is a successor** (`C_E` is a limit point). -/
theorem core_not_succ [NoMaxOrder Ω] {a x : Ω} (ha : Core a) : ¬ (x ⋖ a) := by
  intro hcov
  obtain ⟨c, hc⟩ := exists_gt a
  obtain ⟨h, R⟩ := (ha c hc).respond {x, a} (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [hcov.lt.trans hc, hc])
  have hx : h x = x := R.fix x (by simp) hcov.lt
  have hxa : x < h a := hx ▸ R.mono x (by simp) a (by simp) hcov.lt
  have haa : h a < a := R.bound a (by simp)
  exact hcov.2 hxa haa

/-- **Absoluteness of countable core points across initial-segment embeddings.** -/
theorem core_initial_iff {Λ : Type v} [LinearOrder Λ] [WellFoundedLT Λ]
    (hregΩ : OmegaRegular Ω)
    (f : InitialSeg ((· < ·) : Ω → Ω → Prop) ((· < ·) : Λ → Λ → Prop))
    {a : Ω} (ha : (Set.Iio a).Countable) :
    Core a ↔ Core (f a) := by
  classical
  have monoF : StrictMono f := fun x y h => f.map_rel_iff.mpr h
  have initF : ∀ x p, p < f x → p ∈ Set.range f := fun x p h => f.mem_range_of_rel h
  constructor
  · intro coreA c hc
    refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => hc.le⟩, fun F low => ?_⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨id, by simp, by simp, by simp, by simp, fun _ _ _ h _ => h⟩
    · let A : Set Λ := f '' Set.Iio a ∪ (F : Set Λ)
      have cA : A.Countable := (ha.image f).union F.countable_toSet
      have neA : A.Nonempty := by obtain ⟨p, hp⟩ := hne; exact ⟨p, Or.inr hp⟩
      obtain ⟨B, sub, cB, cl⟩ := countable_hull cA neA
      haveI : Countable B := cB.to_subtype
      haveI : Uncountable Ω := hregΩ.uncountable
      rcases InitialSeg.total (α := B) (β := Ω) (· < ·) (· < ·) with g | g
      · have monoG : StrictMono g := fun x y h => g.map_rel_iff.mpr h
        have initG : ∀ x p, p < g x → p ∈ Set.range g := fun x p h => g.mem_range_of_rel h
        have monoV : StrictMono (Subtype.val : B → Λ) := fun _ _ h => h
        have subF : ∀ p ∈ F, p ∈ B := fun p hp => sub (Or.inr hp)
        have subIio : f '' Set.Iio a ⊆ B := fun x hx => sub (Or.inl hx)
        obtain ⟨p₀, hp₀⟩ := hne
        let q : Λ → Ω := fun p => if hp : p ∈ B then g ⟨p, hp⟩ else g ⟨p₀, subF p₀ hp₀⟩
        let G : Finset Ω := F.image q
        haveI : NoMaxOrder Ω := hregΩ.noMaxOrder
        obtain ⟨h, hmono, hfix, hbound, hkeep⟩ := coreA.reflect G
        refine ⟨fun p => f (h (q p)), ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp r hr pr
          have qp : q p ∈ G := Finset.mem_image_of_mem q hp
          have qr : q r ∈ G := Finset.mem_image_of_mem q hr
          have qlt : q p < q r := by
            simp only [q, dif_pos (subF p hp), dif_pos (subF r hr)]
            exact monoG pr
          exact monoF (hmono _ qp _ qr qlt)
        · intro p hp pfa
          obtain ⟨x, rfl⟩ := initF a p pfa
          have xa : x < a := monoF.lt_iff_lt.mp pfa
          have qx : q (f x) = x := by
            simp only [q, dif_pos (subF (f x) hp)]
            exact initialSeg_pullback_fix f subIio g x xa
          rw [qx, hfix x (qx ▸ Finset.mem_image_of_mem q hp) xa]
        · intro i _ hcF
          exact absurd (low _ hcF) (lt_irrefl _)
        · intro p hp
          exact monoF (hbound _ (Finset.mem_image_of_mem q hp))
        · intro m u v hE inF
          let uB : ℕ → B := fun i => if hi : i ≤ m then ⟨u i, subF _ (inF i hi).1⟩ else ⟨p₀, subF p₀ hp₀⟩
          let vB : ℕ → B := fun i => if hi : i ≤ m then ⟨v i, subF _ (inF i hi).2⟩ else ⟨p₀, subF p₀ hp₀⟩
          have eu : ∀ i ≤ m, (Subtype.val ∘ uB) i = u i := fun i hi => by simp [uB, hi]
          have ev : ∀ i ≤ m, (Subtype.val ∘ vB) i = v i := fun i hi => by simp [vB, hi]
          have equ : ∀ i ≤ m, (g ∘ uB) i = (q ∘ u) i := fun i hi => by
            simp [uB, hi, q, dif_pos (subF _ (inF i hi).1)]
          have eqv : ∀ i ≤ m, (g ∘ vB) i = (q ∘ v) i := fun i hi => by
            simp [vB, hi, q, dif_pos (subF _ (inF i hi).2)]
          have h1 : E m uB vB :=
            (E_closed monoV cl m uB vB).mpr (hE.congr (fun i hi => (eu i hi).symm) (fun i hi => (ev i hi).symm))
          have h2 : E m (q ∘ u) (q ∘ v) :=
            ((E_initial monoG initG m uB vB).mp h1).congr equ eqv
          have h3 : E m (h ∘ q ∘ u) (h ∘ q ∘ v) :=
            hkeep m (q ∘ u) (q ∘ v) h2 fun i hi =>
              ⟨Finset.mem_image_of_mem q (inF i hi).1, Finset.mem_image_of_mem q (inF i hi).2⟩
          exact (E_initial monoF initF m (h ∘ q ∘ u) (h ∘ q ∘ v)).mp h3
      · exact absurd g.injective.countable (not_countable (α := Ω))
  · intro coreFA c ac
    have row : E 0 (fun _ => f a) (fun _ => f c) := coreFA (f c) (monoF ac)
    exact (E_initial monoF initF 0 (fun _ => a) (fun _ => c)).mpr row

/-- **Invariance of `C_E`**: the least core point is preserved by any initial-segment embedding
between `ω`-regular well-orders. -/
theorem least_core_invariant {Λ : Type v} [LinearOrder Λ] [WellFoundedLT Λ]
    (hregΩ : OmegaRegular Ω) (hregΛ : OmegaRegular Λ)
    (f : InitialSeg ((· < ·) : Ω → Ω → Prop) ((· < ·) : Λ → Λ → Prop)) :
    f (coreLimit hregΩ) = coreLimit hregΛ := by
  have cΩ : Core (f (coreLimit hregΩ)) :=
    (core_initial_iff hregΩ f (coreLimit_countable hregΩ)).mp (coreLimit_isCore hregΩ)
  apply le_antisymm
  · by_contra! lt
    obtain ⟨b, hb⟩ := f.mem_range_of_rel lt
    have b_lt : b < coreLimit hregΩ := f.map_rel_iff.mp (hb.symm ▸ lt)
    have b_cnt : (Set.Iio b).Countable :=
      (coreLimit_countable hregΩ).mono (fun x hx => hx.trans b_lt)
    have coreB : Core b :=
      (core_initial_iff hregΩ f b_cnt).mpr (hb ▸ coreLimit_isCore hregΛ)
    exact (not_lt_of_ge (coreLimit_least hregΩ coreB)) b_lt
  · exact coreLimit_least hregΛ cΩ

/-- Stage 1 of `iterCore` is the least strict upper bound of all unparameterized least tops. -/
theorem Iio_iterCore_one_eq_leastTops (hreg : OmegaRegular Ω) :
    Set.Iio (iterCore hreg 1).1 =
      ⋃ (p : Σ k : ℕ, PosDemand (k + 1)), {x : Ω | ∃ t, LeastTop p.2 t ∧ x ≤ t} := by
  haveI : Uncountable Ω := hreg.uncountable
  have h1 : Set.Iio (iterCore hreg 1).1 = stepCoreSet (botElem hreg) :=
    Iio_leastStrictBound_eq hreg (stepCoreSet_countable (iterCore hreg 0).2)
      (fun hx yx => stepCoreSet_downward hx yx)
  rw [h1, stepCoreSet, Iio_botElem_empty hreg, Set.empty_union]
  ext x
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Sigma.exists]
  constructor
  · rintro ⟨k, q, t, ht, xt⟩
    have hnone : ∀ i, q.1 i = none := by
      intro i
      cases hq : q.1 i with
      | none => rfl
      | some p => exact (not_lt_of_ge (botElem_le hreg p.1) p.2).elim
    have hiff : ∀ v, RealizesParam q v ↔ Realizes q.2 v := fun v =>
      ⟨fun h => h.1, fun h => ⟨h, fun i p hp => by rw [hnone i] at hp; cases hp⟩⟩
    exact ⟨k, q.2, t, ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hiff v).mp hv, hvt⟩,
      fun v hv => ht.2 v ((hiff v).mpr hv)⟩, xt⟩
  · rintro ⟨k, D, t, ht, xt⟩
    let q : ParamDemand (botElem hreg) (k + 1) := (fun _ => none, D)
    have hiff : ∀ v, RealizesParam q v ↔ Realizes D v := fun v =>
      ⟨fun h => h.1, fun h => ⟨h, fun _ _ hp => by cases hp⟩⟩
    exact ⟨k, q, t, ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hiff v).mpr hv, hvt⟩,
      fun v hv => ht.2 v ((hiff v).mp hv)⟩, xt⟩

/-- **Conditional closure for Question 1**: if every realizable finite positive demand has a
pointwise-least copy (`PLAll`) and every point below `s` appears in some pointwise-least copy
(`PLDown`), where `s` strictly bounds all pointwise-least copies, then `Core s` holds (hence
`s = C_E` when `s` is the supremum of pointwise-least tops). -/
theorem core_of_pl [NoMaxOrder Ω] {s : Ω}
    (plAll : ∀ k (D : PosDemand k),
      (∃ v : Fin k → Ω, Realizes D v) → ∃ v : Fin k → Ω, PointwiseLeast D v)
    (plDown : ∀ p, p < s → ∃ (k : ℕ) (D : PosDemand k) (v : Fin k → Ω) (i : Fin k),
      PointwiseLeast D v ∧ v i = p)
    (plBound : ∀ k (D : PosDemand k) (v : Fin k → Ω), PointwiseLeast D v → ∀ i, v i < s) :
    Core s := by
  classical
  intro c sc
  refine unfold_E.mpr ⟨⟨by omega, by omega, fun _ _ => sc.le⟩, fun F low => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, by simp, by simp, by simp, by simp, fun _ _ _ h _ => h⟩
  · let Flow := F.filter (· < s)
    have witness (p : {x // x ∈ Flow}) :
        ∃ (k : ℕ) (D : PosDemand k) (v : Fin k → Ω) (i : Fin k), PointwiseLeast D v ∧ v i = p.1 :=
      plDown p.1 (Finset.mem_filter.mp p.2).2
    choose kp Dp vp ip hplp heqp using witness
    let G : Finset Ω := F ∪ Flow.attach.biUnion (fun p => Finset.univ.image (vp p))
    have F_sub_G : F ⊆ G := Finset.subset_union_left
    have vp_sub_G (p : {x // x ∈ Flow}) (j : Fin (kp p)) : vp p j ∈ G :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_attach _ p, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have hneG : G.Nonempty := hne.mono F_sub_G
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hneG)
    let e : Fin (k + 1) ↪o Ω := G.orderEmbOfFin hk
    have memG (i : Fin (k + 1)) : e i ∈ G := Finset.orderEmbOfFin_mem G hk i
    have surjG : ∀ p ∈ G, ∃ i : Fin (k + 1), e i = p := by
      intro p hp
      have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
      exact hmem
    let DG : PosDemand (k + 1) :=
      Finset.univ.filter (fun r : RowReq (k + 1) =>
        E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
          (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
    have realE : Realizes DG e := ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2⟩
    obtain ⟨w, hw⟩ := plAll (k + 1) DG ⟨e, realE⟩
    let h : Ω → Ω := fun p => if hp : p ∈ G then w (surjG p hp).choose else p
    have he (i : Fin (k + 1)) : h (e i) = w i := by
      have hp : e i ∈ G := memG i
      simp only [h, dif_pos hp]
      rw [e.injective (surjG (e i) hp).choose_spec]
    have hle (p : Ω) (hp : p ∈ G) : h p ≤ p := by
      obtain ⟨i, rfl⟩ := surjG p hp
      rw [he i]
      exact hw.2 e realE i
    have hmonoG : ∀ p ∈ G, ∀ q ∈ G, p < q → h p < h q := by
      intro p hp q hq pq
      obtain ⟨i, rfl⟩ := surjG p hp
      obtain ⟨j, rfl⟩ := surjG q hq
      rw [he i, he j]
      exact hw.1.1 (e.strictMono.lt_iff_lt.mp pq)
    have hkeepG : ∀ m u v, E m u v → (∀ i ≤ m, u i ∈ G ∧ v i ∈ G) → E m (h ∘ u) (h ∘ v) := by
      intro m u v hE inG
      have mk : m < k + 1 := by
        let g : Fin (m + 1) → Fin (k + 1) := fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
        have ginj : Function.Injective g := by
          intro i j hij
          have eq1 := (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose_spec
          have eq2 := (surjG (u j.1) (inG j.1 (Nat.le_of_lt_succ j.2)).1).choose_spec
          have ueq : u i.1 = u j.1 := by rw [← eq1, ← eq2]; exact congrArg e hij
          by_contra hne'
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
          · exact (hE.shape.left i.1 j.1 hlt (Nat.le_of_lt_succ j.2)).ne ueq
          · exact (hE.shape.left j.1 i.1 hlt (Nat.le_of_lt_succ i.2)).ne ueq.symm
        simpa using Fintype.card_le_of_injective g ginj
      let φ : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (u i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).1).choose
      let ψ : Fin (m + 1) → Fin (k + 1) :=
        fun i => (surjG (v i.1) (inG i.1 (Nat.le_of_lt_succ i.2)).2).choose
      have eφ (i : ℕ) (hi : i ≤ m) : e (φ ⟨i, Nat.lt_succ_of_le hi⟩) = u i :=
        (surjG (u i) (inG i hi).1).choose_spec
      have eψ (i : ℕ) (hi : i ≤ m) : e (ψ ⟨i, Nat.lt_succ_of_le hi⟩) = v i :=
        (surjG (v i) (inG i hi).2).choose_spec
      let r : RowReq (k + 1) := ⟨⟨m, mk⟩, (φ, ψ)⟩
      have hr : r ∈ DG := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
        refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eφ i hi).symm
        · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi)]; exact (eψ i hi).symm
      refine (hw.1.2 r hr).congr (fun i hi => ?_) (fun i hi => ?_)
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
        rw [← eφ i hi, he]
      · simp only [r, padIdx, dif_pos (Nat.lt_succ_of_le hi), Function.comp_apply]
        rw [← eψ i hi, he]
    refine ⟨h, fun p hp q hq pq => hmonoG p (F_sub_G hp) q (F_sub_G hq) pq, ?_, ?_, ?_,
      fun m u v hE inF => hkeepG m u v hE fun i hi => ⟨F_sub_G (inF i hi).1, F_sub_G (inF i hi).2⟩⟩
    · intro p hp ps
      have hpFlow : p ∈ Flow := Finset.mem_filter.mpr ⟨hp, ps⟩
      let q : {x // x ∈ Flow} := ⟨p, hpFlow⟩
      have hrealq : Realizes (Dp q) (h ∘ vp q) :=
        (hplp q).1.map (vp_sub_G q) hmonoG hkeepG
      have hge : p ≤ h p := by
        have := (hplp q).2 (h ∘ vp q) hrealq (ip q)
        simpa [Function.comp_apply, heqp q] using this
      exact le_antisymm (hle p (F_sub_G hp)) hge
    · intro i _ hcF
      exact absurd (low _ hcF) (lt_irrefl _)
    · intro p hp
      obtain ⟨i, rfl⟩ := surjG p (F_sub_G hp)
      rw [he i]
      exact plBound (k + 1) DG w hw i

end CoreLocation

/-! ### 5. Comparison with the ranks of Qi's clean patterns (Question 3) -/

section CleanRanks

/-- **Any certified valid clean Qi pattern has raw rank at most the certificate's top point.** -/
theorem hasRankRaw_le_cert_top {S : Sys Ordinal.{0}} {P : Pat} {α : Ordinal.{0}}
    (hr : HasRankRaw P α) :
    ∀ {θ : ℕ → Ordinal.{0}}, Valid P → Clean P → Cert S P θ → α ≤ θ (P.length + 1) := by
  induction hr with
  | zero _ =>
    intro _ _ _ _
    exact zero_le
  | @del P α hc _ ih =>
    intro θ v cl c
    have size : 2 < P.length := by
      have := v.base_len
      by_contra! no
      have hz : Raw.case P = .zero := by simp [Raw.case, show P.length = 2 by omega]
      rw [hz] at hc; cases hc
    have hstep : rawStep P 0 = some P.dropLast := by simp [rawStep, hc]
    have v' : Valid P.dropLast := raw_call_valid v hstep
    have cl' : Clean P.dropLast := clean_step v cl ⟨0, hstep⟩
    obtain ⟨c', hlt⟩ := cert_dropLast c (by omega)
    exact (ih v' cl' c').trans hlt.le
  | @succ P α hc _ ih =>
    intro θ v cl c
    have size : 2 < P.length := by
      have := v.base_len
      by_contra! no
      have hz : Raw.case P = .zero := by simp [Raw.case, show P.length = 2 by omega]
      rw [hz] at hc; cases hc
    have hstep : rawStep P 0 = some P.dropLast := by simp [rawStep, hc]
    have v' : Valid P.dropLast := raw_call_valid v hstep
    have cl' : Clean P.dropLast := clean_step v cl ⟨0, hstep⟩
    obtain ⟨c', hlt⟩ := cert_dropLast c (by omega)
    have hle : α < θ (P.length + 1) := (ih v' cl' c').trans_lt hlt
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hle
  | @lim P f q hc hE _ ih =>
    intro θ v cl c
    refine Ordinal.iSup_le fun m => ?_
    have hstep : rawStep P m = some (q m) := by simp [rawStep, hc, hE m]
    have v' : Valid (q m) := raw_call_valid v hstep
    have cl' : Clean (q m) := clean_step v cl ⟨m, hstep⟩
    obtain ⟨Y, a, rfl, pa, le⟩ := limit_node v hc
    have hqm : q m = Y.take (a - 1) ++ copies a (Y.drop (a - 1)) (2 ^ (m + 1)) :=
      Option.some.inj (hstep.symm.trans (node_step v pa le m))
    have two : 2 ^ (m + 1) = (2 ^ (m + 1) - 1) + 1 := by
      have := Nat.one_le_two_pow (n := m + 1)
      omega
    obtain ⟨θ', c', inv⟩ := cert_copies S v pa le c (2 ^ (m + 1) - 1)
    rw [← two, ← hqm] at c'
    have lenQ : (Y.take (a - 1) ++ copies a (Y.drop (a - 1)) (2 ^ (m + 1))).length + 1 =
        a + (Y.length + 1 - a) * (2 ^ (m + 1) - 1) + (Y.length + 1 - a) := by
      simp only [List.length_append, List.length_take, copies_len, List.length_drop]
      have e1 : min (a - 1) Y.length = a - 1 := by omega
      rw [e1]
      have e2 : Y.length - (a - 1) = Y.length + 1 - a := by omega
      rw [e2]
      conv_lhs => rw [two, Nat.mul_succ]
      omega
    have hlt : θ' ((q m).length + 1) <
        θ ((Y ++ [nodeRow a (Y.length + 1)]).length + 1) := by
      rw [hqm, lenQ, inv _ le_rfl]
      exact c.mono _ _ (by simp; omega) (by simp)
    exact (ih m v' cl' c').trans hlt.le
  | @trans P q α hc hM _ ih =>
    intro θ v cl c
    have hstep : rawStep P 0 = some q := by simp [rawStep, hc, hM]
    have v' : Valid q := raw_call_valid v hstep
    have cl' : Clean q := clean_step v cl ⟨0, hstep⟩
    have size : 2 < P.length := by
      have := v.base_len
      by_contra! no
      have hz : Raw.case P = .zero := by simp [Raw.case, show P.length = 2 by omega]
      rw [hz] at hc; cases hc
    rcases nil_or_last P with rfl | ⟨Z, r, rfl⟩
    · simp at size
    have vz : Valid Z := by simpa using v.dropLast size
    have pre : Clean Z := clean_pre cl (List.prefix_append Z [r])
    have t := rowAt_last v
    have a : 3 ≤ hd r := by
      rcases cl r (by simp) (by rw [t.own]; have := vz.base_len; omega) with
        ⟨i, j, rfl⟩ | ⟨p, i, j, pa, rfl⟩ | h
      · exact ((root_case vz.starts).1 hc).elim
      · unfold Raw.case at hc
        rw [kind_concat (by have := vz.base_len; omega)] at hc
        simp at hc
        split_ifs at hc
      · exact h.1
    have co : copied (Z ++ [r]) ≠ none := by
      intro no
      unfold Raw.case at hc
      rw [if_neg size.ne', if_pos no] at hc
      contradiction
    have fit := fits_of_copy v a co
    have mr := m_run v pre a fit
    rw [mr] at hM
    have cp : copied (Z ++ [r]) = some q := by
      rw [copied_of_fits v a fit, ← Option.some.inj hM]
    obtain ⟨θ', c', hlt⟩ := cert_copied S v cp (fun r' hr' => by
      rw [List.getLast?_concat] at hr'
      exact Option.some.inj hr' ▸ a) c
    exact (ih v' cl' c').trans hlt.le

/-- **Every valid clean Qi pattern certified in `JointPins.system Ordinal.{0}` is ranked and has
raw rank strictly below every core point (in particular strictly below `C_E`).** -/
theorem hasRankRaw_lt_core {a : Ordinal.{0}} (core : Core a) {P : Pat}
    (v : Valid P) (cl : Clean P) (cert : ∃ θ, Cert (system Ordinal.{0}) P θ) :
    ∃ α : Ordinal.{0}, HasRankRaw P α ∧ α < a := by
  obtain ⟨θ, c⟩ := cert
  obtain ⟨θ', c', hlt⟩ := core.cert_below v c
  obtain ⟨α, hα⟩ := clean_ranked_of_cert (system Ordinal.{0}) v cl c'
  exact ⟨α, hα, (hasRankRaw_le_cert_top hα v cl c').trans_lt (hlt (P.length + 1) le_rfl)⟩

/-- **Under a normal measure anywhere, every valid clean Qi pattern is ranked and has raw rank
strictly below the least core point `C_E` of `Ordinal.{0}`.** -/
theorem clean_rank_lt_least_core_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) {P : Pat} (v : Valid P) (cl : Clean P) :
    ∃ α : Ordinal.{0}, HasRankRaw P α ∧ α < coreLimit ordinal_omegaRegular := by
  haveI : Uncountable Ordinal.{0} := ordinal_omegaRegular.uncountable
  obtain ⟨X, hX⟩ := cert_everywhere (Λ := Ordinal.{0}) M
  exact hasRankRaw_lt_core (coreLimit_isCore ordinal_omegaRegular) v cl ⟨X, hX P v⟩

end CleanRanks

end LogicUnity.CrossRepo.JointPinsCoreLocation

#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.exists_least_core_zfc
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.exists_least_core_ordinal_lt_omega1
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.normalMeasure_least_core_countable
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.core_ne_bot
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.core_not_succ
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.core_initial_iff
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.least_core_invariant
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.core_iff_param_demands
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.Iio_iterCore_one_eq_leastTops
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.leastTop_lt_core
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.pointwiseLeast_lt_core
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.core_of_pl
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.hasRankRaw_le_cert_top
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.hasRankRaw_lt_core
#print axioms LogicUnity.CrossRepo.JointPinsCoreLocation.clean_rank_lt_least_core_of_normalMeasure
