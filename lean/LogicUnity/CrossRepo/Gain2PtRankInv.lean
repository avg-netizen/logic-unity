import LogicUnity.CrossRepo.Gain2PtRankMove
import LogicUnity.CrossRepo.DeepRequestsLimit

/-! **The regularity invariant of `evp`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTRANK-draft.md`).

A-R1002's invariant (`DeepRequestsLimit.inv`) holds for `evp`: plain lists are monotone in
the base, dominate it and have monotone excess; forest operators are regular; body counts
are monotone, stems raise and preserve good and regular operators; everything is monotone
in the frame values. The copy clause is now `max (pStem …) (preStem …)` (`mx`), and the
per-point stem `ptStem` is regular (`ptStem_reg`) and monotone in its increment, base stem
and count (`ptStem_le`). The Items invariant also records the invariant of the prefix. -/
namespace LogicUnity.CrossRepo.Gain2PtRankValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act Val.act_zero look pStem pchain
  pchain_succ pchain_raises pStem_raises)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.CrossRepo.DeepRequestsBound (Good TGood TLe LeFrom TRefl deepStem_le
  pStem_good pStem_trefl pchain_regular Delta_good Delta_le action_good)
open LogicUnity.CrossRepo.DeepRequestsLimit (FLe FLe.refl FLe.snoc PInv FInv BInv BInv.refl
  Reg TReg reg_iSup pStem_reg sub_mono incr_mono pinv_id pinv_add pinv_op finv_const finv_hier
  finv_mark binv_nil binv_add pmono_node pmono_req cmono_node cmono_req reg_action omop_reg
  Delta_reg)
open LogicUnity.CrossRepo.Gain2HeadCountOmega (ptStem ptStem_raises le_ptStem ptStem_good)

private abbrev O := Ordinal.{0}

/-! ### The maximum of two transformers -/

/-- Pointwise maximum of two transformers. -/
noncomputable def mx (T₁ T₂ : Transformer) : Transformer := fun g s => max (T₁ g s) (T₂ g s)

theorem copy_stem (b : Body) (k : Items) (ρ : List O) :
    (evp (.copy b k) ρ).stem =
      mx (pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val) (preStem (preA k ρ) (evp b ρ).stem (evp b ρ).val) := by
  rw [copy_eval]; rfl

theorem copy_val (b : Body) (k : Items) (ρ : List O) : (evp (.copy b k) ρ).val = fun _ => 0 := by
  rw [copy_eval]

theorem mx_raises {T₁ : Transformer} (h : Raises T₁) (T₂ : Transformer) : Raises (mx T₁ T₂) :=
  fun g hg s => lt_max_of_lt_left (h g hg s)

theorem mx_good {T₁ T₂ : Transformer} (h₁ : TGood T₁) (h₂ : ∀ g, Good g → Monotone (T₂ g)) :
    TGood (mx T₁ T₂) := fun g hg =>
  ⟨fun x => ((h₁ g hg).1 x).trans_le (le_max_left _ _),
    fun _ _ hxy => max_le_max ((h₁ g hg).2 hxy) (h₂ g hg hxy)⟩

theorem max_sub (a b c : O) : max a b - c = max (a - c) (b - c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (sub_mono h c)]
  · rw [max_eq_left h, max_eq_left (sub_mono h c)]

theorem reg_max {a b : Op} (ha : Reg a) (hb : Reg b) : Reg (fun y => max (a y) (b y)) := by
  refine ⟨⟨fun y => (ha.1.1 y).trans_le (le_max_left _ _),
    fun x y hxy => max_le_max (ha.1.2 hxy) (hb.1.2 hxy)⟩,
    fun y => (ha.2.1 y).trans (le_max_left _ _), fun _ _ hxy => ?_⟩
  dsimp only
  rw [max_sub, max_sub]
  exact max_le_max (ha.2.2 hxy) (hb.2.2 hxy)

theorem mx_reg {T₁ T₂ : Transformer} (h₁ : TReg T₁) (h₂ : TReg T₂) : TReg (mx T₁ T₂) :=
  fun g hg => reg_max (h₁ g hg) (h₂ g hg)

theorem mx_zero (T : Transformer) : mx T (fun _ _ => 0) = T := by
  funext g s; exact max_eq_left zero_le

theorem mx_le {σ : O} {T₁ T₂ T₁' T₂' : Transformer} (h₁ : TLe σ T₁ T₁') (h₂ : TLe σ T₂ T₂') :
    TLe σ (mx T₁ T₂) (mx T₁' T₂') := fun g h hg hh gh x hx =>
  max_le_max (h₁ g h hg hh gh x hx) (h₂ g h hg hh gh x hx)

theorem mx_ge_left {σ : O} {T T₁ : Transformer} (T₂ : Transformer) (h : TLe σ T T₁) :
    TLe σ T (mx T₁ T₂) := fun g h' hg hh gh x hx =>
  (h g h' hg hh gh x hx).trans (le_max_left _ _)

/-! ### The per-point stem -/

theorem pchain_reg {A V : O → O} {S : Transformer} (hS : TReg S) (hG : TGood S) (hr : Raises S)
    (hR : TRefl S) (hA : Monotone A) (hV : Monotone V) : ∀ n, TReg (pchain A S V n)
  | 0 => pStem_reg hS hG hr hR hA hV
  | n+1 => by
    rw [pchain_succ]
    obtain ⟨g, r⟩ := pchain_regular hG hr hR hA hV n
    exact pStem_reg (pchain_reg hS hG hr hR hA hV n) g (pchain_raises A hr V n) r hA monotone_const

theorem ptStem_reg {A V : O → O} {S : Transformer} (hS : TReg S) (hG : TGood S) (hr : Raises S)
    (hR : TRefl S) (hA : Monotone A) (hV : Monotone V) : TReg (ptStem A S V) := fun g hg =>
  reg_iSup (fun n : ℕ => pchain A S V n g) fun n => pchain_reg hS hG hr hR hA hV n g hg

/-- **`pchain` is monotone in the increment, the base stem and the count.** -/
theorem pchain_le {A A' V V' : O → O} {S S' : Transformer} {σ : O} (hG : TGood S)
    (hr : Raises S) (hr' : Raises S') (hR : TRefl S) (hA : Monotone A) (hV : Monotone V)
    (le : TLe σ S S') (AA : ∀ x, A x ≤ A' x) (VV : ∀ x, V x ≤ V' x) :
    ∀ n, TLe σ (pchain A S V n) (pchain A' S' V' n)
  | 0 => fun g h hg hh gh x hx => deepStem_le (AA x) hG hr hr' le (VV x) g h hg hh gh x hx
  | n+1 => by
    rw [pchain_succ, pchain_succ]
    intro g h hg hh gh x hx
    exact deepStem_le (AA x) (pchain_regular hG hr hR hA hV n).1 (pchain_raises A hr V n)
      (pchain_raises A' hr' V' n) (pchain_le hG hr hr' hR hA hV le AA VV n) le_rfl g h hg hh gh x hx

theorem ptStem_le {A A' V V' : O → O} {S S' : Transformer} {σ : O} (hG : TGood S)
    (hr : Raises S) (hr' : Raises S') (hR : TRefl S) (hA : Monotone A) (hV : Monotone V)
    (le : TLe σ S S') (AA : ∀ x, A x ≤ A' x) (VV : ∀ x, V x ≤ V' x) :
    TLe σ (ptStem A S V) (ptStem A' S' V') := fun g h hg hh gh x hx =>
  Ordinal.iSup_le fun n => (pchain_le hG hr hr' hR hA hV le AA VV n g h hg hh gh x hx).trans
    (le_ptStem A' S' V' h x n)

/-! ### The invariant -/

/-- The invariant of an Items list's prefix. -/
def PreOK (k : Items) : Prop := ∀ i, pfx k = some i → PInv (fun ρ => (evp i ρ).val)

theorem incrp_mono {i : Items} (hi : PInv (fun ρ => (evp i ρ).val)) (ρ : List O) :
    Monotone (incrp i ρ) := incr_mono hi ρ

theorem incrp_frame {i : Items} (hi : PInv (fun ρ => (evp i ρ).val)) {ρ ρ' : List O}
    (h : FLe ρ ρ') (x : O) : incrp i ρ x ≤ incrp i ρ' x :=
  sub_mono (hi.2 _ _ (h.snoc le_rfl) x) x

theorem binv_copyp (b : Body) (k : Items) (hb : BInv (evp b)) (hk : PInv (fun ρ => (evp k ρ).val))
    (hp : PreOK k) : BInv (evp (.copy b k)) := by
  have base : ∀ ρ, Raises (pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val) ∧
      TGood (pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val) ∧
      TReg (pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val) := fun ρ =>
    ⟨pStem_raises _ (hb.1 ρ).2.1 _,
      pStem_good (hb.1 ρ).2.2.1 (hb.1 ρ).2.1 (hb.refl ρ) (incr_mono hk ρ) (hb.1 ρ).1,
      pStem_reg (hb.1 ρ).2.2.2 (hb.1 ρ).2.2.1 (hb.1 ρ).2.1 (hb.refl ρ) (incr_mono hk ρ) (hb.1 ρ).1⟩
  have baseLe : ∀ ρ ρ', FLe ρ ρ' → ∀ σ, TLe σ (pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val)
      (pStem (incrp k ρ') (evp b ρ').stem (evp b ρ').val) := fun ρ ρ' h σ g g' hg hg' gg x hx =>
    deepStem_le (incrp_frame hk h x) (hb.1 ρ).2.2.1 (hb.1 ρ).2.1
      (hb.1 ρ').2.1 ((hb.2 ρ ρ' h).2 σ) ((hb.2 ρ ρ' h).1 x) g g' hg hg' gg x hx
  rcases hpk : pfx k with _ | i
  · have e : ∀ ρ, (evp (.copy b k) ρ).stem = pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val := by
      intro ρ; rw [copy_stem, preA, hpk]; exact mx_zero _
    refine ⟨fun ρ => ?_, fun ρ ρ' h => ?_⟩
    · rw [copy_val, e]; exact ⟨monotone_const, (base ρ).1, (base ρ).2.1, (base ρ).2.2⟩
    · rw [copy_val, copy_val, e, e]; exact ⟨fun _ => le_rfl, baseLe ρ ρ' h⟩
  · have hi := hp i hpk
    have e : ∀ ρ, (evp (.copy b k) ρ).stem = mx (pStem (incrp k ρ) (evp b ρ).stem (evp b ρ).val)
        (ptStem (incrp i ρ) (evp b ρ).stem (evp b ρ).val) := by
      intro ρ; rw [copy_stem, preA, hpk]; rfl
    refine ⟨fun ρ => ?_, fun ρ ρ' h => ?_⟩
    · rw [copy_val, e]
      have pg := ptStem_good (hb.1 ρ).2.2.1 (hb.1 ρ).2.1 (hb.refl ρ) (incrp_mono hi ρ) (hb.1 ρ).1
      exact ⟨monotone_const, mx_raises (base ρ).1 _, mx_good (base ρ).2.1 (fun g hg => (pg g hg).2),
        mx_reg (base ρ).2.2 (ptStem_reg (hb.1 ρ).2.2.2 (hb.1 ρ).2.2.1 (hb.1 ρ).2.1 (hb.refl ρ)
          (incrp_mono hi ρ) (hb.1 ρ).1)⟩
    · rw [copy_val, copy_val, e, e]
      refine ⟨fun _ => le_rfl, fun σ => mx_le (baseLe ρ ρ' h σ) ?_⟩
      exact ptStem_le (hb.1 ρ).2.2.1 (hb.1 ρ).2.1 (hb.1 ρ').2.1 (hb.refl ρ) (incrp_mono hi ρ)
        (hb.1 ρ).1 ((hb.2 ρ ρ' h).2 σ) (incrp_frame hi h) (hb.2 ρ ρ' h).1

def Inv : {z : Zone} → Term z → Prop
  | .body, t => BInv (evp t)
  | .forest, t => FInv (fun ρ => (evp t ρ).op)
  | .items, t => PInv (fun ρ => (evp t ρ).val) ∧ PreOK t
  | .roots, t | .kids, t => PInv (fun ρ => (evp t ρ).val)

theorem pfx_unit_eq {i j : Items} {l : Forest} (h : pfx (.unit i l) = some j) : j = i := by
  cases l <;> first | exact (Option.some.inj h).symm | exact absurd h (by simp [pfx])

set_option linter.unusedVariables false in
/-- **The regularity invariant holds for every term.** -/
theorem inv : ∀ {z : Zone} (t : Term z), Inv t
  | .body, .nil => binv_nil
  | .forest, .nil => finv_const reg_action
  | .roots, .nil | .kids, .nil => pinv_id
  | .items, .nil => ⟨pinv_id, fun _ h => absurd h (by simp [pfx])⟩
  | .forest, .node l k => finv_hier (inv l) (cmono_node (inv k).1)
  | .body, .node b k => binv_add (inv b) (cmono_node (inv k).1)
  | .roots, .node i k => pinv_add (inv i) (pmono_node (inv k))
  | .kids, .node i k => pinv_add (inv i) (pmono_node (inv k).1)
  | .items, .node i k => ⟨pinv_add (inv i).1 (pmono_node (inv k).1),
      fun j h => (Option.some.inj h) ▸ (inv i).1⟩
  | .items, .unit i l => ⟨pinv_op (inv i).1 (inv l), fun j h => (pfx_unit_eq h) ▸ (inv i).1⟩
  | .forest, .mark l b => finv_mark (inv l) (inv b)
  | .body, .copy b k => binv_copyp b k (inv b) (inv k).1 (inv k).2
  | .forest, .req c l k => finv_hier (inv l) (cmono_req (inv k).1 c)
  | .body, .req c b k => binv_add (inv b) (cmono_req (inv k).1 c)
  | .roots, .req c i k => pinv_add (inv i) (pmono_req (inv k).1 c)
  | .kids, .req c i k => pinv_add (inv i) (pmono_req (inv k).1 c)
  | .items, .req c i k => ⟨pinv_add (inv i).1 (pmono_req (inv k).1 c),
      fun j h => (Option.some.inj h) ▸ (inv i).1⟩
  | .items, .om i => ⟨pinv_op (inv i).1 (finv_const omop_reg), fun _ h => absurd h (by simp [pfx])⟩
  | .forest, .kf => finv_const omop_reg

theorem inv_body (b : Body) : BInv (evp b) := inv b
theorem inv_forest (l : Forest) : FInv (fun ρ => (evp l ρ).op) := inv l
theorem inv_items (k : Items) : PInv (fun ρ => (evp k ρ).val) := (inv k).1
theorem inv_pre (k : Items) : PreOK k := (inv k).2

theorem incrp_monotone (k : Items) (ρ : List O) : Monotone (incrp k ρ) :=
  incr_mono (inv_items k) ρ

end LogicUnity.CrossRepo.Gain2PtRankValue

#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.ptStem_le
#print axioms LogicUnity.CrossRepo.Gain2PtRankValue.inv
