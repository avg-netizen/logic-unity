import LogicUnity.CrossRepo.DeepRequestsLimitReg

/-! The regularity invariant of the A-R994 valuation `ev` (note `I1-GAIN2-LIMIT-draft.md`).

For every term of the request grammar and all frame stacks (no scoping hypothesis):
* plain zones: the value of the list is monotone in the base, dominates it, and its
  excess over the base is monotone (`PInv`);
* forests: the operator is regular (`Reg`, `FInv`);
* bodies: the count is monotone in the point, the stem raises, preserves monotone and
  regular operators (`BInv`);
and all three are monotone in the frame values (`FLe`, pointwise order on stacks of equal
length), the stems in the sense of `TLe` from every threshold.

The step that needs more than monotonicity is the excess of a list under a unit,
`op y - b = (y - b) + (op y - y)`: it is monotone because forest operators have
monotone excess. That in turn holds because every hierarchy from index 1 on is
additively principal above its argument (`hier_add_eq`). This makes the increment of
every copy head monotone in the point (`incr_mono`). -/
namespace LogicUnity.CrossRepo.DeepRequestsLimit

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots)

/-! ### Frame stacks -/

/-- Pointwise order on frame stacks of equal length. -/
def FLe (ρ ρ' : List O) : Prop := List.Forall₂ (· ≤ ·) ρ ρ'

theorem FLe.refl (ρ : List O) : FLe ρ ρ := List.forall₂_same.2 fun _ _ => le_rfl

theorem FLe.snoc {ρ ρ' : List O} (h : FLe ρ ρ') {s s' : O} (hs : s ≤ s') :
    FLe (ρ++[s]) (ρ'++[s']) :=
  List.rel_append h (List.Forall₂.cons hs List.Forall₂.nil)

theorem look_le {ρ ρ' : List O} (h : FLe ρ ρ') : ∀ c, look ρ c ≤ look ρ' c := by
  induction h with
  | nil => intro c; exact le_rfl
  | cons hab _ ih =>
    intro c
    cases c with
    | zero => simpa [look] using hab
    | succ c => simpa [look] using ih c

/-! ### Ordinal arithmetic -/

theorem sub_add_of_le {x a : O} (h : x ≤ a) (c : O) : (a + c) - x = (a - x) + c :=
  Ordinal.sub_eq_of_add_eq (by rw [← add_assoc,Ordinal.add_sub_cancel_of_le h])

theorem sub_split {x y z : O} (h1 : x ≤ y) (h2 : y ≤ z) : z - x = (y - x) + (z - y) :=
  Ordinal.sub_eq_of_add_eq (by
    rw [← add_assoc,Ordinal.add_sub_cancel_of_le h1,Ordinal.add_sub_cancel_of_le h2])

/-! ### The three invariants -/

def PInv (F : List O → O → O) : Prop :=
  (∀ ρ, Monotone (F ρ) ∧ (∀ b, b ≤ F ρ b) ∧ Monotone (fun b => F ρ b - b)) ∧
  ∀ ρ ρ', FLe ρ ρ' → ∀ b, F ρ b ≤ F ρ' b

def FInv (F : List O → Op) : Prop :=
  (∀ ρ, Reg (F ρ)) ∧ ∀ ρ ρ', FLe ρ ρ' → ∀ y, F ρ y ≤ F ρ' y

def BInv (F : List O → Val) : Prop :=
  (∀ ρ, Monotone (F ρ).val ∧ Raises (F ρ).stem ∧ TGood (F ρ).stem ∧ TReg (F ρ).stem) ∧
  ∀ ρ ρ', FLe ρ ρ' → (∀ s, (F ρ).val s ≤ (F ρ').val s) ∧ ∀ σ, TLe σ (F ρ).stem (F ρ').stem

theorem BInv.refl {F : List O → Val} (h : BInv F) (ρ : List O) : TRefl (F ρ).stem :=
  fun σ => (h.2 ρ ρ (FLe.refl ρ)).2 σ

/-- Monotone in the frames (plain zones). -/
def PMono (P : List O → O) : Prop := ∀ ρ ρ', FLe ρ ρ' → P ρ ≤ P ρ'

/-- Monotone in the frames and the point (forests and bodies). -/
def CMono (C : List O → O → O) : Prop := ∀ ρ ρ' s s', FLe ρ ρ' → s ≤ s' → C ρ s ≤ C ρ' s'

theorem pmono_node {K : List O → O → O} (hk : PInv K) : PMono (fun ρ => K ρ 0) :=
  fun ρ ρ' h => hk.2 ρ ρ' h 0

theorem pmono_req {K : List O → O → O} (hk : PInv K) (c : ℕ) : PMono (fun ρ => K ρ (look ρ c)) :=
  fun ρ ρ' h => ((hk.1 ρ).1 (look_le h c)).trans (hk.2 ρ ρ' h _)

theorem cmono_node {K : List O → O → O} (hk : PInv K) : CMono (fun ρ s => K (ρ++[s]) 0) :=
  fun _ _ _ _ h hs => hk.2 _ _ (h.snoc hs) 0

theorem cmono_req {K : List O → O → O} (hk : PInv K) (c : ℕ) :
    CMono (fun ρ s => K (ρ++[s]) (look (ρ++[s]) c)) :=
  fun _ _ _ _ h hs => ((hk.1 _).1 (look_le (h.snoc hs) c)).trans (hk.2 _ _ (h.snoc hs) _)

/-! ### Plain zones -/

theorem pinv_id : PInv (fun _ => id) :=
  ⟨fun _ => ⟨monotone_id,fun _ => le_rfl,fun x y _ => by simp⟩,fun _ _ _ _ => le_rfl⟩

theorem pinv_add {I : List O → O → O} (hi : PInv I) {P : List O → O} (hP : PMono P) :
    PInv (fun ρ x => I ρ x + ω^(P ρ)) := by
  refine ⟨fun ρ => ⟨fun x y hxy => add_le_add ((hi.1 ρ).1 hxy) le_rfl,
    fun b => ((hi.1 ρ).2.1 b).trans le_self_add,fun x y hxy => ?_⟩,
    fun ρ ρ' h b => add_le_add (hi.2 ρ ρ' h b) (opow_le_opow_right omega0_pos (hP ρ ρ' h))⟩
  dsimp only
  rw [sub_add_of_le ((hi.1 ρ).2.1 x),sub_add_of_le ((hi.1 ρ).2.1 y)]
  exact add_le_add ((hi.1 ρ).2.2 hxy) le_rfl

theorem pinv_op {I : List O → O → O} (hi : PInv I) {L : List O → Op} (hl : FInv L) :
    PInv (fun ρ x => L ρ (I ρ x)) := by
  refine ⟨fun ρ => ⟨fun x y hxy => (hl.1 ρ).1.2 ((hi.1 ρ).1 hxy),
    fun b => ((hi.1 ρ).2.1 b).trans ((hl.1 ρ).1.1 _).le,fun x y hxy => ?_⟩,
    fun ρ ρ' h b => ((hl.1 ρ).1.2 (hi.2 ρ ρ' h b)).trans (hl.2 ρ ρ' h _)⟩
  dsimp only
  rw [sub_split ((hi.1 ρ).2.1 x) ((hl.1 ρ).1.1 _).le,sub_split ((hi.1 ρ).2.1 y) ((hl.1 ρ).1.1 _).le]
  exact add_le_add ((hi.1 ρ).2.2 hxy) ((hl.1 ρ).2.2 ((hi.1 ρ).1 hxy))

/-! ### Forests -/

theorem finv_const {g : Op} (hg : Reg g) : FInv (fun _ => g) :=
  ⟨fun _ => hg,fun _ _ _ _ => le_rfl⟩

theorem finv_hier {L : List O → Op} (hl : FInv L) {C : List O → O → O} (hC : CMono C) :
    FInv (fun ρ s => Hier (L ρ) (ω^(C ρ s)) s) := by
  refine ⟨fun ρ => reg_hier (hl.1 ρ)
    (fun x y h => opow_le_opow_right omega0_pos (hC ρ ρ x y (FLe.refl ρ) h))
    (fun s => Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)),fun ρ ρ' h y => ?_⟩
  exact (Hier_le_from (hl.1 ρ).1 (hl.1 ρ').1.1 (σ := 0) (fun x _ => hl.2 ρ ρ' h x) _ y
    (zero_le (a := y))).trans
    (Hier_idx_mono (hl.1 ρ').1.1 y (opow_le_opow_right omega0_pos (hC ρ ρ' y y h le_rfl)))

theorem finv_mark {L : List O → Op} (hl : FInv L) {B : List O → Val} (hb : BInv B) :
    FInv (fun ρ s => (B ρ).act (L ρ) s) := by
  refine ⟨fun ρ => ?_,fun ρ ρ' h y => ?_⟩
  · exact it_var_reg (hb.1 ρ).2.2.2 (hb.1 ρ).2.1 (hl.1 ρ)
      (I := fun s => ω^((B ρ).val s)) (fun x y h => opow_le_opow_right omega0_pos ((hb.1 ρ).1 h))
  · exact it_le (hb.1 ρ).2.2.1 (hb.1 ρ).2.1 (hb.1 ρ').2.1 ((hb.2 ρ ρ' h).2 0) (hl.1 ρ).1
      (hl.1 ρ').1.1 (fun x _ => hl.2 ρ ρ' h x)
      (opow_le_opow_right omega0_pos ((hb.2 ρ ρ' h).1 y)) y (zero_le (a := y))

/-! ### Bodies -/

theorem binv_nil : BInv (fun _ => ⟨fun _ => 0,action 0,Delta⟩) :=
  ⟨fun _ => ⟨monotone_const,raises_B 0,Delta_good,Delta_reg⟩,
    fun _ _ _ => ⟨fun _ => le_rfl,Delta_le⟩⟩

theorem binv_add {B : List O → Val} (hb : BInv B) {C : List O → O → O} (hC : CMono C) :
    BInv (fun ρ => ⟨fun s => (B ρ).val s + ω^(C ρ s),action 0,(B ρ).stem⟩) :=
  ⟨fun ρ => ⟨fun x y h => add_le_add ((hb.1 ρ).1 h)
      (opow_le_opow_right omega0_pos (hC ρ ρ x y (FLe.refl ρ) h)),(hb.1 ρ).2⟩,
    fun ρ ρ' h => ⟨fun s => add_le_add ((hb.2 ρ ρ' h).1 s)
      (opow_le_opow_right omega0_pos (hC ρ ρ' s s h le_rfl)),(hb.2 ρ ρ' h).2⟩⟩

/-- **The increment of a copy head is monotone in the point.** -/
theorem incr_mono {K : List O → O → O} (hk : PInv K) (ρ : List O) :
    Monotone (fun s => K (ρ++[s]) s - s) := fun s _ h =>
  (sub_mono (hk.2 _ _ ((FLe.refl ρ).snoc h) s) s).trans ((hk.1 _).2.2 h)

theorem binv_copy {B : List O → Val} (hb : BInv B) {K : List O → O → O} (hk : PInv K) :
    BInv (fun ρ => ⟨fun _ => 0,action 0,
      pStem (fun s => K (ρ++[s]) s - s) (B ρ).stem (B ρ).val⟩) := by
  refine ⟨fun ρ => ⟨monotone_const,pStem_raises _ (hb.1 ρ).2.1 _,
    pStem_good (hb.1 ρ).2.2.1 (hb.1 ρ).2.1 (hb.refl ρ) (incr_mono hk ρ) (hb.1 ρ).1,
    pStem_reg (hb.1 ρ).2.2.2 (hb.1 ρ).2.2.1 (hb.1 ρ).2.1 (hb.refl ρ) (incr_mono hk ρ) (hb.1 ρ).1⟩,
    fun ρ ρ' h => ⟨fun _ => le_rfl,fun σ g g' hg hg' gg x hx => ?_⟩⟩
  exact deepStem_le (sub_mono (hk.2 _ _ (h.snoc le_rfl) x) x) (hb.1 ρ).2.2.1 (hb.1 ρ).2.1
    (hb.1 ρ').2.1 ((hb.2 ρ ρ' h).2 σ) ((hb.2 ρ ρ' h).1 x) g g' hg hg' gg x hx

/-! ### The invariant for `ev` -/

def Inv : {z : Zone} → Term z → Prop
  | .body, t => BInv (ev t)
  | .forest, t => FInv (fun ρ => (ev t ρ).op)
  | .roots, t | .kids, t | .items, t => PInv (fun ρ => (ev t ρ).val)

set_option linter.unusedVariables false in
/-- **The regularity invariant holds for every term.** -/
theorem inv : ∀ {z : Zone} (t : Term z), Inv t
  | .body, .nil => binv_nil
  | .forest, .nil => finv_const reg_action
  | .roots, .nil | .kids, .nil | .items, .nil => pinv_id
  | .forest, .node l k => finv_hier (inv l) (cmono_node (inv k))
  | .body, .node b k => binv_add (inv b) (cmono_node (inv k))
  | .roots, .node i k | .kids, .node i k | .items, .node i k =>
    pinv_add (inv i) (pmono_node (inv k))
  | .items, .unit i l => pinv_op (inv i) (inv l)
  | .forest, .mark l b => finv_mark (inv l) (inv b)
  | .body, .copy b k => binv_copy (inv b) (inv k)
  | .forest, .req c l k => finv_hier (inv l) (cmono_req (inv k) c)
  | .body, .req c b k => binv_add (inv b) (cmono_req (inv k) c)
  | .roots, .req c i k | .kids, .req c i k | .items, .req c i k =>
    pinv_add (inv i) (pmono_req (inv k) c)
  | .items, .om i => pinv_op (inv i) (finv_const omop_reg)
  | .forest, .kf => finv_const omop_reg

theorem inv_body (b : Body) : BInv (ev b) := inv b
theorem inv_forest (l : Forest) : FInv (fun ρ => (ev l ρ).op) := inv l
theorem inv_items (k : Items) : PInv (fun ρ => (ev k ρ).val) := inv k

/-- The increment of every copy head is monotone in the point. -/
theorem incr_monotone (k : Items) (ρ : List O) : Monotone (incr k ρ) :=
  incr_mono (inv_items k) ρ

end LogicUnity.CrossRepo.DeepRequestsLimit

#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.inv
#print axioms LogicUnity.CrossRepo.DeepRequestsLimit.incr_monotone
