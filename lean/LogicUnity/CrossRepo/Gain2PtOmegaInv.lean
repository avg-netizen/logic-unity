import LogicUnity.CrossRepo.Gain2PtOmegaValue

/-! **The regularity invariant of `evq`** (draft
`tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-PTOMEGA-draft.md`).

A-R1002's invariant (`PInv`/`FInv`/`BInv`) holds for `evq`. The Items invariant also
carries the invariant of the extra reading (`XInv`): `exq k ρ` is a weakly regular head
map, monotone in the frames. Then every copy head's map `hq k ρ` is a regular head map
(`hq_rmap`), monotone in the frames (`hq_frame`). -/
namespace LogicUnity.CrossRepo.Gain2PtOmegaValue

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Zone Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (Val look)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots)
open LogicUnity.CrossRepo.DeepRequestsBound (TLe)
open LogicUnity.CrossRepo.DeepRequestsLimit (FLe FLe.refl PInv FInv BInv BInv.refl sub_mono
  incr_mono pinv_id pinv_add pinv_op finv_const finv_hier finv_mark binv_nil binv_add pmono_node
  pmono_req cmono_node cmono_req reg_action omop_reg)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep

private abbrev O := Ordinal.{0}

/-- The invariant of the extra reading of a list. -/
def XInv (k : Items) : Prop :=
  (∀ ρ, WMap (exq k ρ)) ∧ ∀ ρ ρ' σ, FLe ρ ρ' → MLe σ (exq k ρ) (exq k ρ')

theorem xinv_zero {k : Items} (h : ∀ ρ, exq k ρ = fun _ _ _ _ => 0) : XInv k :=
  ⟨fun ρ => h ρ ▸ wmap_zero, fun ρ ρ' σ _ => by rw [h ρ, h ρ']; exact mle_zero _⟩

theorem incq_mono {k : Items} (hk : PInv (fun ρ => (evq k ρ).val)) (ρ : List O) :
    Monotone (incq k ρ) := incr_mono hk ρ

theorem incq_frame {k : Items} (hk : PInv (fun ρ => (evq k ρ).val)) {ρ ρ' : List O}
    (h : FLe ρ ρ') (x : O) : incq k ρ x ≤ incq k ρ' x :=
  sub_mono (hk.2 _ _ (h.snoc le_rfl) x) x

theorem hq_rmap {k : Items} (hk : PInv (fun ρ => (evq k ρ).val)) (hx : XInv k) (ρ : List O) :
    RMap (hq k ρ) := hd_rmap (incq_mono hk ρ) (hx.1 ρ)

theorem hq_frame {k : Items} (hk : PInv (fun ρ => (evq k ρ).val)) (hx : XInv k) {ρ ρ' : List O}
    (h : FLe ρ ρ') (σ : O) : MLe σ (hq k ρ) (hq k ρ') :=
  hd_le (incq_frame hk h) (hx.2 ρ ρ' σ h)

theorem rs_body {b : Body} (hb : BInv (evq b)) (ρ : List O) : RS (evq b ρ).stem :=
  ⟨(hb.1 ρ).2.1, (hb.1 ρ).2.2.1, hb.refl ρ, (hb.1 ρ).2.2.2⟩

theorem binv_copyq (b : Body) (k : Items) (hb : BInv (evq b)) (hk : PInv (fun ρ => (evq k ρ).val))
    (hx : XInv k) : BInv (evq (.copy b k)) := by
  refine ⟨fun ρ => ?_, fun ρ ρ' h => ⟨fun _ => le_rfl, fun σ => ?_⟩⟩
  · have r := (hq_rmap hk hx ρ).rs _ _ (rs_body hb ρ) (hb.1 ρ).1
    exact ⟨monotone_const, r.1, r.2.1, r.2.2.2⟩
  · exact hq_frame hk hx h σ _ _ _ _ (rs_body hb ρ) (rs_body hb ρ') (hb.1 ρ).1 (hb.1 ρ').1
      ((hb.2 ρ ρ' h).2 σ) (hb.2 ρ ρ' h).1

theorem xinv_pv {i : Items} (hi : PInv (fun ρ => (evq i ρ).val)) (hx : XInv i)
    {C : List O → O → O} (hC : ∀ ρ ρ' s s', FLe ρ ρ' → s ≤ s' → C ρ s ≤ C ρ' s')
    {k : Items} (e : ∀ ρ, exq k ρ = pv (fun s => ω^(C ρ s)) (hq i ρ)) : XInv k := by
  refine ⟨fun ρ => ?_, fun ρ ρ' σ h => ?_⟩
  · rw [e]
    exact pv_wmap (hq_rmap hi hx ρ)
      (fun x y hxy => opow_le_opow_right omega0_pos (hC ρ ρ x y (FLe.refl ρ) hxy))
  · rw [e, e]
    exact pv_le (hq_rmap hi hx ρ) (hq_rmap hi hx ρ')
      (fun x => opow_le_opow_right omega0_pos (hC ρ ρ' x x h le_rfl)) (hq_frame hi hx h σ)

def Inv : {z : Zone} → Term z → Prop
  | .body, t => BInv (evq t)
  | .forest, t => FInv (fun ρ => (evq t ρ).op)
  | .items, t => PInv (fun ρ => (evq t ρ).val) ∧ XInv t
  | .roots, t | .kids, t => PInv (fun ρ => (evq t ρ).val)

set_option linter.unusedVariables false in
/-- **The regularity invariant holds for every term.** -/
theorem inv : ∀ {z : Zone} (t : Term z), Inv t
  | .body, .nil => binv_nil
  | .forest, .nil => finv_const reg_action
  | .roots, .nil | .kids, .nil => pinv_id
  | .items, .nil => ⟨pinv_id, xinv_zero (fun _ => rfl)⟩
  | .forest, .node l k => finv_hier (inv l) (cmono_node (inv k).1)
  | .body, .node b k => binv_add (inv b) (cmono_node (inv k).1)
  | .roots, .node i k => pinv_add (inv i) (pmono_node (inv k))
  | .kids, .node i k => pinv_add (inv i) (pmono_node (inv k).1)
  | .items, .node i k => ⟨pinv_add (inv i).1 (pmono_node (inv k).1),
      xinv_pv (inv i).1 (inv i).2 (cmono_node (inv k).1) (fun _ => rfl)⟩
  | .items, .unit i l => ⟨pinv_op (inv i).1 (inv l), xinv_zero (fun _ => rfl)⟩
  | .forest, .mark l b => finv_mark (inv l) (inv b)
  | .body, .copy b k => binv_copyq b k (inv b) (inv k).1 (inv k).2
  | .forest, .req c l k => finv_hier (inv l) (cmono_req (inv k).1 c)
  | .body, .req c b k => binv_add (inv b) (cmono_req (inv k).1 c)
  | .roots, .req c i k => pinv_add (inv i) (pmono_req (inv k).1 c)
  | .kids, .req c i k => pinv_add (inv i) (pmono_req (inv k).1 c)
  | .items, .req c i k => ⟨pinv_add (inv i).1 (pmono_req (inv k).1 c),
      xinv_pv (inv i).1 (inv i).2 (cmono_req (inv k).1 c) (fun _ => rfl)⟩
  | .items, .om i => ⟨pinv_op (inv i).1 (finv_const omop_reg), xinv_zero (fun _ => rfl)⟩
  | .forest, .kf => finv_const omop_reg

theorem inv_body (b : Body) : BInv (evq b) := inv b
theorem inv_forest (l : Forest) : FInv (fun ρ => (evq l ρ).op) := inv l
theorem inv_items (k : Items) : PInv (fun ρ => (evq k ρ).val) := (inv k).1
theorem inv_x (k : Items) : XInv k := (inv k).2

theorem hq_reg (k : Items) (ρ : List O) : RMap (hq k ρ) := hq_rmap (inv_items k) (inv_x k) ρ

theorem incq_monotone (k : Items) (ρ : List O) : Monotone (incq k ρ) := incq_mono (inv_items k) ρ

theorem rs_stem (b : Body) (ρ : List O) : RS (evq b ρ).stem := rs_body (inv_body b) ρ

end LogicUnity.CrossRepo.Gain2PtOmegaValue

#print axioms LogicUnity.CrossRepo.Gain2PtOmegaValue.inv
