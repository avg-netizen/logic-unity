import LogicUnity.CrossRepo.Gain2PNUniform

/-!
# Hereditary numeral families and the empty-forest constructor

The full raw PN carrier contains nonmonotone families. This file gives the
actual hereditary carrier: a family is admitted when every level is HM.
Least suprema preserve admission, and the existing ordinary/request-owner
forestNil operation preserves this carrier and its hereditary order.
This is a constructor theorem, not a replacement of all recursive sem bases.
-/

namespace LogicUnity.CrossRepo.Gain2PNHereditary
open LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.Gain2BodyForest
open LogicUnity.CrossRepo.Gain2PNUniform

variable {X : Type 1} {S : SupBase X}

def GoodPN (S : SupBase X) (N : PN X) : Prop := ∀ e, HM S (e+2) (N e)

def LePN (S : SupBase X) (N M : PN X) : Prop := ∀ e, LeH S (e+2) (N e) (M e)

theorem LePN.refl (N : PN X) : LePN S N N := fun e => LeH.refl (e+2) _

theorem LePN.trans {N M K : PN X} (h : LePN S N M) (h' : LePN S M K) :
    LePN S N K := fun e => LeH.trans (e+2) (h e) (h' e)


/-- Every level of a Church exponent is hereditary for hereditary frame atoms. -/
theorem Ch_HM (A : Atoms X) (hA : ∀ c e, HM S (e+2) (A c e)) :
    ∀ (t : Cn) (d : ℕ), HM S (d+2) (Ch S.base A t d)
  | .nil, d => HM_id (d+1)
  | .node i k, d =>
    HM_comp (F := Ch S.base A k (d+1) (P S.base d)) (G := Ch S.base A i d)
      ((Ch_HM A hA k (d+1)).2 _ (HM_P d)) (Ch_HM A hA i d)
  | .req c i k, d =>
    HM_comp (F := Ch S.base A k (d+1) (A c (d+1) (P S.base d)))
      (G := Ch S.base A i d)
      ((Ch_HM A hA k (d+1)).2 _ ((hA c (d+1)).2 _ (HM_P d))) (Ch_HM A hA i d)

/-- Every Church count is hereditary as a functional of its iteration argument. -/
theorem Num_HM (A : Atoms X) (hA : ∀ c e, HM S (e+2) (A c e)) :
    ∀ (t : Cn) (d : ℕ), HM S (d+2) (Num S.base A t d)
  | .nil, d => ⟨fun _ _ _ _ _ => LeH.refl (d+1) _, fun _ _ => HM_id d⟩
  | .node i k, d =>
    HM_comp_family (A := Ch S.base A k d) (B := Num S.base A i d)
      (Ch_HM A hA k d) (Num_HM A hA i d)
  | .req c i k, d =>
    HM_comp_family (A := fun F => Ch S.base A k d (A c d F)) (B := Num S.base A i d)
      (HM_comp (F := Ch S.base A k d) (G := A c d) (Ch_HM A hA k d) (hA c d))
      (Num_HM A hA i d)

theorem numeral_good (A : Atoms X) (hA : ∀ c e, HM S (e+2) (A c e)) (t : Cn) :
    GoodPN S (fun e => Num S.base A t e) :=
  fun e => Num_HM A hA t e

theorem const_numeral_good (a : ℕ → O) (t : Cn) :
    GoodPN S (fun e => Num S.base (cAtoms S a) t e) :=
  numeral_good (cAtoms S a) (HM_cAtoms a) t

/-- An arbitrary hereditary owner action; identity for an ordinary owner. -/
def ownerAction (Atm : AtomFam) (S : SupBase X) : Option ℕ → (e : ℕ) → Fn X (e+2)
  | none, _ => fun G => G
  | some c, e => Atm X S.base c e

def OwnerGood (Atm : AtomFam) (S : SupBase X) (own : Option ℕ) : Prop :=
  ∀ e, HM S (e+2) (ownerAction Atm S own e)

theorem ownerGood_none (Atm : AtomFam) : OwnerGood Atm S none :=
  fun e => HM_id (e+1)

theorem ownerGood_some (Atm : AtomFam) (c : ℕ)
    (h : ∀ e, HM S (e+2) (Atm X S.base c e)) : OwnerGood Atm S (some c) := h

theorem ownerGood_const (Atm : AtomFam) (a : ℕ → O)
    (h : Atm X S.base = cAtoms S a) (own : Option ℕ) : OwnerGood Atm S own := by
  cases own with
  | none => exact ownerGood_none Atm
  | some c =>
    apply ownerGood_some Atm c
    intro e
    rw [h]
    exact HM_cAtoms a c e

/-- The existing forestNil formula with its owner action exposed. -/
theorem forestNil_apply (Atm : AtomFam) (own : Option ℕ)
    (N : PN X) (e : ℕ) (G : Fn X (e+1)) (x : Fn X e) :
    forestNil Atm S.base own N e G x =
      N (e+1) (P S.base e) (ownerAction Atm S own e G) (N e G x) := by
  cases own <;> rfl

/-- Both owner forms of the actual empty-forest constructor preserve
hereditary numeral families when their owner action is hereditary. -/
theorem forestNil_good (Atm : AtomFam) (own : Option ℕ)
    (hown : OwnerGood Atm S own) {N : PN X} (hN : GoodPN S N) :
    GoodPN S (forestNil Atm S.base own N) := by
  intro e
  have hup : HM S (e+2)
      (fun G => N (e+1) (P S.base e) (ownerAction Atm S own e G)) :=
    HM_comp ((hN (e+1)).2 _ (HM_P e)) (hown e)
  have hh := HM_comp_family hup (hN e)
  convert hh using 1
  funext G x
  exact forestNil_apply Atm own N e G x

/-- Pointwise comparison on hereditary arguments is preserved by forestNil,
including the ordinary owner that fails on the unrestricted raw PN carrier. -/
theorem forestNil_mono (Atm : AtomFam) (own : Option ℕ)
    (hown : OwnerGood Atm S own) {N M : PN X}
    (hN : GoodPN S N) (hM : GoodPN S M) (hNM : LePN S N M) :
    LePN S (forestNil Atm S.base own N) (forestNil Atm S.base own M) := by
  intro e G hG x hx
  rw [forestNil_apply, forestNil_apply]
  have hD := (hown e).2 G hG
  have hU := ((hN (e+1)).2 _ (HM_P e)).2 _ hD
  exact LeH.trans e
    (hU.1 _ _ (((hN e).2 G hG).2 x hx) (((hM e).2 G hG).2 x hx)
      (hNM e G hG x hx))
    (hNM (e+1) (P S.base e) (HM_P e) (ownerAction Atm S own e G) hD
      (M e G x) (((hM e).2 G hG).2 x hx))

/-- The actual hereditary subcarrier of numeral families. -/
abbrev HPN (S : SupBase X) := {N : PN X // GoodPN S N}

def hpnBase (S : SupBase X) : Base (HPN S) where
  le N M := LePN S N.val M.val
  sup a := ⟨fun e => sup S.base (e+2) (fun n => (a n).val e),
    fun e => HM_sup (e+2) _ (fun n => (a n).property e)⟩
  refl N := LePN.refl N.val
  trans h h' := LePN.trans h h'
  le_sup a n e := le_sup' (e+2) (fun m => (a m).val e) n

/-- The hereditary subcarrier also has the ordinal suprema needed by the
same transfinite Church calculus. -/
noncomputable def hpnSupBase (S : SupBase X) : SupBase (HPN S) where
  base := hpnBase S
  sup_le a b h e := sup_le' (e+2) (fun n => (a n).val e) (b.val e) (fun n => h n e)
  ordSup l a := ⟨fun e => supI S (e+2) l (fun j => (a j).val e),
    fun e => HM_supI (e+2) l _ (fun j => (a j).property e)⟩
  le_ordSup l a j e := le_supI (e+2) l (fun i => (a i).val e) j
  ordSup_le l a b h e :=
    supI_le (e+2) l (fun j => (a j).val e) (b.val e) (fun j => h j e)

@[simp] theorem hpnSupBase_base : (hpnSupBase S).base = hpnBase S := rfl

/-- Restriction of the original operation, with its original values retained. -/
def forestNilHPN (Atm : AtomFam) (S : SupBase X) (own : Option ℕ)
    (hown : OwnerGood Atm S own) (N : HPN S) : HPN S :=
  ⟨forestNil Atm S.base own N.val, forestNil_good Atm own hown N.property⟩

@[simp] theorem forestNilHPN_val (Atm : AtomFam) (own : Option ℕ)
    (hown : OwnerGood Atm S own) (N : HPN S) :
    (forestNilHPN Atm S own hown N).val = forestNil Atm S.base own N.val := rfl

/-- Over the hereditary carrier the empty-forest operation is genuinely HM. -/
theorem forestNilHPN_HM (Atm : AtomFam) (own : Option ℕ)
    (hown : OwnerGood Atm S own) :
    HM (hpnSupBase S) 1 (forestNilHPN Atm S own hown) := by
  refine ⟨fun N M _ _ hNM => ?_, fun _ _ => trivial⟩
  exact forestNil_mono Atm own hown N.property M.property hNM

/-- Ordinary owners need no atom hypothesis. -/
theorem forestNilHPN_none_HM (Atm : AtomFam) :
    HM (hpnSupBase S) 1 (forestNilHPN Atm S none (ownerGood_none Atm)) :=
  forestNilHPN_HM Atm none (ownerGood_none Atm)

end LogicUnity.CrossRepo.Gain2PNHereditary
