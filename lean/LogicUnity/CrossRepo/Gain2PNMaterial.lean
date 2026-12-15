import LogicUnity.CrossRepo.Gain2PNHereditary

/-!
# Actual changed-base material bounds for the gain-2 model fragment

The source certificate below includes arbitrary nil/node/req structure and nested
unit0 constructors, with request-owner forms tracked exactly. It supplies a
base-independent Church code whose interpretation equals the existing sem.
Constant-atom domination then follows hereditarily at PN X and every finite PN
tower. The full unrestricted pointwise move premises are not silently inferred.
-/

namespace LogicUnity.CrossRepo.Gain2PNMaterial
open Ordinal Order
open LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.Gain2BodyForest
open LogicUnity.CrossRepo.Gain2PNUniform
open LogicUnity.CrossRepo.Gain2PNHereditary

/-- A count read one level up on omega-iteration is the exponent reading. -/
theorem Num_P_eq_Ch {X : Type 1} (S : Base X) (A : Atoms X) :
    ∀ (t : Cn) (d : ℕ) (F : Fn X (d+1)),
      Num S A t (d+1) (P S d) F = Ch S A t d F
  | .nil, _, _ => rfl
  | .node i k, d, F => by
    change Ch S A k (d+1) (P S d) (Num S A i (d+1) (P S d) F) = _
    rw [Num_P_eq_Ch]
    rfl
  | .req c i k, d, F => by
    change Ch S A k (d+1) (A c (d+1) (P S d))
      (Num S A i (d+1) (P S d) F) = _
    rw [Num_P_eq_Ch]
    rfl

/-- A literal model term normalizes by the already exact unit0 laws.
No active forest, mark or copy constructor is included in this certificate. -/
inductive Normalizes : Tm .it → Option ℕ → Cn → Prop
  | nil (own : Option ℕ) : Normalizes .nil own .nil
  | node {i k : Tm .it} {own : Option ℕ} {ci ck : Cn} :
      Normalizes i own ci → Normalizes k none ck →
      Normalizes (.node i k) own (.node ci ck)
  | req {i k : Tm .it} {own : Option ℕ} {ci ck : Cn} (c : ℕ) :
      Normalizes i own ci → Normalizes k (some c) ck →
      Normalizes (.req c i k) own (.req c ci ck)
  | unit0_none {i : Tm .it} {ci : Cn} : Normalizes i none ci →
      Normalizes (.unit i .nil) none (.node ci ci)
  | unit0_some {i : Tm .it} {ci : Cn} (c : ℕ) : Normalizes i (some c) ci →
      Normalizes (.unit i .nil) (some c) (.req c ci ci)

/-- Exact adaptation to Gain2BodyForest.sem; independent of the choice of atoms. -/
theorem normalizes_sem {t : Tm .it} {own : Option ℕ} {c : Cn}
    (h : Normalizes t own c) (Atm : AtomFam) (n : ℕ) (X : Type 1) (S : Base X) :
    sem Atm t n own X S = fun e => Num S (Atm X S) c e := by
  induction h with
  | nil => rfl
  | @node i k own ci ck hi hk ihI ihK =>
    funext e G x
    change sem Atm k n none X S (e+1) (P S e) G
      (sem Atm i n own X S e G x) = _
    rw [ihI, ihK]
    dsimp only
    rw [Num_P_eq_Ch]
    rfl
  | @req i k own ci ck cap hi hk ihI ihK =>
    funext e G x
    change sem Atm k n (some cap) X S (e+1) (P S e) (Atm X S cap e G)
      (sem Atm i n own X S e G x) = _
    rw [ihI, ihK]
    dsimp only
    rw [Num_P_eq_Ch]
    rfl
  | @unit0_none i ci hi ih =>
    rw [sem_unit0_none]
    funext e G x
    change sem Atm i n none X S (e+1) (P S e) G
      (sem Atm i n none X S e G x) = _
    rw [ih]
    dsimp only
    rw [Num_P_eq_Ch]
    rfl
  | @unit0_some i ci cap hi ih =>
    rw [sem_unit0_some]
    funext e G x
    change sem Atm i n (some cap) X S (e+1) (P S e) (Atm X S cap e G)
      (sem Atm i n (some cap) X S e G x) = _
    rw [ih]
    dsimp only
    rw [Num_P_eq_Ch]
    rfl


/-- Certified material denotes a hereditary numeral family whenever its local
frame atoms are hereditary. -/
theorem normalizes_good {X : Type 1} (S : SupBase X) (Atm : AtomFam)
    (hA : ∀ cap e, HM S (e+2) (Atm X S.base cap e))
    {t : Tm .it} {own : Option ℕ} {c : Cn} (h : Normalizes t own c) (n : ℕ) :
    GoodPN S (sem Atm t n own X S.base) := by
  rw [normalizes_sem h]
  exact numeral_good (Atm X S.base) hA c

/-- The actual unit0 constructor preserves hereditary families in either
owner form. It applies to any owner denotation with the stated invariant. -/
theorem unit0_good {X : Type 1} (S : SupBase X) (Atm : AtomFam)
    (n : ℕ) (own : Option ℕ) (hown : OwnerGood Atm S own) (i : Tm .it)
    (hi : GoodPN S (sem Atm i n own X S.base)) :
    GoodPN S (sem Atm (.unit i .nil) n own X S.base) :=
  forestNil_good Atm own hown hi

theorem unit0_mono {X : Type 1} (S : SupBase X) (Atm : AtomFam)
    (n : ℕ) (own : Option ℕ) (hown : OwnerGood Atm S own) (i j : Tm .it)
    (hi : GoodPN S (sem Atm i n own X S.base))
    (hj : GoodPN S (sem Atm j n own X S.base))
    (hij : LePN S (sem Atm i n own X S.base) (sem Atm j n own X S.base)) :
    LePN S (sem Atm (.unit i .nil) n own X S.base)
      (sem Atm (.unit j .nil) n own X S.base) :=
  forestNil_mono Atm own hown hi hj hij

/-- Every original Church list has a literal model term. -/
def embed : Cn → Tm .it
  | .nil => .nil
  | .node i k => .node (embed i) (embed k)
  | .req c i k => .req c (embed i) (embed k)

theorem embed_normalizes : ∀ (c : Cn) (own : Option ℕ), Normalizes (embed c) own c
  | .nil, own => .nil own
  | .node i k, _ => .node (embed_normalizes i _) (embed_normalizes k _)
  | .req c i k, _ => .req c (embed_normalizes i _) (embed_normalizes k _)

theorem sem_embed (Atm : AtomFam) (n : ℕ) (own : Option ℕ)
    (X : Type 1) (S : Base X) (c : Cn) :
    sem Atm (embed c) n own X S = fun e => Num S (Atm X S) c e :=
  normalizes_sem (embed_normalizes c own) Atm n X S

section
variable {X : Type 1} (S : SupBase X) (Atm : AtomFam) (a : ℕ → O)
  (hAtm : Atm X S.base = cAtoms S a)
include hAtm

/-- The same ordinal code bounds material at any admissible landing base. -/
theorem material_exponent_bound {t : Tm .it} {own : Option ℕ} {c : Cn}
    (h : Normalizes t own c) (n d : ℕ) (G : Fn X (d+1))
    (hG : HM S (d+1) G) (hI : Infl S d G) :
    LeH S (d+1) (sem Atm t n own X S.base (d+1) (P S.base d) G)
      (itT S d G (ω ^ ov a c)) ∧
    HM S (d+1) (sem Atm t n own X S.base (d+1) (P S.base d) G) := by
  rw [normalizes_sem h]
  dsimp only
  rw [Num_P_eq_Ch, hAtm]
  exact Ch_uniform a c d G hG hI

/-- Constant atoms dominate normalized material under ordinal super-consistency,
in the hereditary order and on hereditary-monotone inflationary arguments. -/
theorem material_atom_bound {t : Tm .it} {own : Option ℕ} {c : Cn}
    (h : Normalizes t own c) (n d cap : ℕ) (G : Fn X (d+1))
    (hG : HM S (d+1) G) (hI : Infl S d G) (hcap : ov a c ≤ a cap) :
    LeH S (d+1) (sem Atm t n own X S.base (d+1) (P S.base d) G)
      (Atm X S.base cap d G) := by
  rw [hAtm]
  refine LeH.trans (d+1) (material_exponent_bound S Atm a hAtm h n d G hG hI).1 ?_
  intro x hx
  exact itT_count_mono hG hI hx (opow_le_opow_right omega0_pos hcap)


/-- A concrete request move for normalized source and material, on the admitted
hereditary/inflationary arguments. The atom-domination premise is discharged. -/
theorem reqLeaf_normalized_move {i L : Tm .it} {own : Option ℕ} {ci cL : Cn}
    (hi : Normalizes i own ci) (hL : Normalizes L none cL)
    (n d cap : ℕ) (hcap : ov a cL ≤ a cap) (G : Fn X (d+1))
    (hG : HM S (d+1) G) (hI : Infl S d G) (x : Fn X d) (hx : HM S d x) :
    LeH S d (sem Atm (.node i L) n own X S.base d G x)
      (sem Atm (.req cap i .nil) n own X S.base d G x) := by
  have hiG : GoodPN S (sem Atm i n own X S.base) :=
    normalizes_good S Atm (fun c e => by rw [hAtm]; exact HM_cAtoms a c e) hi n
  exact material_atom_bound S Atm a hAtm hL n d cap G hG hI hcap
    (sem Atm i n own X S.base d G x) (((hiG d).2 G hG).2 x hx)

end

/-- At the actual PN landing base, the mark0 material has the required bound
on hereditary-monotone forest arguments. -/
theorem mark0_material_bound {X : Type 1} (S : SupBase X) (Atm : AtomFam)
    (a : ℕ → O) (hAtm : Atm (PN X) (pnBase S.base) = cAtoms (pnSupBase S) a)
    {L : Tm .it} {c : Cn} (hL : Normalizes L none c) (n : ℕ)
    (hcap : ov a c ≤ a (n-1)) :
    LeH (pnSupBase S) 2
      (sem Atm L n none (PN X) (pnBase S.base) 2
        (P (pnBase S.base) 1) (P (pnBase S.base) 0))
      (Atm (PN X) (pnBase S.base) (n-1) 1 (P (pnBase S.base) 0)) :=
  material_atom_bound (pnSupBase S) Atm a hAtm hL n 1 (n-1)
    (P (pnBase S.base) 0) (HM_P 0) (P_infl 0) hcap

/-- The copy material has the corresponding hereditary bound one type higher. -/
theorem copy_material_bound {X : Type 1} (S : SupBase X) (Atm : AtomFam)
    (a : ℕ → O) (hAtm : Atm (PN X) (pnBase S.base) = cAtoms (pnSupBase S) a)
    {L : Tm .it} {c : Cn} (hL : Normalizes L none c) (n : ℕ)
    (hcap : ov a c ≤ a (n-1)) :
    LeH (pnSupBase S) 3
      (sem Atm L n none (PN X) (pnBase S.base) 3
        (P (pnBase S.base) 2) (P (pnBase S.base) 1))
      (cstep Atm S.base n) :=
  material_atom_bound (pnSupBase S) Atm a hAtm hL n 2 (n-1)
    (P (pnBase S.base) 1) (HM_P 1) (P_infl 1) hcap

/-- The same bound holds after any finite number of PN zone changes. -/
theorem tower_material_bound {X : Type 1} (S : SupBase X) (r : ℕ) (Atm : AtomFam)
    (a : ℕ → O)
    (hAtm : Atm (Tower X r) (towerBase S r).base = cAtoms (towerBase S r) a)
    {L : Tm .it} {own : Option ℕ} {c : Cn} (hL : Normalizes L own c)
    (n d cap : ℕ) (G : Fn (Tower X r) (d+1))
    (hG : HM (towerBase S r) (d+1) G) (hI : Infl (towerBase S r) d G)
    (hcap : ov a c ≤ a cap) :
    LeH (towerBase S r) (d+1)
      (sem Atm L n own (Tower X r) (towerBase S r).base (d+1)
        (P (towerBase S r).base d) G)
      (Atm (Tower X r) (towerBase S r).base cap d G) :=
  material_atom_bound (towerBase S r) Atm a hAtm hL n d cap G hG hI hcap

end LogicUnity.CrossRepo.Gain2PNMaterial
