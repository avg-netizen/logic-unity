import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbCol
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitNormal

/-!
# Normality goes down

`lev_sep`: separation for bounded formulas in L_δ[V], δ a limit. `normal_iff`: for a limit δ > κ, "V is a normal measure on κ for the sets and functions in L_δ[V]" is one formula in (L_δ[V], ∈, V) at κ.
`EMap.normal`: **so if J : L_d[W] → L_δ[V] is elementary with J κ' = κ and V is normal on κ at δ, then W is normal on κ' at d.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

/-- **Separation.** -/
theorem lev_sep {V : Set ZFSet.{u}} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin (n+1) → S.M) → Prop} (hQ : Bd (n+1) Q) (p : Fin n → ZFSet.{u})
    (hp : ∀ i, p i ∈ Lev V δ) {b : ZFSet.{u}} (hb : b ∈ Lev V δ) : ZFSet.sep (fun z => Q (ZV V) (Fin.snoc p z : Fin (n+1) → ZFSet.{u})) b ∈ Lev V δ := by
  choose f f1 f2 using fun i => lev_lt hδ (hp i)
  obtain ⟨β, b1, b2⟩ := lev_lt hδ hb
  let a := max β (Finset.univ.sup f)
  have ha : a < δ := max_lt b1 ((Finset.sup_lt_iff hδ.bot_lt).mpr fun i _ => f1 i)
  have pa (i) : p i ∈ Lev V a := lev_mono ((Finset.le_sup (f := f) (Finset.mem_univ i)).trans (le_max_right _ _)) (f2 i)
  have ba : b ∈ Lev V a := lev_mono (le_max_left _ _) b2
  obtain ⟨φ, hφ⟩ := (Bd.mem (f := fun _ x => x (Fin.last (n+1))) (g := fun _ x => x (Fin.last n)↟) ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩).and
    (hQ.rename (Fin.snoc (fun i => i↟↟) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2)))
  obtain ⟨χ, k⟩ := exists_full.{u+1} φ
  refine lev_mono (Order.succ_le_of_lt ha) ?_
  rw [lev_succ]
  refine ⟨n+1, χ, Fin.snoc (fun i => ⟨p i, pa i⟩) ⟨b, ba⟩, fun z => ?_⟩
  rw [ZFSet.mem_sep]
  have key (h : z ∈ Lev V a) : In' V (Lev V a) χ (Fin.snoc (Fin.snoc (fun i => ⟨p i, pa i⟩) ⟨b, ba⟩ : Fin (n+1) → Lev V a) ⟨z, h⟩) ↔ z ∈ b ∧ Q (ZV V) (Fin.snoc p z : Fin (n+1) → ZFSet.{u}) := by
    refine (k (levZ V a) _).trans ((lev_sat V a φ _).trans ((hφ (ZV V) _).symm.trans (and_congr ?_ ?_)))
    · change ((Fin.snoc (Fin.snoc (fun i => ⟨p i, pa i⟩) ⟨b, ba⟩ : Fin (n+1) → Lev V a) ⟨z, h⟩ : Fin (n+2) → Lev V a) (Fin.last (n+1))).1 ∈
        ((Fin.snoc (Fin.snoc (fun i => ⟨p i, pa i⟩) ⟨b, ba⟩ : Fin (n+1) → Lev V a) ⟨z, h⟩ : Fin (n+2) → Lev V a) (Fin.last n)↟).1 ↔ _
      rw [Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
    · refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  exact ⟨fun h => ⟨lev_transitive a _ ba _ h.1, (key _).mpr h⟩, fun ⟨h, m⟩ => (key h).mp m⟩

/-! ### Normality as a formula -/

section Formula
variable {n : ℕ}
def subF (x k : Fin n) : F n := all' fun w => imp' (mem' w x↟) (mem' w k↟)
def intF (z x y : Fin n) : F n := all' fun w => iff' (mem' w z↟) (and' (mem' w x↟) (mem' w y↟))
def difF (z x y : Fin n) : F n := all' fun w => iff' (mem' w z↟) (and' (mem' w x↟) (not' (mem' w y↟)))
def finF (z k a : Fin n) : F n := all' fun w => iff' (mem' w z↟) (and' (mem' w k↟) (mem' a↟ w))
def regF (r k f : Fin n) : F n := all' fun w => iff' (mem' w r↟) (and' (mem' w k↟) (ex' fun y => and' (mem' y w↟) (atF f↟↟ w↟ y)))
def fibF (z k f a : Fin n) : F n := all' fun w => iff' (mem' w z↟) (and' (mem' w k↟) (atF f↟ w a↟))
def funF (k f : Fin n) : F n := and' (all' fun p => imp' (mem' p f↟) (ex' fun a => and' (mem' a k↟↟) (ex' fun b => and' (mem' b k↟↟↟) (pairF p↟↟ a↟ b))))
  (all' fun a => imp' (mem' a k↟) (ex' fun b => and' (atF f↟↟ a↟ b) (all' fun b' => imp' (atF f↟↟↟ a↟↟ b') (eq' b' b↟))))

/-- V is a normal measure on k. -/
def normF (k : Fin n) : F n := and' (all' fun x => imp' (all' fun w => not' (mem' w x↟)) (not' (big' x)))
  (and' (all' fun x => all' fun y => all' fun z => imp' (intF z x↟↟ y↟) (imp' (big' x↟↟) (imp' (big' y↟) (big' z))))
  (and' (all' fun x => all' fun z => imp' (difF z k↟↟ x↟) (imp' (subF x↟ k↟↟) (or' (big' x↟) (big' z))))
  (and' (all' fun a => all' fun z => imp' (mem' a↟ k↟↟) (imp' (finF z k↟↟ a↟) (big' z)))
    (all' fun f => all' fun r => imp' (regF r k↟↟ f↟) (imp' (funF k↟↟ f↟) (imp' (big' r) (ex' fun a => ex' fun z => and' (mem' a↟ k↟↟↟↟) (and' (fibF z k↟↟↟↟ f↟↟↟ a↟) (big' z)))))))))

variable {V X : Set ZFSet.{u}}

theorem in_iff (φ ψ : F n) (v : Fin n → X) : In' V X (iff' φ ψ) v ↔ (In' V X φ v ↔ In' V X ψ v) := tr_iff _ _ _ _ _
theorem in_big (i : Fin n) (v : Fin n → X) : In' V X (big' i) v ↔ (v i).1 ∈ V := Iff.rfl

variable (t : Trans' X)
include t

/-- Equality with a separated set. -/
theorem sep_iff {b z : X} {Q : ZFSet.{u} → Prop} {Q' : X → Prop} (e : ∀ w : X, Q' w ↔ Q w.1) : (∀ w : X, w.1 ∈ z.1 ↔ w.1 ∈ b.1 ∧ Q' w) ↔ z.1 = ZFSet.sep Q b.1 := by
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_sep]
    exact ⟨fun k => by have := (h ⟨w, t _ z.2 _ k⟩).mp k; exact ⟨this.1, (e _).mp this.2⟩, fun k => (h ⟨w, t _ b.2 _ k.1⟩).mpr ⟨k.1, (e _).mpr k.2⟩⟩
  · intro h w
    rw [h, ZFSet.mem_sep, e]

theorem tr_funF (k f : Fin n) (v : Fin n → X) : In' V X (funF k f) v ↔ ZFSet.IsFunc (v k).1 (v k).1 (v f).1 := by
  simp only [funF, in_and, in_all, in_ex, in_imp, in_mem, in_eq, tr_atF t, tr_pairF t, Fin.snoc_last, Fin.snoc_castSucc]
  refine and_congr ⟨fun h p hp => ?_, fun h p hp => ?_⟩ ⟨fun h a ha => ?_, fun h a ha => ?_⟩
  · obtain ⟨a, ha, b, hb, e⟩ := h ⟨p, t _ (v f).2 _ hp⟩ hp
    have e : p = _ := e
    rw [e]; exact ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
  · obtain ⟨a, ha, b, hb, e⟩ := ZFSet.mem_prod.mp (h hp)
    exact ⟨⟨a, t _ (v k).2 _ ha⟩, ha, ⟨b, t _ (v k).2 _ hb⟩, hb, e⟩
  · obtain ⟨b, h1, h2⟩ := h ⟨a, t _ (v k).2 _ ha⟩ ha
    exact ⟨b.1, h1, fun b' hb' => h2 ⟨b', right_mem t (t _ (v f).2 _ hb')⟩ hb'⟩
  · obtain ⟨b, h1, h2⟩ := h a.1 ha
    exact ⟨⟨b, right_mem t (t _ (v f).2 _ h1)⟩, h1, fun b' hb' => h2 _ hb'⟩

theorem tr_regF (r k f : Fin n) (v : Fin n → X) {κ : Ordinal.{u}} (e : (v k).1 = κ.toZFSet) : In' V X (regF r k f) v ↔ (v r).1 = regr κ (v f).1 := by
  simp only [regF, in_and, in_all, in_ex, in_iff, in_mem, tr_atF t, Fin.snoc_last, Fin.snoc_castSucc]
  rw [regr, ← e]
  exact sep_iff t (b := v k) (z := v r) fun w => ⟨fun ⟨y, h1, h2⟩ => ⟨y.1, h1, h2⟩, fun ⟨y, h1, h2⟩ => ⟨⟨y, t _ w.2 _ h1⟩, h1, h2⟩⟩

theorem tr_fibF (z k f a : Fin n) (v : Fin n → X) {κ α : Ordinal.{u}} (e : (v k).1 = κ.toZFSet) (e' : (v a).1 = α.toZFSet) : In' V X (fibF z k f a) v ↔ (v z).1 = fiber κ (v f).1 α := by
  simp only [fibF, in_and, in_all, in_iff, in_mem, tr_atF t, Fin.snoc_last, Fin.snoc_castSucc]
  rw [fiber, ← e, ← e']
  exact sep_iff t (b := v k) (z := v z) fun w => Iff.rfl

theorem tr_finF (z k a : Fin n) (v : Fin n → X) : In' V X (finF z k a) v ↔ (v z).1 = ZFSet.sep (fun x => (v a).1 ∈ x) (v k).1 := by
  simp only [finF, in_and, in_all, in_iff, in_mem, Fin.snoc_last, Fin.snoc_castSucc]
  exact sep_iff t (b := v k) (z := v z) fun w => Iff.rfl

theorem tr_intF (z x y : Fin n) (v : Fin n → X) : In' V X (intF z x y) v ↔ (v z).1 = (v x).1 ∩ (v y).1 := by
  simp only [intF, in_and, in_all, in_iff, in_mem, Fin.snoc_last, Fin.snoc_castSucc]
  exact sep_iff t (b := v x) (z := v z) (Q := fun w => w ∈ (v y).1) fun w => Iff.rfl

theorem tr_difF (z x y : Fin n) (v : Fin n → X) : In' V X (difF z x y) v ↔ (v z).1 = (v x).1 \ (v y).1 := by
  simp only [difF, in_and, in_all, in_iff, in_not, in_mem, Fin.snoc_last, Fin.snoc_castSucc]
  exact sep_iff t (b := v x) (z := v z) (Q := fun w => w ∉ (v y).1) fun w => Iff.rfl

theorem tr_subF (x k : Fin n) (v : Fin n → X) : In' V X (subF x k) v ↔ (v x).1 ⊆ (v k).1 := by
  simp only [subF, in_all, in_imp, in_mem, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h w hw => h ⟨w, t _ (v x).2 _ hw⟩ hw, fun h w hw => h hw⟩

theorem tr_empty (x : X) : (∀ w : X, ¬ w.1 ∈ x.1) ↔ x.1 = ∅ := by
  rw [ZFSet.eq_empty]
  exact ⟨fun h w hw => h ⟨w, t _ x.2 _ hw⟩ hw, fun h w => h _⟩

end Formula

/-- **Normality is one formula.** -/
theorem normal_iff {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (κδ : κ < δ) (hV : ∀ x ∈ V, x ⊆ κ.toZFSet) {n : ℕ} (k : Fin n) (v : Fin n → Lev V δ) (e : (v k).1 = κ.toZFSet) :
    In' V (Lev V δ) (normF k) v ↔ NormalAt V κ δ := by
  have t := lev_transitive (V := V) δ
  have kM : κ.toZFSet ∈ Lev V δ := (ord_mem _ _).mpr κδ
  simp only [normF, in_and, in_all, in_ex, in_imp, in_or, in_not, in_mem, in_big, tr_funF t, tr_intF t, tr_difF t, tr_subF t, tr_finF t, Fin.snoc_last, Fin.snoc_castSucc, tr_empty t]
  have R (f r : Lev V δ) := tr_regF (V := V) t (Fin.last (n+1)) k↟↟ (Fin.last n)↟ (Fin.snoc (Fin.snoc v f : Fin (n+1) → Lev V δ) r : Fin (n+2) → Lev V δ) (κ := κ) (by simpa using e)
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at R
  have B (f r a z : Lev V δ) {α : Ordinal.{u}} (ha : a.1 = α.toZFSet) := tr_fibF (V := V) t (Fin.last (n+3)) k↟↟↟↟ (Fin.last n)↟↟↟ (Fin.last (n+2))↟
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v f : Fin (n+1) → Lev V δ) r : Fin (n+2) → Lev V δ) a : Fin (n+3) → Lev V δ) z : Fin (n+4) → Lev V δ) (κ := κ) (α := α) (by simpa using e) (by simpa using ha)
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at B
  simp only [R, e]
  have m1 {x y : ZFSet.{u}} (hx : x ∈ Lev V δ) (hy : y ∈ Lev V δ) : x ∩ y ∈ Lev V δ :=
    lev_sep hδ (Q := fun S x => S.E (x 1) (x 0)) (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩) ![y] (fun i => by rw [Subsingleton.elim i 0]; exact hy) hx
  have m2 {x y : ZFSet.{u}} (hx : x ∈ Lev V δ) (hy : y ∈ Lev V δ) : x \ y ∈ Lev V δ :=
    lev_sep hδ (Q := fun S x => ¬ S.E (x 1) (x 0)) (Bd.not (Bd.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩)) ![y] (fun i => by rw [Subsingleton.elim i 0]; exact hy) hx
  have m3 {a : ZFSet.{u}} (ha : a ∈ Lev V δ) : ZFSet.sep (fun x => a ∈ x) κ.toZFSet ∈ Lev V δ :=
    lev_sep hδ (Q := fun S x => S.E (x 0) (x 1)) (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) ![a] (fun i => by rw [Subsingleton.elim i 0]; exact ha) kM
  have m4 {f : ZFSet.{u}} (hf : f ∈ Lev V δ) : regr κ f ∈ Lev V δ := by
    have := lev_sep hδ (Q := fun S x => ∃ y, S.E y (x 1) ∧ S.Vl (x 0) (x 1) y) (Bd.ex (Q := fun S x y => S.Vl (x 0) (x 1) y) ⟨1, fun _ _ => rfl⟩ (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩))
      ![f] (fun i => by rw [Subsingleton.elim i 0]; exact hf) kM
    refine Eq.mp (congrArg (· ∈ Lev V δ) ?_) this
    ext z
    rw [regr, ZFSet.mem_sep, ZFSet.mem_sep]
    exact and_congr_right fun _ => exists_congr fun y => and_congr Iff.rfl vlZ
  have m5 {f : ZFSet.{u}} (hf : f ∈ Lev V δ) {a : Ordinal.{u}} (ha : a < κ) : fiber κ f a ∈ Lev V δ := by
    have := lev_sep hδ (Q := fun S x => S.Vl (x 0) (x 2) (x 1)) (bd_vl ⟨0, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩)
      ![f, a.toZFSet] (Fin.forall_fin_two.mpr ⟨hf, (ord_mem _ _).mpr (ha.trans κδ)⟩) kM
    refine Eq.mp (congrArg (· ∈ Lev V δ) ?_) this
    ext z
    rw [fiber, ZFSet.mem_sep, ZFSet.mem_sep]
    exact and_congr_right fun _ => vlZ
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨hV, fun k => ?_, fun x hx y hy kx ky => ?_, fun x hx s => ?_, fun a ha => ?_, fun f hf fn hr => ?_⟩
    · exact h1 ⟨∅, by have := m2 kM kM; rwa [show κ.toZFSet \ κ.toZFSet = ∅ from by ext w; simp] at this⟩ rfl k
    · exact h2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨_, m1 hx hy⟩ rfl kx ky
    · exact h3 ⟨x, hx⟩ ⟨_, m2 kM hx⟩ rfl s
    · have ak : a.toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
      exact h4 ⟨a.toZFSet, t _ kM _ ak⟩ ⟨_, m3 (t _ kM _ ak)⟩ ak rfl
    · obtain ⟨⟨a, aM⟩, z, h6, h7, h8⟩ := h5 ⟨f, hf⟩ ⟨_, m4 hf⟩ rfl fn hr
      obtain ⟨α, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h6
      exact ⟨α, ha, (B ⟨f, hf⟩ ⟨_, m4 hf⟩ ⟨_, aM⟩ z rfl).mp h7 ▸ h8⟩
  · intro h
    refine ⟨fun x e k => h.empty (e ▸ k), fun x y z e kx ky => ?_, fun x z e s => ?_, fun a z ha e => ?_, fun f r e fn hr => ?_⟩
    · rw [e]; exact h.inter _ x.2 _ y.2 kx ky
    · rw [e]; exact h.ultra _ x.2 s
    · obtain ⟨α, hα, ea⟩ := Ordinal.mem_toZFSet_iff.mp ha
      rw [e, ← ea]; exact h.tail α hα
    · rw [e] at hr
      obtain ⟨α, hα, k⟩ := h.normal _ f.2 fn hr
      have ak : α.toZFSet ∈ κ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
      exact ⟨⟨α.toZFSet, t _ kM _ ak⟩, ⟨_, m5 f.2 hα⟩, ak, (B f r ⟨α.toZFSet, t _ kM _ ak⟩ ⟨_, m5 f.2 hα⟩ rfl).mpr rfl, k⟩

/-- **Normality goes down along elementary maps.** -/
theorem EMap.normal {W V : Set ZFSet.{u}} {κ κ' d δ : Ordinal.{u}} {J : Lev W d → Lev V δ} (h : EMap W d V δ J) (hd : Order.IsSuccLimit d) (hδ : Order.IsSuccLimit δ) (hW : ∀ x ∈ W, x ⊆ κ'.toZFSet)
    (kd : κ' < d) (hk : (J ⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩).1 = κ.toZFSet) (H : NormalAt V κ δ) : NormalAt W κ' d := by
  have κδ : κ < δ := (ord_mem _ _).mp (hk ▸ (J _).2)
  refine (normal_iff hd kd hW (0 : Fin 1) ![⟨κ'.toZFSet, (ord_mem _ _).mpr kd⟩] rfl).mp ((h 1 _ _).mpr ?_)
  exact (normal_iff hδ κδ H.sub (0 : Fin 1) _ hk).mpr H

end LogicUnity.CrossRepo.MainCoitPart
