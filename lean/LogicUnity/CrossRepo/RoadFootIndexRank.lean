import LogicUnity.CrossRepo.RoadFootIndex
import LogicUnity.CrossRepo.RoadFootIndexReach
import LogicUnity.CrossRepo.RoadFootLabel

/-!
# The hydra with labels from any well-order has exactly the ranks of Buchholz's terms

Labels: any well-order `ι` with a least element. `Sums ι`: normal sums of terms `D_0 a` with indices from `ι` (`RoadFootIndex.Nrm`, `Gr`).

* `rank_eq`: **the rank of such a term as a hydra (`FoothillLabels.St`) is the order type of the normal sums below it.**
* `rank_leaf`: **the leaf κ in a point 0 has as rank the order type of all normal sums of terms `D_0 a` with all indices below κ**, for every `κ > ⊥`,
  successor or limit.
* `sums_wf`: the normal sums are well-ordered; this comes out of `hydra_wf` and `RoadFootIndex.pass`, no collapsing function is used.
* `type_omega`: for the first infinite label the order type is that of `RoadFootLabel.rk_omega`.
-/

namespace LogicUnity.CrossRepo.RoadFootIndexRank
open Relation RoadFootIndex Ordinal
open FoothillLabels (St hydra_wf G app plug)
open RoadFootIndexReach (Mx Lg)
universe u

section words
variable {ι : Type u}
/-- A term as a hydra. -/
def w : T ι → G ι | .nil => .nil | .cons k X R => app (.pt .nil k (w X)) (w R)
def v : G ι → T ι | .nil => .nil | .pt S k X => ap (v S) (one k (v X))
theorem w_ap (P Q : T ι) : w (ap P Q) = app (w P) (w Q) := by
  induction P with
  | nil => exact (FoothillLabels.nil_app _).symm
  | cons k X R _ ih => simp only [ap, w, ih, FoothillLabels.app_assoc]
theorem w_one (P : T ι) (k X) : w (ap P (one k X)) = .pt (w P) k (w X) := by rw [w_ap]; rfl
theorem w_v (x : G ι) : w (v x) = x := by
  induction x with
  | nil => rfl
  | pt S k X i j => rw [v, w_one, i, j]
theorem v_app (S X : G ι) : v (app S X) = ap (v S) (v X) := by
  induction X with
  | nil => exact (ap_nil _).symm
  | pt T k X ih _ => simp only [app, v, ih, ap_as]
theorem v_w (x : T ι) : v (w x) = x := by
  induction x with
  | nil => rfl
  | cons k X R i j => rw [w, v_app, j, v, i]; rfl
def wc (C : RoadFootIndex.Cx ι) : FoothillLabels.Cx ι := C.map fun f => (w f.1, f.2)
def vc (C : FoothillLabels.Cx ι) : RoadFootIndex.Cx ι := C.map fun f => (v f.1, f.2)
theorem w_pl (C : RoadFootIndex.Cx ι) : ∀ X, w (pl C X) = plug (wc C) (w X) := by
  induction C with
  | nil => exact fun _ => rfl
  | cons f C ih => exact fun X => by rw [pl, ih, w_one]; rfl
theorem v_pl (C : FoothillLabels.Cx ι) : ∀ X, v (plug C X) = pl (vc C) (v X) := by
  induction C with
  | nil => exact fun _ => rfl
  | cons f C ih => exact fun X => by rw [plug, ih]; rfl
theorem w_it (S : T ι) (i A n) : w (it S i A n) = FoothillLabels.it (w S) i (wc A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [it, w_one, w_pl, ih]; rfl
theorem v_it (S : G ι) (i A n) : v (FoothillLabels.it S i A n) = it (v S) i (vc A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [FoothillLabels.it, v, v_pl, ih]; rfl
theorem w_rp (P : T ι) (j S n) : w (rp P j S n) = FoothillLabels.rep (w P) j (w S) n := by
  induction n with
  | zero => exact w_one _ _ _
  | succ n ih => rw [rp, w_one, ih]; rfl
theorem v_rp (P : G ι) (j S n) : v (FoothillLabels.rep P j S n) = rp (v P) j (v S) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [FoothillLabels.rep, v, ih]; rfl
variable [LinearOrder ι]
theorem call_w {t r : T ι} (h : Call t r) : Mx (w t) (w r) := by
  cases h with
  | off S κ => rw [w_one]; exact .off [] _ _
  | side P j B S κ n => rw [w_pl, w_pl, w_one, w_rp]; exact .side _ _ _ _ _ _
  | go A B S κ i n h h1 h2 =>
    rw [w_pl, w_pl, w_one, w_it, wc, List.map_append]
    refine .go _ _ _ _ _ _ h ⟨fun f hf => ?_, fun f B' e => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact h1 g hg
    · cases B with
      | nil => cases e
      | cons g B => cases e; exact h2 g B rfl
theorem call_v {x y : G ι} (h : Mx x y) : Call (v x) (v y) := by
  cases h with
  | off C S κ =>
    cases C with
    | nil => exact .off _ _
    | cons f C => rw [v_pl, v_pl]; exact .side _ _ _ _ _ 0
  | side P j B S κ n => rw [v_pl, v_pl, v_rp]; exact .side _ _ _ _ _ _
  | go A B S κ i n h h' =>
    rw [v_pl, v_pl, v_it, vc, List.map_append]
    refine .go _ _ _ _ _ _ h (fun f hf => ?_) fun f B' e => ?_
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf; exact h'.1 g hg
    · cases B with
      | nil => cases e
      | cons g B => cases e; exact h'.2 g B rfl
end words

variable {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι]
/-- Normal sums of terms `D_0 a`, with indices from `ι`. -/
abbrev Sums (ι : Type u) [LinearOrder ι] [OrderBot ι] := {t : T ι // Nrm t ∧ Gr t}
/-- **The normal sums are well-ordered.** -/
instance sums_wf : WellFoundedLT (Sums ι) := ⟨by
  have : ∀ x : G ι, ∀ t : Sums ι, w t.1 = x → Acc (· < ·) t := fun x => by
    induction hydra_wf.apply x with
    | intro x _ ih =>
      rintro t rfl
      refine ⟨_, fun s hs => ?_⟩
      obtain ⟨r, c, l⟩ := pass s.2.1 t.2.2 hs
      have a := ih (w r) (call_w c).st ⟨r, call_nrm c t.2.2 t.2.1, call_gr c t.2.2⟩ rfl
      rcases l.eq_or_lt with e | l
      · rwa [show s = ⟨r, call_nrm c t.2.2 t.2.1, call_gr c t.2.2⟩ from Subtype.ext e]
      · exact a.inv l
  exact ⟨fun t => this _ t rfl⟩⟩
theorem sums_wo : IsWellOrder (Sums ι) (· < ·) := inferInstance
/-- The place of a normal sum among the normal sums. -/
noncomputable def pos (t : Sums ι) : Ordinal.{u} := @typein (Sums ι) (· < ·) sums_wo t
theorem pos_lt {s t : Sums ι} : pos s < pos t ↔ s < t := @typein_lt_typein (Sums ι) (· < ·) sums_wo s t
theorem pos_surj {t : Sums ι} {o : Ordinal.{u}} (h : o < pos t) : ∃ s : Sums ι, pos s = o :=
  @typein_surj (Sums ι) (· < ·) sums_wo o (h.trans (@typein_lt_type (Sums ι) (· < ·) sums_wo t))
theorem pos_eq (t : Sums ι) : pos t = typeLT {s : Sums ι // s < t} := (@type_subrel (Sums ι) (· < ·) sums_wo t).symm
/-- The rank of a hydra. -/
noncomputable def R (x : G ι) : Ordinal.{u} := (hydra_wf.apply x).rank
theorem R_lt {x y : G ι} (h : St x y) : R y < R x := Acc.rank_lt_of_rel (hydra_wf.apply x) h
theorem mx_acc (x : G ι) : Acc (fun v w => Mx w v) x := Subrelation.accessible (fun h => h.st) (hydra_wf.apply x)
theorem le_R (t : Sums ι) : pos t ≤ R (w t.1) := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    refine le_of_forall_lt fun o ho => ?_
    obtain ⟨s, rfl⟩ := pos_surj ho
    have hs : s < t := pos_lt.1 ho
    obtain ⟨r, c, l⟩ := pass s.2.1 t.2.2 hs
    let r' : Sums ι := ⟨r, call_nrm c t.2.2 t.2.1, call_gr c t.2.2⟩
    have l' : pos s ≤ pos r' := by
      rcases l.eq_or_lt with e | l
      · rw [show s = r' from Subtype.ext e]
      · exact (pos_lt.2 l).le
    exact (l'.trans (ih r' (call_lt c))).trans_lt (R_lt (call_w c).st)
theorem R_le (t : Sums ι) : R (w t.1) ≤ pos t := by
  obtain ⟨_, l⟩ := RoadFootIndexReach.rank_le (mx_acc (w t.1))
  refine l.trans ?_
  have : ∀ x (a : Acc (fun v w : G ι => Mx w v) x), ∀ t : Sums ι, w t.1 = x → a.rank ≤ pos t := by
    intro x a
    induction a with
    | intro x a ih =>
      rintro t rfl
      rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun ⟨y, s⟩ => Order.succ_le_of_lt ?_
      have c : Call t.1 (v y) := by have := call_v s; rwa [v_w] at this
      let r : Sums ι := ⟨v y, call_nrm c t.2.2 t.2.1, call_gr c t.2.2⟩
      exact (ih y s r (w_v y)).trans_lt (pos_lt.2 (call_lt c))
  exact this _ _ t rfl
/-- **The rank of a normal sum as a hydra is the order type of the normal sums below it.** -/
theorem rank_eq (t : Sums ι) : R (w t.1) = typeLT {s : Sums ι // s < t} :=
  ((R_le t).antisymm (le_R t)).trans (pos_eq t)

/-! ### A leaf in a point 0 -/

/-- All indices are below `κ`. -/
def Lab (κ : ι) : T ι → Prop | .nil => True | .cons k X R => k < κ ∧ Lab κ X ∧ Lab κ R
/-- The indices of the row itself. -/
def Tp (κ : ι) : T ι → Prop | .nil => True | .cons k _ R => k < κ ∧ Tp κ R
omit [WellFoundedLT ι] in
theorem lab_of (κ : ι) : ∀ X : T ι, Tp κ X → (∀ g ∈ Gb ⊥ X, Tp κ g) → Lab κ X
  | .nil, _, _ => trivial
  | .cons _ X R, h, g => ⟨h.1, lab_of κ X (g X (.inl ⟨bot_le, .inl rfl⟩)) fun a ha => g a (.inl ⟨bot_le, .inr ha⟩),
      lab_of κ R h.2 fun a ha => g a (.inr ha)⟩
omit [WellFoundedLT ι] [OrderBot ι] in
theorem tp_of {κ : ι} : ∀ {X : T ι}, Nrm X → X < one κ .nil → Tp κ X
  | .nil, _, _ => trivial
  | .cons k _ R, n, h => by
    have hk : k < κ := by
      rcases cons_lt.1 h with h | ⟨_, h | ⟨_, h⟩⟩
      exacts [h, absurd h (not_lt_nil _), absurd h (not_lt_nil _)]
    refine ⟨hk, tp_of n.2.2.2 ?_⟩
    cases R with
    | nil => exact nil_lt
    | cons k' X' R' => exact cons_lt.2 (.inl ((n.2.2.1.elim le_of_lt fun h => h.1.le).trans_lt hk))
omit [WellFoundedLT ι] [OrderBot ι] in
theorem gb_nrm {k : ι} {g} : ∀ {X : T ι}, Nrm X → g ∈ Gb k X → Nrm g
  | .nil, _, h => h.elim
  | .cons _ _ _, n, .inl ⟨_, .inl e⟩ => e ▸ n.1
  | .cons _ _ _, n, .inl ⟨_, .inr h⟩ => gb_nrm n.1 h
  | .cons _ _ _, n, .inr h => gb_nrm n.2.2.2 h
omit [WellFoundedLT ι] [OrderBot ι] in
theorem lab_lt {κ : ι} : ∀ {X : T ι}, Lab κ X → X < one κ .nil
  | .nil, _ => nil_lt
  | .cons _ _ _, h => cons_lt.2 (.inl h.1)
/-- The point 0 with the leaf κ in it. -/
def lf (κ : ι) : T ι := one ⊥ (one κ .nil)
omit [WellFoundedLT ι] in
theorem lt_leaf {κ : ι} (hκ : ⊥ < κ) : ∀ {t : T ι}, Nrm t → Gr t → (t < lf κ ↔ Lab κ t)
  | .nil, _, _ => ⟨fun _ => trivial, fun _ => nil_lt⟩
  | .cons k X R, n, ⟨hk, g⟩ => by
    subst hk
    constructor
    · intro h
      have hX : X < one κ .nil := by
        rcases cons_lt.1 h with h | ⟨_, h | ⟨_, h⟩⟩
        exacts [absurd h (lt_irrefl _), h, absurd h (not_lt_nil _)]
      refine ⟨hκ, lab_of κ X (tp_of n.1 hX) fun a ha => tp_of (gb_nrm n.1 ha) ((n.2.1 a ha).trans hX), ?_⟩
      refine (lt_leaf hκ n.2.2.2 g).1 ?_
      cases R with
      | nil => exact nil_lt
      | cons k' X' R' =>
        rcases n.2.2.1 with q | ⟨rfl, q⟩
        · exact absurd q not_lt_bot
        · exact cons_lt.2 (.inr ⟨rfl, .inl (q.trans_lt hX)⟩)
    · exact fun h => cons_lt.2 (.inr ⟨rfl, .inl (lab_lt h.2.1)⟩)
omit [WellFoundedLT ι] in
theorem lf_sum {κ : ι} : Nrm (lf κ) ∧ Gr (lf κ) := by
  refine ⟨⟨⟨trivial, fun _ h => h.elim, trivial, trivial⟩, fun g hg => ?_, trivial, trivial⟩, rfl, trivial⟩
  rcases hg with ⟨_, rfl | h⟩ | h
  exacts [nil_lt, h.elim, h.elim]
/-- **The leaf κ in a point 0 has exactly the size of the normal sums of terms `D_0 a` with all indices below κ**, for all labels `κ > ⊥`. -/
theorem rank_leaf {κ : ι} (hκ : ⊥ < κ) : R (.pt .nil ⊥ (.pt .nil κ .nil) : G ι) = typeLT {s : Sums ι // Lab κ s.1} := by
  refine (rank_eq (⟨lf κ, lf_sum⟩ : Sums ι)).trans (type_eq.2 ⟨⟨Equiv.subtypeEquivRight fun s => ?_, Iff.rfl⟩⟩)
  exact lt_leaf hκ s.2.1 s.2.2
/-- The same with the names of `RoadFootLabel`. -/
theorem rk_leaf {ι : Type} [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] {κ : ι} (hκ : ⊥ < κ) :
    RoadFootLabel.rk (RoadFootLabel.st κ) = typeLT {s : Sums ι // Lab κ s.1} := rank_leaf hκ
/-- The first infinite label: the two descriptions of Buchholz's terms with finite indices have the same order type. -/
theorem type_omega {ι : Type} [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] {e : ℕ → ι} {o : ι} (h : RoadFootLabel.Om e o) :
    typeLT {s : Sums ι // Lab o s.1} = typeLT RoadFootTermRank.Terms :=
  (rk_leaf (bot_le.trans_lt (h.lt 0))).symm.trans (RoadFootLabel.rk_omega h)
/-- Greater labels have greater ranks. -/
theorem leaf_mono {κ μ : ι} (h : κ < μ) : R (.pt .nil ⊥ (.pt .nil κ .nil) : G ι) < R (.pt .nil ⊥ (.pt .nil μ .nil)) :=
  R_lt (St.go [] [(.nil, ⊥)] .nil μ κ 1 h (by simp))
end LogicUnity.CrossRepo.RoadFootIndexRank
