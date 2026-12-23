import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevSame
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnCode

/-!
# Definable relations over the constructible levels

`Dl V X n Q`: the relation Q of n elements of X is definable over (X, ∈, V) with parameters. `Dl.cut`: a definable class of elements
of a level is a set of the next level.

`low κ V`: the class of sets of ordinals whose part below κ is in V. `lev_low`: if V consists of subsets of κ, the levels over
`low κ V` are the levels over V, at every ordinal.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Any structure -/

section General
variable {L : Language.{0,0}} {M : Type v} {S : L.Structure M} {n : ℕ}

theorem Df.exN : ∀ {k : ℕ} {R : (Fin (n+k) → M) → Prop}, Df S (n+k) R → Df S n fun v => ∃ x : Fin k → M, R (Fin.append v x)
  | 0, R, h => by
    refine h.congr fun v => ?_
    have e (x : Fin 0 → M) : Fin.append v x = v := by
      rw [Subsingleton.elim x Fin.elim0]; exact Fin.append_elim0 v
    exact ⟨fun ⟨x, hx⟩ => e x ▸ hx, fun hv => ⟨Fin.elim0, by rw [e]; exact hv⟩⟩
  | k+1, R, h => by
    have h' : Df S (n+k) fun v => ∃ y : M, R (Fin.snoc v y) :=
      Df.ex (n := n+k) (Q := fun v y => R (Fin.snoc v y))
        (h.congr fun v => iff_of_eq (congrArg R (Fin.snoc_init_self (n := n+k) v)))
    refine (Df.exN h').congr fun v => ?_
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Fin.init x, x (Fin.last k), ?_⟩
      rw [← append_last, Fin.snoc_init_self]; exact hx
    · rintro ⟨x, y, hx⟩
      exact ⟨Fin.snoc x y, by rw [append_last]; exact hx⟩

theorem Df.fixN : ∀ {k : ℕ} {R : (Fin (n+k) → M) → Prop}, Df S (n+k) R → ∀ c : Fin k → M, Df S n fun v => R (Fin.append v c)
  | 0, R, h, c => h.congr fun v => by rw [Subsingleton.elim c Fin.elim0]; exact iff_of_eq (congrArg R (Fin.append_elim0 v))
  | k+1, R, h, c => by
    have h' : Df S (n+k) fun v => R (Fin.snoc v (c (Fin.last k))) := Df.fix (n := n+k) h _
    refine (Df.fixN h' (Fin.init c)).congr fun v => ?_
    rw [← append_last, Fin.snoc_init_self]

theorem Df.allFin : ∀ {k : ℕ} {R : Fin k → (Fin n → M) → Prop}, (∀ i, Df S n (R i)) → Df S n fun v => ∀ i, R i v
  | 0, _, _ => (Df.const True).congr fun _ => iff_true_intro fun i => i.elim0
  | _+1, _, h => ((Df.allFin fun i => h i.castSucc).and (h (Fin.last _))).congr fun _ => Fin.forall_fin_succ'

end General

namespace Rel

/-- Definable over (X, ∈, V) with parameters. -/
abbrev Dl (V X : Set ZFSet.{u}) (n : ℕ) (Q : (Fin n → X) → Prop) : Prop :=
  Df (st (fun x y : X => x.1 ∈ y.1) fun x : X => x.1 ∈ V) n Q

variable {V V' X : Set ZFSet.{u}} {n : ℕ}

theorem Dl.form (φ : F n) : Dl V X n fun v => In' V X φ v := Df.of φ
theorem Dl.mem (i j : Fin n) : Dl V X n fun v => (v i).1 ∈ (v j).1 := (Dl.form (mem' i j)).congr fun _ => Iff.rfl
theorem Dl.big (i : Fin n) : Dl V X n fun v => (v i).1 ∈ V := (Dl.form (big' i)).congr fun _ => Iff.rfl
theorem Dl.eq (i j : Fin n) : Dl V X n fun v => (v i).1 = (v j).1 := (Df.eq i j).congr fun _ => Subtype.ext_iff.symm
theorem Dl.ord (t : Trans' X) (i : Fin n) : Dl V X n fun v => (v i).1.IsOrdinal :=
  (Dl.form (ordF i)).congr fun v => (tr_ordF t i v).symm
theorem Dl.pair (t : Trans' X) (i j k : Fin n) : Dl V X n fun v => (v i).1 = ZFSet.pair (v j).1 (v k).1 :=
  (Dl.form (pairF i j k)).congr fun v => (tr_pairF t i j k v).symm
theorem Dl.at (t : Trans' X) (g i j : Fin n) : Dl V X n fun v => ZFSet.pair (v i).1 (v j).1 ∈ (v g).1 :=
  (Dl.form (atF g i j)).congr fun v => (tr_atF t g i j v).symm

/-- With one constant. -/
theorem Dl.memc {c : ZFSet.{u}} (hc : c ∈ X) (i : Fin n) : Dl V X n fun v => (v i).1 ∈ c :=
  ((Dl.mem i.castSucc (Fin.last n)).fix (⟨c, hc⟩ : X)).congr fun v => by simp
theorem Dl.eqc {c : ZFSet.{u}} (hc : c ∈ X) (i : Fin n) : Dl V X n fun v => (v i).1 = c :=
  ((Dl.eq i.castSucc (Fin.last n)).fix (⟨c, hc⟩ : X)).congr fun v => by simp

/-- **A definable class of elements of a level is a set of the next level.** -/
theorem Dl.cut {a : Ordinal.{u}} {Q : ZFSet.{u} → Prop} (h : Dl V (Lev V a) 1 fun v => Q (v 0).1) :
    ∃ y ∈ Lev V (Order.succ a), ∀ z, z ∈ y ↔ z ∈ Lev V a ∧ Q z := by
  obtain ⟨m, χ, p, e⟩ := h
  obtain ⟨y, hy, k⟩ := lev_cut (V := V) (a := a) (χ : F (m+1)) p
  refine ⟨y, hy, fun z => (k z).trans ⟨fun ⟨h, q⟩ => ⟨h, ?_⟩, fun ⟨h, q⟩ => ⟨h, ?_⟩⟩⟩
  · refine (e fun _ => ⟨z, h⟩).mpr ?_
    rw [Fin.append_right_eq_snoc]; exact q
  · have := (e fun _ => ⟨z, h⟩).mp q
    rw [Fin.append_right_eq_snoc] at this; exact this

/-- If the class V' is definable over (X, ∈, V), then sets definable with V' are definable with V. -/
theorem def_mono (h : Dl V X 1 fun v => (v 0).1 ∈ V') : Def V' X ⊆ Def V X := by
  have key : ∀ (n : ℕ) (φ : F n), Dl V X n fun v => In' V' X φ v := by
    refine Rel.formula_ind ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun n => Df.false.congr fun v => Iff.rfl
    · exact fun n i j => (Df.eq i j).congr fun v => Iff.rfl
    · exact fun n i j => (Dl.mem i j).congr fun v => Iff.rfl
    · exact fun n i => (Df.rename h fun _ => i).congr fun v => Iff.rfl
    · exact fun n φ ψ a b => (a.imp b).congr fun v => Iff.rfl
    · exact fun n φ a => (Df.all (Q := fun v x => In' V' X φ (Fin.snoc v x))
        (a.congr fun v => by rw [Fin.snoc_init_self])).congr fun v => Iff.rfl
  rintro y ⟨n, φ, p, e⟩
  -- the parameters come after the variable
  have h1 : Dl V X 1 fun v => In' V' X φ (Fin.snoc p (v 0)) := by
    refine (Df.fixN (n := 1) (k := n) ((key _ φ).rename (Fin.snoc (Fin.natAdd 1) (Fin.castAdd n 0) : Fin (n+1) → Fin (1+n))) p).congr
      fun v => iff_of_eq (congrArg _ ?_)
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  obtain ⟨m, χ, q, k⟩ := h1
  refine ⟨m, χ, q, fun z => (e z).trans (exists_congr fun hz => (k fun _ => ⟨z, hz⟩).trans ?_)⟩
  rw [Fin.append_right_eq_snoc]; exact Iff.rfl

theorem def_congr (h : ∀ y ∈ X, y ∈ V ↔ y ∈ V') : Def V X = Def V' X := by
  have e : (fun x : X => x.1 ∈ V) = fun x : X => x.1 ∈ V' := funext fun x => propext (h _ x.2)
  unfold Def In'; rw [e]

/-! ### A family of subsets of κ -/

variable {κ : Ordinal.{u}}

/-- The part of a set of ordinals below κ is in the same level, if κ is. -/
theorem lev_part {b : Ordinal.{u}} {z : ZFSet.{u}} (hz : z ∈ Lev V b)
    (o : ∀ w ∈ z, ∃ a : Ordinal.{u}, a.toZFSet = w) : ∃ y ∈ Lev V b, ∀ w, w ∈ y ↔ w ∈ z ∧ w ∈ κ.toZFSet := by
  obtain ⟨c, hc, m⟩ := mem_lev.mp hz
  rcases le_or_gt c κ with l | l
  · refine ⟨z, hz, fun w => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩⟩
    obtain ⟨d, rfl⟩ := o w h
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (((ord_mem c d).mp (def_sub m h)).trans_le l)
  · obtain ⟨n, φ, p, e⟩ := m
    have h1 : Dl V (Lev V c) 1 fun v => (v 0).1 ∈ z := by
      refine (Df.fixN (n := 1) (k := n) ((Dl.form φ).rename (Fin.snoc (Fin.natAdd 1) (Fin.castAdd n 0) : Fin (n+1) → Fin (1+n))) p).congr
        fun v => (e _).trans ⟨fun ⟨_, k⟩ => ?_, fun k => ⟨(v 0).2, ?_⟩⟩
      · convert k using 1
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      · convert k using 1
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    obtain ⟨y, hy, k⟩ := Dl.cut (Q := fun w => w ∈ z ∧ w ∈ κ.toZFSet) (h1.and (Dl.memc ((ord_mem c κ).mpr l) 0))
    refine ⟨y, lev_mono (Order.succ_le_of_lt hc) hy, fun w => (k w).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    exact ((e w).mp h.1).1

/-- The class of sets of ordinals whose part below κ is in V. -/
def low (κ : Ordinal.{u}) (V : Set ZFSet.{u}) : Set (Set Ordinal.{u}) := {Y | os κ Y ∈ V}

theorem os_part {z y : ZFSet.{u}} (o : ∀ w ∈ z, ∃ a : Ordinal.{u}, a.toZFSet = w)
    (e : ∀ w, w ∈ y ↔ w ∈ z ∧ w ∈ κ.toZFSet) : os κ {a | a.toZFSet ∈ z} = y := by
  ext w
  rw [mem_os, e]
  constructor
  · rintro ⟨a, h1, h2, rfl⟩
    exact ⟨h2, Ordinal.toZFSet_mem_toZFSet_iff.mpr h1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := o w h1
    exact ⟨a, Ordinal.toZFSet_mem_toZFSet_iff.mp h2, h1, rfl⟩

/-- **The levels over the class of sets with their part below κ in V are the levels over V.** -/
theorem lev_low (hV : ∀ y ∈ V, y ⊆ κ.toZFSet) (a : Ordinal.{u}) : Lev (cls (low κ V)) a = Lev V a := by
  have oV {y : ZFSet.{u}} (h : y ∈ V) (w) (hw : w ∈ y) : ∃ a : Ordinal.{u}, a.toZFSet = w :=
    (Ordinal.mem_toZFSet_iff.mp (hV y h hw)).imp fun _ h => h.2
  -- for subsets of κ the two classes agree
  have same {y : ZFSet.{u}} (h : y ⊆ κ.toZFSet) : y ∈ cls (low κ V) ↔ y ∈ V := by
    have o (w) (hw : w ∈ y) : ∃ a : Ordinal.{u}, a.toZFSet = w :=
      (Ordinal.mem_toZFSet_iff.mp (h hw)).imp fun _ h => h.2
    have e := os_part (κ := κ) o (y := y) fun w => ⟨fun k => ⟨k, h k⟩, fun k => k.1⟩
    constructor
    · rintro ⟨k, -⟩
      have k : os κ _ ∈ V := k
      rwa [e] at k
    · intro k
      exact ⟨show os κ _ ∈ V by rwa [e], o⟩
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have step : ∀ b < a, Def (cls (low κ V)) (Lev (cls (low κ V)) b) = Def V (Lev V b) := by
      intro b hb
      rw [ih b hb]
      have t : Trans' (Lev V b) := lev_transitive b
      rcases le_or_gt b κ with l | l
      · refine def_congr fun y hy => ?_
        have small (o : ∀ w ∈ y, ∃ a : Ordinal.{u}, a.toZFSet = w) : y ⊆ κ.toZFSet := by
          intro w hw
          obtain ⟨d, rfl⟩ := o w hw
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (((ord_mem b d).mp (t y hy _ hw)).trans_le l)
        exact ⟨fun h => (same (small h.2)).mp h, fun h => (same (hV y h)).mpr h⟩
      · have K : κ.toZFSet ∈ Lev V b := (ord_mem b κ).mpr l
        refine subset_antisymm (def_mono ?_) (def_mono ?_)
        · have h1 : Dl V (Lev V b) 1 fun v => (∀ w : Lev V b, w.1 ∈ (v 0).1 → w.1.IsOrdinal) ∧
              ∃ y : Lev V b, y.1 ∈ V ∧ ∀ w : Lev V b, w.1 ∈ y.1 ↔ w.1 ∈ (v 0).1 ∧ w.1 ∈ κ.toZFSet :=
            (Df.all (Q := fun (v : Fin 1 → Lev V b) (w : Lev V b) => w.1 ∈ (v 0).1 → w.1.IsOrdinal) ((Dl.mem (Fin.last 1) 0).imp (Dl.ord t _))).and
              (Df.ex (Q := fun (v : Fin 1 → Lev V b) (y : Lev V b) => y.1 ∈ V ∧ ∀ w : Lev V b, w.1 ∈ y.1 ↔ w.1 ∈ (v 0).1 ∧ w.1 ∈ κ.toZFSet)
                ((Dl.big _).and (Df.all (Q := fun (v : Fin 2 → Lev V b) w => w.1 ∈ (v 1).1 ↔ w.1 ∈ (v 0).1 ∧ w.1 ∈ κ.toZFSet)
                  ((Dl.mem (Fin.last 2) 1).iff ((Dl.mem (Fin.last 2) 0).and (Dl.memc K _))))))
          refine h1.congr fun v => ?_
          constructor
          · rintro ⟨h, o⟩
            obtain ⟨y, hy, e⟩ := lev_part (v 0).2 o
            have h : os κ _ ∈ V := h
            rw [os_part o e] at h
            refine ⟨fun w hw => ?_, ⟨y, hy⟩, h, fun w => e w⟩
            obtain ⟨d, k⟩ := o w hw
            rw [← k]; exact ZFSet.isOrdinal_toZFSet d
          · rintro ⟨o, y, hy, e⟩
            have o' (w) (hw : w ∈ (v 0).1) : ∃ a : Ordinal.{u}, a.toZFSet = w :=
              ⟨_, (o ⟨w, t _ (v 0).2 w hw⟩ hw).toZFSet_rank_eq⟩
            refine ⟨show os κ _ ∈ V from ?_, o'⟩
            rwa [os_part o' (y := y.1) fun w => ⟨fun h => (e ⟨w, t _ y.2 w h⟩).mp h,
              fun h => (e ⟨w, t _ (v 0).2 w h.1⟩).mpr h⟩]
        · refine ((Dl.big (V := cls (low κ V)) (0 : Fin 1)).and (Df.all (Q := fun (v : Fin 1 → Lev V b) (w : Lev V b) => w.1 ∈ (v 0).1 → w.1 ∈ κ.toZFSet)
            ((Dl.mem (Fin.last 1) 0).imp (Dl.memc K _)))).congr fun v => ?_
          constructor
          · exact fun h => ⟨(same (hV _ h)).mpr h, fun w hw => hV _ h hw⟩
          · rintro ⟨h, k⟩
            exact (same fun w hw => k ⟨w, t _ (v 0).2 w hw⟩ hw).mp h
    ext y
    rw [mem_lev, mem_lev]
    exact exists_congr fun b => and_congr_right fun hb => by rw [step b hb]

end Rel
end LogicUnity.CrossRepo.MainCoitPart
