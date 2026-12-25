import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldStep

/-!
# Relations and functions given by bounded formulas with parameters in L_δ[V], for each limit δ

`Loc V a b k Q`: on L_a[V] the relation Q of k variables is given by one bounded formula with parameters in L_b[V]. `Bq V δ k Q`: for each a < δ this is so for some b < δ.
`BF V δ k f`: f maps tuples of L_a[V] to elements of some L_a'[V], a' < δ, and "y = f(v)" is such a relation. δ is any limit ordinal.

`Bq` is closed under logic, bounded quantifiers and substitution of functions in `BF` (tactic `bq`). `BF.cut`: **if "z ∈ f(v)" is such a relation and the members of f(v) are bounded in a level below δ, then f is in `BF`.**
So L_δ[V] is closed under pairs, products, unions and separation for these relations. No level at a limit below δ is used.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {V : Set ZFSet.{u}} {a b δ : Ordinal.{u}} {k : ℕ}

variable (V) in
/-- **On L_a[V] the relation Q is given by a bounded formula with parameters in L_b[V].** -/
def Loc (a b : Ordinal.{u}) (k : ℕ) (Q : (Fin k → ZFSet.{u}) → Prop) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ZFSet.{u}) (φ : Fm (k+m)), (∀ i, p i ∈ Lev V b) ∧ ∀ v, (∀ i, v i ∈ Lev V a) → (Q v ↔ φ.Sat (ZV V) (Fin.append v p))

namespace Loc
variable {Q R : (Fin k → ZFSet.{u}) → Prop}

theorem congr (h : Loc V a b k Q) (e : ∀ v, (∀ i, v i ∈ Lev V a) → (R v ↔ Q v)) : Loc V a b k R := by
  obtain ⟨m, p, φ, hp, h⟩ := h; exact ⟨m, p, φ, hp, fun v hv => (e v hv).trans (h v hv)⟩
theorem mono {a' b' : Ordinal.{u}} (h : Loc V a b k Q) (ha : a' ≤ a) (hb : b ≤ b') : Loc V a' b' k Q := by
  obtain ⟨m, p, φ, hp, h⟩ := h; exact ⟨m, p, φ, fun i => lev_mono hb (hp i), fun v hv => h v fun i => lev_mono ha (hv i)⟩
theorem fm (φ : Fm k) : Loc V a b k fun v => φ.Sat (ZV V) v :=
  ⟨0, Fin.elim0, φ, fun i => i.elim0, fun v _ => iff_of_eq (congrArg (φ.Sat (ZV V)) (Fin.append_elim0 (α := ZFSet.{u}) v).symm)⟩
theorem bd {Q : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop} (h : Bd k Q) : Loc V a b k (Q (ZV V)) := by
  obtain ⟨φ, e⟩ := h; exact (fm φ).congr fun v _ => e (ZV V) v
theorem false : Loc V a b k fun _ => False := fm .bot
theorem imp (h : Loc V a b k Q) (h' : Loc V a b k R) : Loc V a b k fun v => Q v → R v := by
  obtain ⟨m, p, φ, hp, h⟩ := h
  obtain ⟨m', p', φ', hp', h'⟩ := h'
  refine ⟨m+m', Fin.append p p', .imp (φ.ren (Fin.append (Fin.castAdd (m+m')) fun i => Fin.natAdd k (Fin.castAdd m' i))) (φ'.ren (Fin.append (Fin.castAdd (m+m')) fun i => Fin.natAdd k (Fin.natAdd m i))),
    fun i => ?_, fun v hv => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hp i
    · rw [Fin.append_right]; exact hp' i
  · refine imp_congr ((h v hv).trans ?_) ((h' v hv).trans ?_) <;> refine Iff.trans ?_ (Fm.sat_ren _ _ _ _).symm <;> refine iff_of_eq (congrArg _ (funext fun i => ?_)) <;>
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
theorem not (h : Loc V a b k Q) : Loc V a b k fun v => ¬ Q v := h.imp false
theorem and (h : Loc V a b k Q) (h' : Loc V a b k R) : Loc V a b k fun v => Q v ∧ R v := (h.imp h'.not).not.congr fun _ _ => by tauto
theorem or (h : Loc V a b k Q) (h' : Loc V a b k R) : Loc V a b k fun v => Q v ∨ R v := (h.not.imp h').congr fun _ _ => by tauto
theorem iff (h : Loc V a b k Q) (h' : Loc V a b k R) : Loc V a b k fun v => (Q v ↔ R v) := ((h.imp h').and (h'.imp h)).congr fun _ _ => by tauto
theorem mem (i j : Fin k) : Loc V a b k fun v => v i ∈ v j := fm (.mem i j)
theorem eq (i j : Fin k) : Loc V a b k fun v => v i = v j := fm (.eq i j)
theorem big (i : Fin k) : Loc V a b k fun v => v i ∈ V := fm (.big i)
theorem ren (h : Loc V a b k Q) {n : ℕ} (ρ : Fin k → Fin n) : Loc V a b n fun v => Q fun i => v (ρ i) := by
  obtain ⟨m, p, φ, hp, h⟩ := h
  refine ⟨m, p, φ.ren (Fin.append (fun i => Fin.castAdd m (ρ i)) (Fin.natAdd n)), hp, fun v hv => (h _ fun i => hv _).trans (Iff.trans ?_ (Fm.sat_ren _ _ _ _).symm)⟩
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right]
/-- A bounded quantifier. -/
theorem all {Q : (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (j : Fin k) (h : Loc V a b (k+1) fun v => Q (Fin.init v) (v (Fin.last k))) :
    Loc V a b k fun v => ∀ y ∈ v j, Q v y := by
  obtain ⟨m, p, φ, hp, h⟩ := h
  refine ⟨m, p, .all (Fin.castAdd m j) (φ.ren (Fin.append (Fin.snoc (fun i => (Fin.castAdd m i).castSucc) (Fin.last _) : Fin (k+1) → Fin (k+m+1)) fun i => (Fin.natAdd k i).castSucc)), hp,
    fun v hv => ?_⟩
  change _ ↔ ∀ y, y ∈ Fin.append v p (Fin.castAdd m j) → _
  rw [Fin.append_left]
  refine forall_congr' fun y => imp_congr_right fun hy => ?_
  have h1 := h (Fin.snoc v y) (Fin.lastCases (by rw [Fin.snoc_last]; exact lev_transitive (V := V) a _ (hv j) _ hy) fun i => by rw [Fin.snoc_castSucc]; exact hv i)
  simp only [Fin.init_snoc, Fin.snoc_last] at h1
  refine h1.trans (Iff.trans ?_ (Fm.sat_ren _ _ _ _).symm)
  refine iff_of_eq (congrArg _ (funext fun i => ?_))
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc]
  · simp only [Function.comp_apply, Fin.append_right, Fin.snoc_castSucc]
theorem ex {Q : (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (j : Fin k) (h : Loc V a b (k+1) fun v => Q (Fin.init v) (v (Fin.last k))) :
    Loc V a b k fun v => ∃ y ∈ v j, Q v y := (Loc.all (Q := fun v y => ¬ Q v y) j h.not).not.congr fun _ _ => by simp
/-- An element of both levels for the last variable. -/
theorem cst {Q' : (Fin (k+1) → ZFSet.{u}) → Prop} {c : ZFSet.{u}} (h : Loc V a b (k+1) Q') (ha : c ∈ Lev V a) (hb : c ∈ Lev V b) : Loc V a b k fun v => Q' (Fin.snoc v c) := by
  obtain ⟨m, p, φ, hp, h⟩ := h
  refine ⟨1+m, Fin.append (fun _ => c) p, φ.ren (Fin.append (Fin.snoc (Fin.castAdd (1+m)) (Fin.natAdd k (Fin.castAdd m 0)) : Fin (k+1) → Fin (k+(1+m))) fun i => Fin.natAdd k (Fin.natAdd 1 i)),
    fun i => ?_, fun v hv => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact hb
    · rw [Fin.append_right]; exact hp i
  · refine (h _ (Fin.lastCases (by rw [Fin.snoc_last]; exact ha) fun i => by rw [Fin.snoc_castSucc]; exact hv i)).trans (Iff.trans ?_ (Fm.sat_ren _ _ _ _).symm)
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [Function.comp_apply, Fin.append_left, Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc]
    · simp only [Function.comp_apply, Fin.append_right]
/-- **Separation.** -/
theorem cut {Q' : (Fin (k+1) → ZFSet.{u}) → Prop} (h : Loc V a b (k+1) Q') (ab : a ≤ b) {v : Fin k → ZFSet.{u}} (hv : ∀ i, v i ∈ Lev V a) {w : ZFSet.{u}} (hw : w ∈ Lev V a) :
    ∃ y ∈ Lev V (Order.succ b), ∀ z, z ∈ y ↔ z ∈ w ∧ Q' (Fin.snoc v z) := by
  obtain ⟨m, p, φ, hp, h⟩ := h
  have t := lev_transitive (V := V) b
  have D : Dl V (Lev V b) 1 fun x => (x 0).1 ∈ w ∧ φ.Sat (ZV V) (Fin.append (Fin.snoc v (x 0).1 : Fin (k+1) → ZFSet.{u}) p) := by
    refine (Dl.memc (lev_mono ab hw) 0).and ?_
    refine (Df.fixN (n := 1) (k := k+m) (R := fun x => φ.Sat (ZV V) (Fin.append (Fin.snoc (fun i => (x (Fin.natAdd 1 (Fin.castAdd m i))).1) (x (Fin.castAdd _ 0)).1 : Fin (k+1) → ZFSet.{u})
      fun i => (x (Fin.natAdd 1 (Fin.natAdd k i))).1)) ?_ (Fin.append (fun i => ⟨v i, lev_mono ab (hv i)⟩) fun i => ⟨p i, hp i⟩)).congr fun x => ?_
    · refine ((φ.dl (V := V) b).rename (Fin.append (Fin.snoc (fun i => Fin.natAdd 1 (Fin.castAdd m i)) (Fin.castAdd _ 0) : Fin (k+1) → Fin (1+(k+m))) fun i => Fin.natAdd 1 (Fin.natAdd k i))).congr
        fun x => iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [Function.comp_apply, Fin.append_left, Fin.snoc_last, Fin.snoc_castSucc]
      · simp only [Function.comp_apply, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]
  obtain ⟨y, hy, ky⟩ := Dl.cut (Q := fun z => z ∈ w ∧ φ.Sat (ZV V) (Fin.append (Fin.snoc v z : Fin (k+1) → ZFSet.{u}) p)) D
  refine ⟨y, hy, fun z => (ky z).trans ⟨fun ⟨_, h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨t _ (lev_mono ab hw) _ h1, h1, ?_⟩⟩⟩
  all_goals
    have hz := h (Fin.snoc v z) (Fin.lastCases (by rw [Fin.snoc_last]; exact lev_transitive (V := V) a _ hw _ h1) fun i => by rw [Fin.snoc_castSucc]; exact hv i)
  · exact hz.mpr h2
  · exact hz.mp h2
end Loc

/-! ### For all levels below δ -/

variable (V δ) in
/-- **Given by bounded formulas with parameters in L_δ[V]**, one for each level below δ. -/
def Bq (k : ℕ) (Q : (Fin k → ZFSet.{u}) → Prop) : Prop := ∀ a < δ, ∃ b < δ, Loc V a b k Q
variable (V δ) in
/-- **A function given by bounded formulas**, bounded on each level. -/
def BF (k : ℕ) (f : (Fin k → ZFSet.{u}) → ZFSet.{u}) : Prop :=
  (∀ a < δ, ∃ a' < δ, ∀ v, (∀ i, v i ∈ Lev V a) → f v ∈ Lev V a') ∧ Bq V δ (k+1) fun v => v (Fin.last k) = f (Fin.init v)

variable [LE : Fact (Order.IsSuccLimit δ)]

theorem lsucc (h : a < δ) : Order.succ a < δ := LE.out.succ_lt h

/-- A box: a set of L_δ[V] that has the elements of L_a[V]. -/
theorem box (h : a < δ) : ∃ B, B ∈ Lev V (Order.succ a) ∧ ∀ z, z ∈ B ↔ z ∈ Lev V a := by
  obtain ⟨B, h1, h2⟩ := lev_set V a; exact ⟨B, h1, h2⟩

namespace Bq
variable {Q R : (Fin k → ZFSet.{u}) → Prop}

theorem congr (h : Bq V δ k Q) (e : ∀ v, R v ↔ Q v) : Bq V δ k R := fun a ha => by
  obtain ⟨b, hb, h⟩ := h a ha; exact ⟨b, hb, h.congr fun v _ => e v⟩
theorem two (h : Bq V δ k Q) (h' : Bq V δ k R) (ha : a < δ) : ∃ b < δ, a ≤ b ∧ Loc V a b k Q ∧ Loc V a b k R := by
  obtain ⟨b, hb, h⟩ := h a ha
  obtain ⟨b', hb', h'⟩ := h' a ha
  exact ⟨max a (max b b'), max_lt ha (max_lt hb hb'), le_max_left _ _, h.mono le_rfl ((le_max_left _ _).trans (le_max_right _ _)), h'.mono le_rfl ((le_max_right _ _).trans (le_max_right _ _))⟩
theorem of_loc (h : ∀ a b, Loc V a b k Q) : Bq V δ k Q := fun a ha => ⟨a, ha, h a a⟩
theorem fm (φ : Fm k) : Bq V δ k fun v => φ.Sat (ZV V) v := of_loc fun _ _ => .fm φ
theorem bd {Q : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop} (h : Bd k Q) : Bq V δ k (Q (ZV V)) := of_loc fun _ _ => .bd h
theorem false : Bq V δ k fun _ => False := of_loc fun _ _ => .false
theorem imp (h : Bq V δ k Q) (h' : Bq V δ k R) : Bq V δ k fun v => Q v → R v := fun a ha => by
  obtain ⟨b, hb, -, h1, h2⟩ := two h h' ha; exact ⟨b, hb, h1.imp h2⟩
theorem not (h : Bq V δ k Q) : Bq V δ k fun v => ¬ Q v := h.imp false
theorem true : Bq V δ k fun _ => True := false.not.congr fun _ => by simp
theorem const (P : Prop) : Bq V δ k fun _ => P := by
  by_cases h : P
  · exact true.congr fun _ => by simp [h]
  · exact false.congr fun _ => by simp [h]
theorem and (h : Bq V δ k Q) (h' : Bq V δ k R) : Bq V δ k fun v => Q v ∧ R v := (h.imp h'.not).not.congr fun _ => by tauto
theorem or (h : Bq V δ k Q) (h' : Bq V δ k R) : Bq V δ k fun v => Q v ∨ R v := (h.not.imp h').congr fun _ => by tauto
theorem iff (h : Bq V δ k Q) (h' : Bq V δ k R) : Bq V δ k fun v => (Q v ↔ R v) := ((h.imp h').and (h'.imp h)).congr fun _ => by tauto
theorem allFin : ∀ {n : ℕ} {R : Fin n → (Fin k → ZFSet.{u}) → Prop}, (∀ i, Bq V δ k (R i)) → Bq V δ k fun v => ∀ i, R i v
  | 0, _, _ => true.congr fun _ => iff_true_intro fun i => i.elim0
  | _+1, _, h => ((allFin fun i => h i.castSucc).and (h (Fin.last _))).congr fun _ => Fin.forall_fin_succ'
theorem exFin {n : ℕ} {R : Fin n → (Fin k → ZFSet.{u}) → Prop} (h : ∀ i, Bq V δ k (R i)) : Bq V δ k fun v => ∃ i, R i v :=
  (allFin fun i => (h i).not).not.congr fun _ => by simp
theorem ren (h : Bq V δ k Q) {n : ℕ} (ρ : Fin k → Fin n) : Bq V δ n fun v => Q fun i => v (ρ i) := fun a ha => by
  obtain ⟨b, hb, h⟩ := h a ha; exact ⟨b, hb, h.ren ρ⟩
theorem allv {Q : (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (j : Fin k) (h : Bq V δ (k+1) fun v => Q (Fin.init v) (v (Fin.last k))) : Bq V δ k fun v => ∀ y ∈ v j, Q v y := fun a ha => by
  obtain ⟨b, hb, h⟩ := h a ha; exact ⟨b, hb, h.all j⟩
theorem cst {Q : (Fin (k+1) → ZFSet.{u}) → Prop} (h : Bq V δ (k+1) Q) {c : ZFSet.{u}} (hc : c ∈ Lev V δ) : Bq V δ k fun v => Q (Fin.snoc v c) := fun a ha => by
  obtain ⟨d, hd, hc⟩ := lev_lt LE.out hc
  obtain ⟨b, hb, h⟩ := h _ (max_lt ha hd)
  refine ⟨max b d, max_lt hb hd, ?_⟩
  exact ((h.mono le_rfl (le_max_left b d)).cst (lev_mono (le_max_right _ _) hc) (lev_mono (le_max_right _ _) hc)).mono (le_max_left _ _) le_rfl
/-- **Substitution.** -/
theorem sub {Q : (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (h : Bq V δ (k+1) fun v => Q (Fin.init v) (v (Fin.last k))) {f : (Fin k → ZFSet.{u}) → ZFSet.{u}} (hf : BF V δ k f) :
    Bq V δ k fun v => Q v (f v) := fun a ha => by
  obtain ⟨a', ha', k1⟩ := hf.1 a ha
  obtain ⟨B, hB, kB⟩ := box (V := V) (δ := δ) ha'
  have h1 : Bq V δ (k+1) fun v => ∃ y ∈ v (Fin.last k), y = f (Fin.init v) ∧ Q (Fin.init v) y := by
    refine (Bq.allv (Q := fun v y => ¬ (y = f (Fin.init v) ∧ Q (Fin.init v) y)) (Fin.last k) ?_).not.congr fun v => by simp
    refine Bq.not (Bq.and ?_ ?_)
    · refine (hf.2.ren (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (k+1)) : Fin (k+1) → Fin (k+2))).congr fun v => ?_
      beta_reduce; rw [Fin.snoc_last]
      exact iff_of_eq (congrArg (fun w => v (Fin.last (k+1)) = f w) (funext fun i => by simp [Fin.init]))
    · refine (h.ren (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (k+1)) : Fin (k+1) → Fin (k+2))).congr fun v => ?_
      beta_reduce; rw [Fin.snoc_last]
      exact iff_of_eq (congrArg (fun w => Q w (v (Fin.last (k+1)))) (funext fun i => by simp [Fin.init]))
  obtain ⟨b, hb, h2⟩ := h1.cst (lev_mono (lsucc ha').le hB) a ha
  refine ⟨b, hb, h2.congr fun v hv => ?_⟩
  rw [Fin.snoc_last, Fin.init_snoc]
  exact ⟨fun q => ⟨_, (kB _).mpr (k1 v hv), rfl, q⟩, fun ⟨y, _, e, q⟩ => e ▸ q⟩
end Bq

namespace BF
variable {f g : (Fin k → ZFSet.{u}) → ZFSet.{u}}

theorem congr (h : BF V δ k f) (e : ∀ v, g v = f v) : BF V δ k g := by rwa [show g = f from funext e]
theorem ren (h : BF V δ k f) {n : ℕ} (ρ : Fin k → Fin n) : BF V δ n fun v => f fun i => v (ρ i) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨a', ha', k1⟩ := h.1 a ha; exact ⟨a', ha', fun v hv => k1 _ fun i => hv _⟩
  · refine (h.2.ren (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last n) : Fin (k+1) → Fin (n+1))).congr fun v => ?_
    beta_reduce; rw [Fin.snoc_last]
    exact iff_of_eq (congrArg (fun w => v (Fin.last n) = f w) (funext fun i => by simp [Fin.init]))
theorem up (h : BF V δ k f) : BF V δ (k+1) fun v => f (Fin.init v) := h.ren Fin.castSucc
theorem vr (i : Fin k) : BF V δ k fun v => v i :=
  ⟨fun a ha => ⟨a, ha, fun _ hv => hv i⟩, .of_loc fun _ _ => .eq _ _⟩
theorem vr' {f : (Fin k → ZFSet.{u}) → ZFSet.{u}} (h : ∃ i, ∀ v, f v = v i) : BF V δ k f := by
  obtain ⟨i, h⟩ := h; exact (vr i).congr h
theorem cst {c : ZFSet.{u}} (hc : c ∈ Lev V δ) : BF V δ k fun _ => c := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨d, hd, hc⟩ := lev_lt LE.out hc; exact ⟨d, hd, fun _ _ => hc⟩
  · refine (Bq.cst (Q := fun v : Fin (k+2) → ZFSet.{u} => v (Fin.last k).castSucc = v (Fin.last _)) (.of_loc fun _ _ => .eq _ _) hc).congr fun v => ?_
    rw [Fin.snoc_castSucc, Fin.snoc_last]
end BF

section Terms
variable {f g h : (Fin k → ZFSet.{u}) → ZFSet.{u}}

theorem bq_mem (hf : BF V δ k f) (hg : BF V δ k g) : Bq V δ k fun v => f v ∈ g v :=
  Bq.sub (Q := fun v x => x ∈ g v) (Bq.sub (Q := fun v x => v (Fin.last k) ∈ x) (.of_loc fun _ _ => .mem _ _) hg.up) hf
theorem bq_eq (hf : BF V δ k f) (hg : BF V δ k g) : Bq V δ k fun v => f v = g v := Bq.sub (Q := fun v x => x = g v) hg.2 hf
theorem bq_big (hf : BF V δ k f) : Bq V δ k fun v => f v ∈ V := Bq.sub (Q := fun _ x => x ∈ V) (.of_loc fun _ _ => .big _) hf
theorem bq_all {Q : (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (hf : BF V δ k f) (h : Bq V δ (k+1) fun v => Q (Fin.init v) (v (Fin.last k))) : Bq V δ k fun v => ∀ y ∈ f v, Q v y := by
  refine Bq.sub (Q := fun v x => ∀ y ∈ x, Q v y) (Bq.allv (Q := fun v y => Q (Fin.init v) y) (Fin.last k) ?_) hf
  refine (h.ren (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (k+1)) : Fin (k+1) → Fin (k+2))).congr fun v => ?_
  beta_reduce; rw [Fin.snoc_last]
  exact iff_of_eq (congrArg (fun w => Q w (v (Fin.last (k+1)))) (funext fun i => by simp [Fin.init]))
theorem bq_ex {Q : (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (hf : BF V δ k f) (h : Bq V δ (k+1) fun v => Q (Fin.init v) (v (Fin.last k))) : Bq V δ k fun v => ∃ y ∈ f v, Q v y :=
  (bq_all (Q := fun v y => ¬ Q v y) hf h.not).not.congr fun _ => by simp

/-- **Functions by comprehension.** -/
theorem BF.cut (hq : Bq V δ (k+1) fun v => v (Fin.last k) ∈ f (Fin.init v)) (hb : ∀ a < δ, ∃ a' < δ, ∀ v, (∀ i, v i ∈ Lev V a) → ∀ z ∈ f v, z ∈ Lev V a') : BF V δ k f := by
  have key : ∀ a < δ, ∃ a' < δ, ∀ v, (∀ i, v i ∈ Lev V a) → f v ∈ Lev V a' := by
    intro a ha
    obtain ⟨a', ha', k1⟩ := hb a ha
    obtain ⟨B, hB, kB⟩ := box (V := V) (δ := δ) ha'
    obtain ⟨b, hb, h⟩ := hq _ (max_lt ha (lsucc ha'))
    let b' := max (max a (Order.succ a')) b
    have hb' : b' < δ := max_lt (max_lt ha (lsucc ha')) hb
    refine ⟨Order.succ b', lsucc hb', fun v hv => ?_⟩
    obtain ⟨y, hy, ky⟩ := (h.mono le_rfl (le_max_right _ _ : b ≤ b')).cut (le_max_left _ _) (v := v) (fun i => lev_mono (le_max_left _ _) (hv i)) (lev_mono (le_max_right _ _) hB)
    have : f v = y := ZFSet.ext fun z => by
      rw [ky, Fin.snoc_last, Fin.init_snoc, kB]
      exact ⟨fun hz => ⟨k1 v hv z hz, hz⟩, fun h => h.2⟩
    rw [this]; exact hy
  refine ⟨key, fun a ha => ?_⟩
  obtain ⟨a', ha', k1⟩ := hb a ha
  obtain ⟨B, hB, kB⟩ := box (V := V) (δ := δ) ha'
  have : Bq V δ (k+1) fun v => (∀ z ∈ v (Fin.last k), z ∈ f (Fin.init v)) ∧ ∀ z ∈ B, z ∈ f (Fin.init v) → z ∈ v (Fin.last k) := by
    have q : Bq V δ (k+2) fun v => v (Fin.last _) ∈ f (Fin.init (Fin.init v)) := by
      refine (hq.ren (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (k+1)) : Fin (k+1) → Fin (k+2))).congr fun v => ?_
      beta_reduce; rw [Fin.snoc_last]
      exact iff_of_eq (congrArg (fun w => v (Fin.last (k+1)) ∈ f w) (funext fun i => by simp [Fin.init]))
    refine Bq.and (bq_all (Q := fun v z => z ∈ f (Fin.init v)) (.vr _) q) (bq_all (Q := fun v z => z ∈ f (Fin.init v) → z ∈ v (Fin.last k)) (.cst (lev_mono (lsucc ha').le hB)) (q.imp ?_))
    exact Bq.of_loc fun _ _ => .mem _ _
  obtain ⟨b, hb, h⟩ := this a ha
  refine ⟨b, hb, h.congr fun v hv => ⟨fun e => by rw [e]; exact ⟨fun _ h => h, fun _ _ h => h⟩, fun ⟨h1, h2⟩ => ZFSet.ext fun z => ⟨h1 z, fun hz => h2 z ?_ hz⟩⟩⟩
  exact (kB z).mpr (k1 _ (fun i => hv _) z hz)
end Terms

/-- A variable, by its position. -/
macro "vb" : term => `(BF.vr' ⟨_, fun _ => rfl⟩)

/-- Relations and functions given by bounded formulas, by their form. -/
macro "bq" : tactic => `(tactic| repeat' (first
  | with_reducible exact Bq.true
  | with_reducible exact Bq.false
  | with_reducible assumption
  | with_reducible refine Bq.and ?_ ?_
  | with_reducible refine Bq.or ?_ ?_
  | with_reducible refine Bq.iff ?_ ?_
  | with_reducible refine Bq.not ?_
  | with_reducible refine bq_ex ?_ ?_
  | with_reducible refine bq_all ?_ ?_
  | with_reducible refine Bq.imp ?_ ?_
  | with_reducible refine bq_mem ?_ ?_
  | with_reducible refine bq_eq ?_ ?_
  | with_reducible refine bq_big ?_
  | exact BF.vr' ⟨_, fun _ => rfl⟩
  | with_reducible exact BF.cst (by assumption)))

/-! ### Operations on sets -/

section Ops
variable {f g : (Fin k → ZFSet.{u}) → ZFSet.{u}}

theorem upr_succ {x y : ZFSet.{u}} (hx : x ∈ Lev V a) (hy : y ∈ Lev V a) : ({x, y} : ZFSet.{u}) ∈ Lev V (Order.succ a) := by
  obtain ⟨z, hz, kz⟩ := Dl.cut (V := V) (a := a) (Q := fun z => z = x ∨ z = y) ((Dl.eqc hx 0).or (Dl.eqc hy 0))
  have : ({x, y} : ZFSet.{u}) = z := ZFSet.ext fun w => by
    rw [ZFSet.mem_pair, kz]; exact ⟨fun h => ⟨h.elim (fun e => e ▸ hx) fun e => e ▸ hy, h⟩, fun h => h.2⟩
  rw [this]; exact hz
theorem pair_two {x y : ZFSet.{u}} (hx : x ∈ Lev V a) (hy : y ∈ Lev V a) : ZFSet.pair x y ∈ Lev V (Order.succ (Order.succ a)) := by
  have h := upr_succ hx hx
  rw [ZFSet.pair_eq_singleton] at h
  exact upr_succ h (upr_succ hx hy)

theorem BF.upr (hf : BF V δ k f) (hg : BF V δ k g) : BF V δ k fun v => {f v, g v} := by
  refine .cut (((bq_eq vb hf.up).or (bq_eq vb hg.up)).congr fun v => ZFSet.mem_pair) fun a ha => ?_
  obtain ⟨a1, h1, k1⟩ := hf.1 a ha
  obtain ⟨a2, h2, k2⟩ := hg.1 a ha
  refine ⟨max a1 a2, max_lt h1 h2, fun v hv z hz => ?_⟩
  rcases ZFSet.mem_pair.mp hz with rfl | rfl
  · exact lev_mono (le_max_left _ _) (k1 v hv)
  · exact lev_mono (le_max_right _ _) (k2 v hv)
theorem BF.sing (hf : BF V δ k f) : BF V δ k fun v => {f v} := (hf.upr hf).congr fun _ => (ZFSet.pair_eq_singleton _).symm
theorem BF.pair (hf : BF V δ k f) (hg : BF V δ k g) : BF V δ k fun v => ZFSet.pair (f v) (g v) := hf.sing.upr (hf.upr hg)
theorem BF.sU (hf : BF V δ k f) : BF V δ k fun v => (f v).sUnion := by
  refine .cut ((bq_ex (Q := fun v y => v (Fin.last k) ∈ y) hf.up (bq_mem vb vb)).congr fun v => ZFSet.mem_sUnion) fun a ha => ?_
  obtain ⟨a1, h1, k1⟩ := hf.1 a ha
  refine ⟨a1, h1, fun v hv z hz => ?_⟩
  obtain ⟨y, hy, hz⟩ := ZFSet.mem_sUnion.mp hz
  have t := lev_transitive (V := V) a1
  exact t _ (t _ (k1 v hv) _ hy) _ hz
theorem BF.sep {Q : (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (hf : BF V δ k f) (h : Bq V δ (k+1) fun v => Q (Fin.init v) (v (Fin.last k))) : BF V δ k fun v => ZFSet.sep (Q v) (f v) := by
  refine .cut (((bq_mem vb hf.up).and h).congr fun v => ZFSet.mem_sep) fun a ha => ?_
  obtain ⟨a1, h1, k1⟩ := hf.1 a ha
  exact ⟨a1, h1, fun v hv z hz => lev_transitive (V := V) a1 _ (k1 v hv) _ (ZFSet.mem_sep.mp hz).1⟩
theorem BF.emp : BF V δ k fun _ => ∅ := .cst (by have := (ord_mem (V := V) δ 0).mpr LE.out.bot_lt; rwa [Ordinal.toZFSet_zero] at this)
theorem BF.uni (hf : BF V δ k f) (hg : BF V δ k g) : BF V δ k fun v => f v ∪ g v := (hf.upr hg).sU.congr fun _ => rfl
theorem BF.dif (hf : BF V δ k f) (hg : BF V δ k g) : BF V δ k fun v => f v \ g v :=
  (BF.sep (Q := fun v z => ¬ z ∈ g v) hf (bq_mem vb hg.up).not).congr fun v => ZFSet.ext fun z => by rw [ZFSet.mem_sdiff, ZFSet.mem_sep]

/-- **Substitution of functions.** -/
theorem Bq.app {m n : ℕ} : ∀ {k : ℕ} {Q : (Fin (n+k) → ZFSet.{u}) → Prop} {F : Fin k → (Fin n → ZFSet.{u}) → ZFSet.{u}}, Bq V δ (n+k) Q → (∀ i, BF V δ n (F i)) → Bq V δ n fun v => Q (Fin.append v fun i => F i v)
  | 0, Q, F, h, _ => (h.ren (n := n) (fun i => i)).congr fun v => iff_of_eq (congrArg Q (by
      rw [Subsingleton.elim (fun i : Fin 0 => F i v) Fin.elim0, Fin.append_elim0]; rfl))
  | k+1, Q, F, h, hF => by
    have h1 : Bq V δ (n+k) fun v => Q (Fin.snoc v (F (Fin.last k) fun i => v (Fin.castAdd k i)) : Fin (n+k+1) → ZFSet.{u}) :=
      Bq.sub (k := n+k) (Q := fun v x => Q (Fin.snoc v x : Fin (n+k+1) → ZFSet.{u})) (h.congr fun v => iff_of_eq (congrArg Q (Fin.snoc_init_self (n := n+k) v))) ((hF (Fin.last k)).ren (Fin.castAdd k))
    refine (Bq.app (m := m) h1 fun i => hF i.castSucc).congr fun v => iff_of_eq (congrArg Q ?_)
    simp only [Fin.append_left]
    exact append_last v (fun i => F i.castSucc v) (F (Fin.last k) v) ▸ congrArg (Fin.append v) (funext fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]
      · rw [Fin.snoc_castSucc])
theorem Bq.comp {n : ℕ} {Q : (Fin k → ZFSet.{u}) → Prop} (h : Bq V δ k Q) {F : Fin k → (Fin n → ZFSet.{u}) → ZFSet.{u}} (hF : ∀ i, BF V δ n (F i)) : Bq V δ n fun v => Q fun i => F i v :=
  (Bq.app (m := 0) (h.ren (Fin.natAdd n)) hF).congr fun v => by simp only [Fin.append_right]
theorem BF.comp {n : ℕ} (h : BF V δ k f) {F : Fin k → (Fin n → ZFSet.{u}) → ZFSet.{u}} (hF : ∀ i, BF V δ n (F i)) : BF V δ n fun v => f fun i => F i v := by
  refine ⟨fun a ha => ?_, ?_⟩
  · choose a' h1 h2 using fun i => (hF i).1 a ha
    obtain ⟨B, hB, kB⟩ : ∃ B < δ, ∀ i, a' i ≤ B := by
      rcases isEmpty_or_nonempty (Fin k) with e | e
      · exact ⟨0, LE.out.bot_lt, fun i => e.elim i⟩
      · obtain ⟨i, hi⟩ := Finite.exists_max a'; exact ⟨a' i, h1 i, hi⟩
    obtain ⟨d, hd, k1⟩ := h.1 B hB
    exact ⟨d, hd, fun v hv => k1 _ fun i => lev_mono (kB i) (h2 i v hv)⟩
  · refine (h.2.comp (F := Fin.snoc (fun i v => F i (Fin.init v)) fun v => v (Fin.last n)) (Fin.lastCases ?_ fun i => ?_)).congr fun v => ?_
    rotate_left
    · rw [Fin.snoc_last]; exact .vr _
    · rw [Fin.snoc_castSucc]; exact (hF i).up
    · beta_reduce; rw [Fin.snoc_last]
      exact iff_of_eq (congrArg (fun w => v (Fin.last n) = f w) (funext fun i => by simp [Fin.init]))
theorem BF.into (h : BF V δ k f) {v : Fin k → ZFSet.{u}} (hv : ∀ i, v i ∈ Lev V δ) : f v ∈ Lev V δ := by
  choose d h1 h2 using fun i => lev_lt LE.out (hv i)
  obtain ⟨B, hB, kB⟩ : ∃ B < δ, ∀ i, d i ≤ B := by
    rcases isEmpty_or_nonempty (Fin k) with e | e
    · exact ⟨0, LE.out.bot_lt, fun i => e.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max d; exact ⟨d i, h1 i, hi⟩
  obtain ⟨a', ha', k1⟩ := h.1 B hB
  exact lev_mono ha'.le (k1 v fun i => lev_mono (kB i) (h2 i))
end Ops

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
