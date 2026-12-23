import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigNext

/-!
# Definable relations without formulas

`Df S n Q`: the relation Q on n-tuples is definable with parameters in the structure S. The closure lemmas replace the writing of
formulas. `Dt N d`: the same over the level (d, <, T, N) of the hierarchy of `pairRule`; `Fnc`: functions of tuples whose graph is
definable. For closed d the pairing and its inverses are definable, and by `next_level` a definable subset has a number
below the next closed ordinal (`Dt.num`).
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Any structure -/

section General
variable {L : Language.{0,0}} {M : Type v}

/-- **Definable with parameters.** -/
def Df (S : L.Structure M) (n : ℕ) (Q : (Fin n → M) → Prop) : Prop :=
  ∃ (m : ℕ) (χ : L.BoundedFormula Empty (m+n)) (p : Fin m → M), ∀ v, Q v ↔ χ.Realize default (Fin.append p v)

theorem exists_rename {n m : ℕ} (φ : L.BoundedFormula Empty n) (ρ : Fin n → Fin m) : ∃ ψ : L.BoundedFormula Empty m,
    ∀ {M : Type v} (_ : L.Structure M) (w : Fin m → M), ψ.Realize default w ↔ φ.Realize default (w ∘ ρ) := by
  let g : Empty ⊕ Fin n → Empty ⊕ Fin m := Sum.map id ρ
  refine ⟨Language.BoundedFormula.relabel (n := m) (k := 0) g φ.toFormula, fun S w => ?_⟩
  rw [Language.BoundedFormula.realize_relabel]
  have := Language.BoundedFormula.realize_toFormula φ (Sum.elim (default : Empty → _) (w ∘ ρ))
  rw [Language.Formula.Realize] at this
  refine Iff.trans (iff_of_eq (congr (congrArg _ ?_) (Subsingleton.elim _ _))) (this.trans (iff_of_eq (congr (congrArg _ ?_) ?_)))
  · funext i
    rcases i with i | i
    · exact i.elim
    · rfl
  · exact Subsingleton.elim _ _
  · rfl

variable {S : L.Structure M} {n : ℕ} {Q R : (Fin n → M) → Prop}

theorem Df.congr (h : Df S n Q) (e : ∀ v, R v ↔ Q v) : Df S n R := by
  obtain ⟨m, χ, p, k⟩ := h
  exact ⟨m, χ, p, fun v => (e v).trans (k v)⟩

/-- Relations given by one formula. -/
theorem Df.of (χ : L.BoundedFormula Empty n) : Df S n fun v => χ.Realize default v := by
  obtain ⟨ψ, h⟩ := exists_rename.{v} χ (Fin.natAdd 0)
  refine ⟨0, ψ, Fin.elim0, fun v => (iff_of_eq (congrArg _ ?_)).trans (h S _).symm⟩
  funext i; simp

theorem Df.rename (h : Df S n Q) {k : ℕ} (ρ : Fin n → Fin k) : Df S k fun v => Q (v ∘ ρ) := by
  obtain ⟨m, χ, p, e⟩ := h
  obtain ⟨ψ, h⟩ := exists_rename.{v} χ (Fin.addCases (Fin.castAdd k) (fun i => Fin.natAdd m (ρ i)) : _ → Fin (m+k))
  refine ⟨m, ψ, p, fun v => (e _).trans ((iff_of_eq (congrArg _ ?_)).trans (h S _).symm)⟩
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- A variable replaced by a parameter. -/
theorem Df.fix {Q : (Fin (n+1) → M) → Prop} (h : Df S (n+1) Q) (c : M) : Df S n fun v => Q (Fin.snoc v c) := by
  obtain ⟨m, χ, p, e⟩ := h
  obtain ⟨ψ, h⟩ := exists_rename.{v} χ (Fin.addCases (fun i : Fin m => Fin.castAdd n i.castSucc)
    (Fin.snoc (fun i : Fin n => Fin.natAdd (m+1) i) (Fin.castAdd n (Fin.last m)) : Fin (n+1) → _) : _ → Fin ((m+1)+n))
  refine ⟨m+1, ψ, Fin.snoc p c, fun v => (e _).trans ((iff_of_eq (congrArg _ ?_)).trans (h S _).symm)⟩
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp
  · rw [Fin.append_right, Function.comp_apply, Fin.addCases_right]
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem append_last {m : ℕ} (p : Fin m → M) (v : Fin n → M) (x : M) :
    Fin.append p (Fin.snoc v x : Fin (n+1) → M) = (Fin.snoc (Fin.append p v) x : Fin ((m+n)+1) → M) := by
  funext i
  refine Fin.lastCases (motive := fun i : Fin ((m+n)+1) => Fin.append p (Fin.snoc v x : Fin (n+1) → M) i =
    (Fin.snoc (Fin.append p v) x : Fin ((m+n)+1) → M) i) ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    exact (Fin.append_right p (Fin.snoc v x : Fin (n+1) → M) (Fin.last n)).trans (Fin.snoc_last _ _)
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact Fin.append_left p (Fin.snoc v x : Fin (n+1) → M) i
    · rw [Fin.append_right]
      exact (Fin.append_right p (Fin.snoc v x : Fin (n+1) → M) i.castSucc).trans (Fin.snoc_castSucc _ _ _)

theorem Df.imp (h : Df S n Q) (k : Df S n R) : Df S n fun v => Q v → R v := by
  obtain ⟨m, χ, p, e⟩ := h
  obtain ⟨m', χ', p', e'⟩ := k
  obtain ⟨ψ, h⟩ := exists_rename.{v} χ (Fin.addCases (fun i => Fin.castAdd n (Fin.castAdd m' i))
    (fun i => Fin.natAdd (m+m') i) : _ → Fin ((m+m')+n))
  obtain ⟨ψ', h'⟩ := exists_rename.{v} χ' (Fin.addCases (fun i => Fin.castAdd n (Fin.natAdd m i))
    (fun i => Fin.natAdd (m+m') i) : _ → Fin ((m+m')+n))
  refine ⟨m+m', ψ.imp ψ', Fin.append p p', fun v => ?_⟩
  rw [Language.BoundedFormula.realize_imp]
  refine imp_congr ((e _).trans ((iff_of_eq (congrArg _ ?_)).trans (h S _).symm))
    ((e' _).trans ((iff_of_eq (congrArg _ ?_)).trans (h' S _).symm)) <;>
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem Df.all {Q : (Fin n → M) → M → Prop} (h : Df S (n+1) fun v => Q (Fin.init v) (v (Fin.last n))) :
    Df S n fun v => ∀ x, Q v x := by
  obtain ⟨m, χ, p, e⟩ := h
  refine ⟨m, Language.BoundedFormula.all χ, p, fun v => ?_⟩
  rw [Language.BoundedFormula.realize_all]
  refine forall_congr' fun x => ?_
  have := e (Fin.snoc v x)
  simp only [Fin.init_snoc, Fin.snoc_last] at this
  exact this.trans (iff_of_eq (congrArg _ (append_last p v x)))

theorem Df.false : Df S n fun _ => False := ⟨0, .falsum, Fin.elim0, fun _ => Iff.rfl⟩
theorem Df.not (h : Df S n Q) : Df S n fun v => ¬ Q v := h.imp .false
theorem Df.true : Df S n fun _ => True := Df.false.not.congr fun _ => by simp
theorem Df.and (h : Df S n Q) (k : Df S n R) : Df S n fun v => Q v ∧ R v :=
  (h.imp k.not).not.congr fun v => by tauto
theorem Df.or (h : Df S n Q) (k : Df S n R) : Df S n fun v => Q v ∨ R v :=
  (h.not.imp k).congr fun v => by tauto
theorem Df.iff (h : Df S n Q) (k : Df S n R) : Df S n fun v => (Q v ↔ R v) :=
  ((h.imp k).and (k.imp h)).congr fun v => by tauto
theorem Df.const (a : Prop) : Df S n fun _ => a := by
  by_cases h : a
  · exact Df.true.congr fun _ => by simp [h]
  · exact Df.false.congr fun _ => by simp [h]
theorem Df.ex {Q : (Fin n → M) → M → Prop} (h : Df S (n+1) fun v => Q (Fin.init v) (v (Fin.last n))) :
    Df S n fun v => ∃ x, Q v x :=
  (Df.all (Q := fun v x => ¬ Q v x) h.not).not.congr fun v => by simp

theorem Df.eq (i j : Fin n) : Df S n fun v => v i = v j :=
  Df.of (.equal (.var (.inr i)) (.var (.inr j)))

end General

/-! ### The levels of T -/

section Level
variable {N : Set (Set Ordinal.{u})} {d : Ordinal.{u}}

/-- Definable over (d, <, T, N) with parameters. -/
def Dt (N : Set (Set Ordinal.{u})) (d : Ordinal.{u}) (n : ℕ) (Q : (Fin n → Iio d) → Prop) : Prop :=
  Df (str (A := Iio d) (fun x y => In N x.1 y.1) fun x => T N x.1 ∈ N) n Q

variable {n : ℕ} {Q R : (Fin n → Iio d) → Prop}

theorem Dt.congr (h : Dt N d n Q) (e : ∀ v, R v ↔ Q v) : Dt N d n R := Df.congr h e
theorem Dt.rename (h : Dt N d n Q) {k : ℕ} (ρ : Fin n → Fin k) : Dt N d k fun v => Q (v ∘ ρ) := Df.rename h ρ
theorem Dt.imp (h : Dt N d n Q) (k : Dt N d n R) : Dt N d n fun v => Q v → R v := Df.imp h k
theorem Dt.not (h : Dt N d n Q) : Dt N d n fun v => ¬ Q v := Df.not h
theorem Dt.and (h : Dt N d n Q) (k : Dt N d n R) : Dt N d n fun v => Q v ∧ R v := Df.and h k
theorem Dt.or (h : Dt N d n Q) (k : Dt N d n R) : Dt N d n fun v => Q v ∨ R v := Df.or h k
theorem Dt.iff (h : Dt N d n Q) (k : Dt N d n R) : Dt N d n fun v => (Q v ↔ R v) := Df.iff h k
theorem Dt.const (a : Prop) : Dt N d n fun _ => a := Df.const a
theorem Dt.all {Q : (Fin n → Iio d) → Iio d → Prop} (h : Dt N d (n+1) fun v => Q (Fin.init v) (v (Fin.last n))) :
    Dt N d n fun v => ∀ x, Q v x := Df.all h
theorem Dt.ex {Q : (Fin n → Iio d) → Iio d → Prop} (h : Dt N d (n+1) fun v => Q (Fin.init v) (v (Fin.last n))) :
    Dt N d n fun v => ∃ x, Q v x := Df.ex h

/-- A function of tuples with values below d and a definable graph. -/
def Fnc (N : Set (Set Ordinal.{u})) (d : Ordinal.{u}) (n : ℕ) (f : (Fin n → Iio d) → Ordinal.{u}) : Prop :=
  (∀ v, f v < d) ∧ Dt N d (n+1) fun v => (v (Fin.last n)).1 = f (Fin.init v)

variable {f g h : (Fin n → Iio d) → Ordinal.{u}}

theorem Fnc.proj (i : Fin n) (e : ∀ v, f v = (v i).1) : Fnc N d n f :=
  ⟨fun v => (e v).trans_lt (v i).2, (Df.eq (Fin.last n) i.castSucc).congr fun v => by rw [e, Subtype.ext_iff]; rfl⟩

theorem Fnc.const {c : Ordinal.{u}} (hc : c < d) : Fnc N d n fun _ => c := by
  refine ⟨fun _ => hc, ?_⟩
  refine ((Df.eq (Fin.last n).castSucc (Fin.last (n+1))).fix (⟨c, hc⟩ : Iio d)).congr fun v => ?_
  rw [Fin.snoc_last, Fin.snoc_castSucc, Subtype.ext_iff]

theorem Fnc.init (hf : Fnc N d n f) : Fnc N d (n+1) fun v => f (Fin.init v) := by
  refine ⟨fun v => hf.1 _, (hf.2.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)))).congr fun v => ?_⟩
  have e : Fin.init (v ∘ (Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))) =
      Fin.init (Fin.init v) := by
    funext i; simp [Fin.init]
  simp [e]

/-- Substitution of definable functions. -/
theorem Dt.sub1 {R : Ordinal.{u} → Prop} (hR : Dt N d 1 fun v => R (v 0).1) (hf : Fnc N d n f) :
    Dt N d n fun v => R (f v) := by
  refine (Dt.ex (Q := fun v x => x.1 = f v ∧ R x.1) (hf.2.and (hR.rename fun _ => Fin.last n))).congr fun v => ?_
  exact ⟨fun k => ⟨⟨f v, hf.1 v⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩

theorem Dt.sub2 {R : Ordinal.{u} → Ordinal.{u} → Prop} (hR : Dt N d 2 fun v => R (v 0).1 (v 1).1) (hf : Fnc N d n f)
    (hg : Fnc N d n g) : Dt N d n fun v => R (f v) (g v) := by
  refine (Dt.ex (Q := fun v x => x.1 = f v ∧ R x.1 (g v)) (hf.2.and ?_)).congr fun v => ?_
  · refine (Dt.ex (Q := fun v y => y.1 = g (Fin.init v) ∧ R (v (Fin.last n)).1 y.1)
      (hg.init.2.and (hR.rename ![(Fin.last n).castSucc, Fin.last (n+1)]))).congr fun v => ?_
    exact ⟨fun k => ⟨⟨g _, hg.1 _⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩
  · exact ⟨fun k => ⟨⟨f v, hf.1 v⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩

theorem Dt.sub3 {R : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop}
    (hR : Dt N d 3 fun v => R (v 0).1 (v 1).1 (v 2).1) (hf : Fnc N d n f)
    (hg : Fnc N d n g) (hh : Fnc N d n h) : Dt N d n fun v => R (f v) (g v) (h v) := by
  refine (Dt.ex (Q := fun v x => x.1 = f v ∧ R x.1 (g v) (h v)) (hf.2.and ?_)).congr fun v => ?_
  · refine (Dt.ex (Q := fun v y => y.1 = g (Fin.init v) ∧ R (v (Fin.last n)).1 y.1 (h (Fin.init v)))
      (hg.init.2.and ?_)).congr fun v => ?_
    · refine (Dt.ex (Q := fun v z => z.1 = h (Fin.init (Fin.init v)) ∧ R (Fin.init v (Fin.last n)).1
        (v (Fin.last (n+1))).1 z.1) (hh.init.init.2.and
          (hR.rename ![(Fin.last n).castSucc.castSucc, (Fin.last (n+1)).castSucc, Fin.last (n+2)]))).congr fun v => ?_
      exact ⟨fun k => ⟨⟨h _, hh.1 _⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩
    · exact ⟨fun k => ⟨⟨g _, hg.1 _⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩
  · exact ⟨fun k => ⟨⟨f v, hf.1 v⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩

theorem Fnc.app1 {F : Ordinal.{u} → Ordinal.{u}} (hF : Dt N d 2 fun v => (v 0).1 = F (v 1).1) (b : ∀ x < d, F x < d)
    (hf : Fnc N d n f) : Fnc N d n fun v => F (f v) :=
  ⟨fun v => b _ (hf.1 v), Dt.sub2 (R := fun x y => x = F y) hF (.proj (Fin.last n) fun _ => rfl) hf.init⟩

theorem Fnc.app2 {F : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}}
    (hF : Dt N d 3 fun v => (v 0).1 = F (v 1).1 (v 2).1) (b : ∀ x < d, ∀ y < d, F x y < d)
    (hf : Fnc N d n f) (hg : Fnc N d n g) : Fnc N d n fun v => F (f v) (g v) :=
  ⟨fun v => b _ (hf.1 v) _ (hg.1 v),
    Dt.sub3 (R := fun x y z => x = F y z) hF (.proj (Fin.last n) fun _ => rfl) hf.init hg.init⟩

/-! Atoms -/

theorem Dt.eq (hf : Fnc N d n f) (hg : Fnc N d n g) : Dt N d n fun v => f v = g v :=
  Dt.sub2 (R := fun x y => x = y) ((Df.eq (0 : Fin 2) 1).congr fun _ => Subtype.ext_iff.symm) hf hg
theorem Dt.lt (hf : Fnc N d n f) (hg : Fnc N d n g) : Dt N d n fun v => f v < g v :=
  Dt.sub2 (R := fun x y => x < y) ((Df.of (ltF (0 : Fin 2) 1)).congr fun _ => Iff.rfl) hf hg
theorem Dt.mem (hf : Fnc N d n f) (hg : Fnc N d n g) : Dt N d n fun v => f v ∈ T N (g v) :=
  Dt.sub2 (R := fun x y => x ∈ T N y) ((Df.of (memF (0 : Fin 2) 1)).congr fun _ => Iff.rfl) hf hg
theorem Dt.big (hf : Fnc N d n f) : Dt N d n fun v => T N (f v) ∈ N :=
  Dt.sub1 (R := fun x => T N x ∈ N) ((Df.of (bigF (0 : Fin 1))).congr fun _ => Iff.rfl) hf

/-! Bounded quantifiers over the ordinals -/

theorem Dt.allB {Q : (Fin n → Iio d) → Ordinal.{u} → Prop} (hf : Fnc N d n f)
    (h : Dt N d (n+1) fun v => Q (Fin.init v) (v (Fin.last n)).1) : Dt N d n fun v => ∀ x, x < f v → Q v x := by
  refine (Dt.all (Q := fun v x => x.1 < f v → Q v x.1)
    ((Dt.lt (.proj (Fin.last n) fun _ => rfl) hf.init).imp h)).congr fun v => ?_
  exact ⟨fun k x => k x.1, fun k x hx => k ⟨x, hx.trans (hf.1 v)⟩ hx⟩

theorem Dt.exB {Q : (Fin n → Iio d) → Ordinal.{u} → Prop} (hf : Fnc N d n f)
    (h : Dt N d (n+1) fun v => Q (Fin.init v) (v (Fin.last n)).1) : Dt N d n fun v => ∃ x, x < f v ∧ Q v x := by
  refine (Dt.ex (Q := fun v x => x.1 < f v ∧ Q v x.1)
    ((Dt.lt (.proj (Fin.last n) fun _ => rfl) hf.init).and h)).congr fun v => ?_
  exact ⟨fun ⟨x, hx, k⟩ => ⟨⟨x, hx.trans (hf.1 v)⟩, hx, k⟩, fun ⟨x, hx, k⟩ => ⟨x.1, hx, k⟩⟩

theorem Dt.allD {Q : (Fin n → Iio d) → Ordinal.{u} → Prop}
    (h : Dt N d (n+1) fun v => Q (Fin.init v) (v (Fin.last n)).1) : Dt N d n fun v => ∀ x, x < d → Q v x :=
  (Dt.all (Q := fun v x => Q v x.1) h).congr fun _ => ⟨fun k x => k x.1 x.2, fun k x hx => k ⟨x, hx⟩⟩

theorem Dt.exD {Q : (Fin n → Iio d) → Ordinal.{u} → Prop}
    (h : Dt N d (n+1) fun v => Q (Fin.init v) (v (Fin.last n)).1) : Dt N d n fun v => ∃ x, x < d ∧ Q v x :=
  (Dt.ex (Q := fun v x => Q v x.1) h).congr fun _ => ⟨fun ⟨x, hx, k⟩ => ⟨⟨x, hx⟩, k⟩, fun ⟨x, k⟩ => ⟨x.1, x.2, k⟩⟩

/-- **A definable set has a number below the next closed ordinal.** -/
theorem Dt.num (hd : Closed d) {d' : Ordinal.{u}} (hd' : Closed d') (h : d < d') {Q : Ordinal.{u} → Prop}
    (hQ : Dt N d 1 fun v => Q (v 0).1) : ∃ b < d', T N b = {x | x < d ∧ Q x} := by
  obtain ⟨m, χ, p, e⟩ := hQ
  obtain ⟨b, -, hb, k⟩ := next_level hd hd' h χ p (N := N)
  refine ⟨b, hb, k.trans ?_⟩
  have w (x : Iio d) : (Fin.append p fun _ : Fin 1 => x) = (Fin.snoc p x : Fin (m+1) → Iio d) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact Fin.append_right p _ (0 : Fin 1)
    · rw [Fin.snoc_castSucc]; exact Fin.append_left p _ i
  ext x
  refine ⟨fun ⟨hx, s⟩ => ⟨hx, (e fun _ => ⟨x, hx⟩).mpr ?_⟩, fun ⟨hx, s⟩ => ⟨hx, ?_⟩⟩
  · rw [w]; exact s
  · have s := (e fun _ => ⟨x, hx⟩).mp s
    rw [w] at s; exact s

end Level
end LogicUnity.CrossRepo.MainCoitPart
