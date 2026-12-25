import LogicUnity.CrossRepo.RoadWeakBaseFiniteTerms

/-!
# WEAK BASE: Peano arithmetic as a set of sentences, and what RCA₀ derives about numbers

* **`PAx`**: the eight basic axioms, and induction for every formula without set variables; all are sentences without set variables (`ar_pax`).
* `Num P`: the relations on the numbers of a structure that are given by such formulas with parameters. `exm 𝔐`: the same numbers, with the sets {x | P x}, P in `Num`.
* **`exm_rca`**, `exm_aca`: if 𝔐 is a model of `PAx`, then `exm 𝔐` is a model of RCA₀, and of ACA₀.
* **`cons_rca`**, `cons_aca`: what RCA₀ (ACA₀) derives and has no set variable, is derivable from `PAx`. `pax_nat`: ℕ is a model of `PAx`.
* **`ftc_pa_pax`**, `ftm_pa_pax`, `ftc_pat_pax`: **from `PAx` alone** it is derivable that the finite form for terms excludes a derivation of ⊥ in the usual Peano arithmetic (on codes).

Not claimed: that `PAx` does not derive `ftcSent`. That needs Gödel's second theorem for `PAx`, which is not here; nor is the comparison of `PAx` with the coded system.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar ar_sub patArSent)

set_option autoImplicit false

/-- **Peano arithmetic**: the basic axioms, and induction for every formula without set variables; its other variables are parameters. -/
def PAx : Set Sentence := basic ∪ {χ | ∃ m, ∃ φ : Fml Tm (m+1) 0, Ar φ = true ∧ χ = indAx φ}

/-! ### Formulas without set variables -/

theorem ar_and {n k : ℕ} {φ ψ : Fml Tm n k} : Ar (φ ⋏ ψ) = true ↔ Ar φ = true ∧ Ar ψ = true := Bool.and_eq_true_iff
theorem ar_clN : ∀ {n k : ℕ} (φ : Fml Tm n k), Ar φ.clN = Ar φ
  | 0, _, _ => rfl
  | _+1, _, φ => ar_clN φ.all
/-- The axioms of `PAx` have no set variables. -/
theorem ar_pax : ∀ χ ∈ PAx, Ar χ = true := by
  rintro χ (h | ⟨m, φ, h, rfl⟩)
  · simp only [basic, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change Ar (Fml.clN _) = true
    rw [ar_clN]
    simp only [Fml.imp, Ar, Fml.at, Fml.next, ar_sub, h, Bool.and_self]

/-- The structure with the same numbers and other sets. -/
def wth (𝔐 : Model.{u}) (S : Set (Set 𝔐.N)) : Model.{u} := { N := 𝔐.N, sets := S }

theorem val_wth {𝔐 : Model.{u}} {S : Set (Set 𝔐.N)} {n : ℕ} (v : Fin n → 𝔐.N) (t : Tm n) : t.val (𝔐 := wth 𝔐 S) v = t.val (𝔐 := 𝔐) v := by
  induction t with
  | var | zero | one => rfl
  | add _ _ a b => exact congrArg₂ (fun x y : 𝔐.N => x + y) a b
  | mul _ _ a b => exact congrArg₂ (fun x y : 𝔐.N => x * y) a b
/-- **A formula without set variables says the same whatever the sets are.** -/
theorem sat_wth {𝔐 : Model.{u}} {S : Set (Set 𝔐.N)} {n k : ℕ} (φ : Fml Tm n k) (h : Ar φ = true) :
    ∀ (v : Fin n → 𝔐.N) (V : Fin k → (wth 𝔐 S).sets) (W : Fin k → 𝔐.sets), Sat (𝔐 := wth 𝔐 S) φ v V ↔ Sat (𝔐 := 𝔐) φ v W := by
  induction φ with
  | eq s t => exact fun v _ _ => iff_of_eq (congrArg₂ (fun x y : 𝔐.N => x = y) (val_wth v s) (val_wth v t))
  | lt s t => exact fun v _ _ => iff_of_eq (congrArg₂ (fun x y : 𝔐.N => x < y) (val_wth v s) (val_wth v t))
  | mem => exact absurd h Bool.false_ne_true
  | not _ a => exact fun v V W => not_congr (a h v V W)
  | and _ _ a b => exact fun v V W => and_congr (a (ar_and.mp h).1 v V W) (b (ar_and.mp h).2 v V W)
  | all _ a => exact fun v V W => forall_congr' fun x => a h _ V W
  | allS => exact absurd h Bool.false_ne_true
theorem tru_wth {𝔐 : Model.{u}} {S : Set (Set 𝔐.N)} {φ : Sentence} (h : Ar φ = true) : Tru (wth 𝔐 S) φ ↔ Tru 𝔐 φ := sat_wth (S := S) φ h nil nil nil

/-! ### The relations given by such formulas -/

/-- The relations given by formulas without set variables, with parameters for numbers. -/
inductive Num (𝔐 : Model.{u}) : {n : ℕ} → ((Fin n → 𝔐.N) → Prop) → Prop
  | eq {n} {s t : (Fin n → 𝔐.N) → 𝔐.N} : TermFn 𝔐 s → TermFn 𝔐 t → Num 𝔐 fun v => s v = t v
  | lt {n} {s t : (Fin n → 𝔐.N) → 𝔐.N} : TermFn 𝔐 s → TermFn 𝔐 t → Num 𝔐 fun v => s v < t v
  | not {n} {P : (Fin n → 𝔐.N) → Prop} : Num 𝔐 P → Num 𝔐 fun v => ¬ P v
  | and {n} {P Q : (Fin n → 𝔐.N) → Prop} : Num 𝔐 P → Num 𝔐 Q → Num 𝔐 fun v => P v ∧ Q v
  | all {n} {P : (Fin (n+1) → 𝔐.N) → Prop} : Num 𝔐 P → Num 𝔐 fun v => ∀ x, P (Fin.cons x v)

variable {𝔐 : Model.{u}} {n : ℕ}

theorem Num.of_iff {P Q : (Fin n → 𝔐.N) → Prop} (h : Num 𝔐 P) (k : ∀ v, Q v ↔ P v) : Num 𝔐 Q := (funext fun v => propext (k v) : Q = P) ▸ h
theorem Num.subst {P : (Fin n → 𝔐.N) → Prop} (k : Num 𝔐 P) : ∀ {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N}, (∀ i, TermFn 𝔐 (σ i)) → Num 𝔐 fun v => P fun i => σ i v := by
  induction k with
  | eq a b => exact fun h => .eq (a.subst h) (b.subst h)
  | lt a b => exact fun h => .lt (a.subst h) (b.subst h)
  | not _ a => exact fun h => .not (a h)
  | and _ _ a b => exact fun h => .and (a h) (b h)
  | @all n P _ b =>
    intro m σ h
    have := b (σ := fun i (w : Fin (m+1) → 𝔐.N) => (Fin.cons (w 0) (fun j => σ j fun l => w l.succ) : Fin (n+1) → 𝔐.N) i)
      (fun i => by refine Fin.cases ?_ (fun j => ?_) i; exacts [.var 0, (h j).subst fun l => .var l.succ])
    exact this.all.of_iff fun _ => Iff.rfl

/-- **Each such relation is given by a formula and values for its other variables.** -/
theorem Num.fml {P : (Fin n → 𝔐.N) → Prop} (h : Num 𝔐 P) :
    ∃ m, ∃ φ : Fml Tm m 0, Ar φ = true ∧ ∃ σ : Fin m → Fin n ⊕ 𝔐.N, ∀ v, P v ↔ Sat φ (val σ v) nil := by
  have join {n m m' : ℕ} (σ : Fin m → Fin n ⊕ 𝔐.N) (σ' : Fin m' → Fin n ⊕ 𝔐.N) (v : Fin n → 𝔐.N) :
      (fun i => ((Tm.var (i.castAdd m') : Tm (m + m'))).val (val (Fin.append σ σ') v)) = val σ v ∧ (fun i => ((Tm.var (i.natAdd m) : Tm (m + m'))).val (val (Fin.append σ σ') v)) = val σ' v :=
    ⟨funext fun i => by simp [val, Tm.val], funext fun i => by simp [val, Tm.val]⟩
  induction h with
  | eq a b =>
    obtain ⟨m, a, σ, ha⟩ := isTm a; obtain ⟨m', b, σ', hb⟩ := isTm b
    refine ⟨m + m', .eq (a.sub fun i => .var (i.castAdd m')) (b.sub fun i => .var (i.natAdd m)), rfl, Fin.append σ σ', fun v => ?_⟩
    refine (iff_of_eq (congrArg₂ _ (ha v) (hb v))).trans (iff_of_eq (congrArg₂ _ ?_ ?_))
    exacts [((Tm.val_sub _ _ a).trans (congrArg (fun w => a.val w) (join σ σ' v).1)).symm, ((Tm.val_sub _ _ b).trans (congrArg (fun w => b.val w) (join σ σ' v).2)).symm]
  | lt a b =>
    obtain ⟨m, a, σ, ha⟩ := isTm a; obtain ⟨m', b, σ', hb⟩ := isTm b
    refine ⟨m + m', .lt (a.sub fun i => .var (i.castAdd m')) (b.sub fun i => .var (i.natAdd m)), rfl, Fin.append σ σ', fun v => ?_⟩
    refine (iff_of_eq (congrArg₂ _ (ha v) (hb v))).trans (iff_of_eq (congrArg₂ _ ?_ ?_))
    exacts [((Tm.val_sub _ _ a).trans (congrArg (fun w => a.val w) (join σ σ' v).1)).symm, ((Tm.val_sub _ _ b).trans (congrArg (fun w => b.val w) (join σ σ' v).2)).symm]
  | not _ a => obtain ⟨m, φ, h, σ, e⟩ := a; exact ⟨m, ∼φ, h, σ, fun v => not_congr (e v)⟩
  | and _ _ a b =>
    obtain ⟨m, φ, h, σ, e⟩ := a; obtain ⟨m', φ', h', σ', e'⟩ := b
    refine ⟨m + m', (φ.sub (fun i => .var (i.castAdd m')) id) ⋏ (φ'.sub (fun i => .var (i.natAdd m)) id), ar_and.mpr ⟨(ar_sub _ _ _).trans h, (ar_sub _ _ _).trans h'⟩, Fin.append σ σ', fun v => ?_⟩
    refine and_congr ((e v).trans ?_) ((e' v).trans ?_)
    · refine .trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm; rw [(join σ σ' v).1]; rfl
    · refine .trans (iff_of_eq ?_) (sat_sub φ' _ _ _ _).symm; rw [(join σ σ' v).2]; rfl
  | @all n _ _ b =>
    obtain ⟨m, φ, h, σ, e⟩ := b
    let ρ : Fin m → Tm (m + 1) := fun i => Sum.elim (Fin.cases v0 fun _ => .var i.succ) (fun _ => .var i.succ) (σ i)
    let σ' : Fin m → Fin n ⊕ 𝔐.N := fun i => Sum.elim (Fin.cases (.inr 0) fun j => .inl j) .inr (σ i)
    refine ⟨m, (φ.sub ρ id).all, (ar_sub _ _ _).trans h, σ', fun v => ?_⟩
    refine forall_congr' fun x => (e _).trans (.trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm)
    congr 1; funext i
    simp only [ρ, val]
    rcases q : σ i with j | c
    · induction j using Fin.cases with
      | zero => rfl
      | succ j => simp [Tm.val, val, σ', q]
    · simp [Tm.val, val, σ', q]

/-- **In a model of `PAx` induction holds for these relations.** -/
theorem Num.ind (M : Mod 𝔐 PAx) {P : 𝔐.N → Prop} (h : Num 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (z : P 0) (s : ∀ x, P x → P (x + 1)) (x : 𝔐.N) : P x := by
  obtain ⟨m, φ, a, σ, e⟩ := h.fml
  let ρ : Fin m → Tm (m + 1) := fun i => Sum.elim (fun _ => v0) (fun _ => .var i.succ) (σ i)
  let p : Fin m → 𝔐.N := fun i => Sum.elim (fun _ => 0) id (σ i)
  have q (x : 𝔐.N) : P x ↔ Sat (φ.sub ρ id) (cns x p) nil := by
    refine (e fun _ => x).trans (.trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm)
    congr 1; funext i
    simp only [ρ, val]
    rcases q : σ i with j | c
    · rfl
    · simp [Tm.val, p, q]
  obtain rfl : P = fun x => Sat (φ.sub ρ id) (cns x p) nil := funext fun x => propext (q x)
  exact (tru_ind _).mp (M _ (.inr ⟨m, _, (ar_sub _ _ _).trans a, rfl⟩)) nil p z s x

/-! ### The model of RCA₀ over a model of `PAx` -/

/-- **The same numbers, and as sets those given by formulas without set variables, with parameters.** -/
def exm (𝔐 : Model.{u}) : Model.{u} := wth 𝔐 {X | Num 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ X}

theorem termFn_exm {f : (Fin n → (exm 𝔐).N) → (exm 𝔐).N} (h : TermFn (exm 𝔐) f) : TermFn 𝔐 f := by
  induction h with
  | var i => exact .var i
  | const a => exact TermFn.const (𝔐 := 𝔐) a
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
theorem num_of_sig0 {P : (Fin n → (exm 𝔐).N) → Prop} (h : Sig0 (exm 𝔐) P) : Num 𝔐 P := by
  induction h with
  | eq a b => exact .eq (termFn_exm a) (termFn_exm b)
  | lt a b => exact .lt (termFn_exm a) (termFn_exm b)
  | @mem _ t X hX a => exact Num.subst (P := fun v : Fin 1 → 𝔐.N => v 0 ∈ X) hX (σ := fun _ => t) fun _ => termFn_exm a
  | not _ a => exact .not a
  | and _ _ a b => exact .and a b
  | @ball n t P a _ b =>
    have l : Num 𝔐 fun w : Fin (n+1) → 𝔐.N => w 0 < t fun i => w i.succ := .lt (.var 0) ((termFn_exm a).subst fun i => .var i.succ)
    exact (l.and b.not).not.all.of_iff fun v => forall_congr' fun x => by
      change (x < t v → _) ↔ ¬ (x < t v ∧ ¬ _); tauto
theorem num_of_sig1 {P : (Fin n → (exm 𝔐).N) → Prop} (h : Sig1 (exm 𝔐) P) : Num 𝔐 P := by
  obtain ⟨θ, s, e⟩ := h
  exact (num_of_sig0 s).not.all.not.of_iff fun v => (e v).trans (by push Not; rfl)

/-- **Over a model of `PAx` stands a model of RCA₀ with the same numbers.** -/
theorem exm_rca (M : Mod 𝔐 PAx) : RCA0 (exm 𝔐) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := basic_iff.mp fun φ h => M φ (.inl h)
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, fun P h => (num_of_sig1 h).ind M, fun P h _ => num_of_sig1 h⟩
/-- It has all arithmetical sets. -/
theorem exm_sca : SigmaCA (exm 𝔐) := fun _ h => num_of_sig1 h
theorem exm_aca (M : Mod 𝔐 PAx) : Mod (exm 𝔐) ACA := aca_iff.mpr ⟨exm_rca M, exm_sca⟩

/-- **What RCA₀ derives and has no set variable, is derivable from `PAx`.** -/
theorem cons_rca {φ : Sentence} (h : Prv RCA φ) (a : Ar φ = true) : Prv PAx φ := prv_iff.{0}.mpr fun _ M => (tru_wth a).mp (h.sound _ (rca_iff.mpr (exm_rca M)))
/-- **The same for ACA₀.** -/
theorem cons_aca {φ : Sentence} (h : Prv ACA φ) (a : Ar φ = true) : Prv PAx φ := prv_iff.{0}.mpr fun _ M => (tru_wth a).mp (h.sound _ (exm_aca M))
/-- ℕ is a model of `PAx`. -/
theorem pax_nat : Mod standard PAx := by
  rintro χ (h | ⟨m, φ, -, rfl⟩)
  · exact rca_iff.mpr inferInstance χ (.inl (.inl h))
  · exact (tru_ind φ).mpr fun V p z s x => Nat.rec (motive := fun x => Sat (𝔐 := standard) φ (cns x p) V) z s x

/-! ### The finite form for terms -/

/-- **From `PAx` alone: the finite form for terms over c and f excludes a derivation of ⊥ in the usual Peano arithmetic.** -/
theorem ftc_pa_pax : Prv PAx (Ftm.ftcSent ⟹ Fnf.paArSent) := cons_rca Ftm.ftc_pa_prv Ftm.ar_imp.2.1
theorem ftc_pat_pax : Prv PAx (Ftm.ftcSent ⟹ patArSent) := cons_rca Ftm.ftc_pat_prv Ftm.ar_imp.2.2
theorem ftm_pa_pax : Prv PAx (Ftm.ftmSent ⟹ Fnf.paArSent) := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mpr fun h => sat_imp.mp (ftc_pa_pax.sound 𝔐 M) (sat_imp.mp ((cons_rca Ftm.ftm_ftc_prv Ftm.ar_imp.1).sound 𝔐 M) h)
/-- **So it is enough that `PAx` does not derive `paArSent`**, or `patArSent`. -/
theorem unprov_of (h : ¬ Prv PAx Fnf.paArSent ∨ ¬ Prv PAx patArSent) : ¬ Prv PAx Ftm.ftcSent ∧ ¬ Prv PAx Ftm.ftmSent := by
  have mp {φ ψ : Sentence} (i : Prv PAx (φ ⟹ ψ)) (p : Prv PAx φ) : Prv PAx ψ := prv_iff.{0}.mpr fun 𝔐 M => sat_imp.mp (i.sound 𝔐 M) (p.sound 𝔐 M)
  have c : ¬ Prv PAx Ftm.ftcSent := fun p => h.elim (fun h => h (mp ftc_pa_pax p)) fun h => h (mp ftc_pat_pax p)
  exact ⟨c, fun p => c (mp (cons_rca Ftm.ftm_ftc_prv Ftm.ar_imp.1) p)⟩
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.unprov_of
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.cons_aca
