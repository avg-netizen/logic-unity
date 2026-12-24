import LogicUnity.CrossRepo.RoadWeakBaseKpiNat
/-!
Second reading of kruskal-above. The scheme of Π¹₁-CA₀ written again without looking at `Arith`, `compAx`, `allS`:
relations between numbers and one set X of the model, made from equations, order, membership in a set of the model, membership in X, not, and, for all numbers.
-/
universe u
namespace LogicUnity.CrossRepo.WeakBase.KpiRead
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Kpi RCA0
set_option autoImplicit false

/-- arithmetical conditions on numbers v and one set X, with numbers and sets of the model as parameters -/
inductive Ar1 (𝔐 : Model.{u}) : {n : ℕ} → ((Fin n → 𝔐.N) → 𝔐.sets → Prop) → Prop
  | eq {n} {s t : (Fin n → 𝔐.N) → 𝔐.N} : TermFn 𝔐 s → TermFn 𝔐 t → Ar1 𝔐 fun v _ => s v = t v
  | lt {n} {s t : (Fin n → 𝔐.N) → 𝔐.N} : TermFn 𝔐 s → TermFn 𝔐 t → Ar1 𝔐 fun v _ => s v < t v
  | par {n} {t : (Fin n → 𝔐.N) → 𝔐.N} (A : 𝔐.sets) : TermFn 𝔐 t → Ar1 𝔐 fun v _ => t v ∈ A.1
  | memX {n} {t : (Fin n → 𝔐.N) → 𝔐.N} : TermFn 𝔐 t → Ar1 𝔐 fun v X => t v ∈ X.1
  | not {n} {P : (Fin n → 𝔐.N) → 𝔐.sets → Prop} : Ar1 𝔐 P → Ar1 𝔐 fun v X => ¬ P v X
  | and {n} {P Q : (Fin n → 𝔐.N) → 𝔐.sets → Prop} : Ar1 𝔐 P → Ar1 𝔐 Q → Ar1 𝔐 fun v X => P v X ∧ Q v X
  | all {n} {P : (Fin (n+1) → 𝔐.N) → 𝔐.sets → Prop} : Ar1 𝔐 P → Ar1 𝔐 fun v X => ∀ x, P (Fin.cons x v) X

/-- the scheme in my words: {a : for all sets X of the model, P(a, X)} is a set of the model -/
def MyPi (𝔐 : Model.{u}) : Prop := ∀ P : 𝔐.N → 𝔐.sets → Prop, Ar1 𝔐 (fun (v : Fin 1 → 𝔐.N) X => P (v 0) X) → ∃ Y : 𝔐.sets, ∀ a, a ∈ Y.1 ↔ ∀ X, P a X

variable {𝔐 : Model.{u}}

theorem of_arith {l n : ℕ} {φ : Fml Tm n l} (h : Arith φ) : ∀ {m : ℕ} (σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N), (∀ i, TermFn 𝔐 (σ i)) → ∀ W : 𝔐.sets → Fin l → 𝔐.sets,
    (∀ i, (∀ X, W X i = X) ∨ ∃ A, ∀ X, W X i = A) → Ar1 𝔐 fun v X => Sat φ (fun i => σ i v) (W X) := by
  induction h with
  | eq s t => exact fun σ hσ W _ => .eq ((termFn s).subst hσ) ((termFn t).subst hσ)
  | lt s t => exact fun σ hσ W _ => .lt ((termFn s).subst hσ) ((termFn t).subst hσ)
  | mem t i =>
    intro m σ hσ W hW
    have c := (termFn (𝔐 := 𝔐) t).subst hσ
    rcases hW i with e | ⟨A, e⟩
    · simpa only [Sat, e] using Ar1.memX c
    · simpa only [Sat, e] using Ar1.par A c
  | not _ a => exact fun σ hσ W hW => .not (a σ hσ W hW)
  | and _ _ a b => exact fun σ hσ W hW => .and (a σ hσ W hW) (b σ hσ W hW)
  | all _ a =>
    intro m σ hσ W hW
    have w := a (m := m+1) (fun i v => (cns (v 0) (fun i => σ i fun j => v j.succ) : Fin (_+1) → 𝔐.N) i)
      (fun i => Fin.cases (motive := fun i => TermFn 𝔐 fun v : Fin (m+1) → 𝔐.N => (cns (v 0) (fun i => σ i fun j => v j.succ) : Fin (_+1) → 𝔐.N) i) (.var 0) (fun i => (hσ i).subst (σ := fun j v => v j.succ) fun j => .var j.succ) i) W hW
    exact Ar1.all w

def ap3 {k k' : ℕ} : Fin (k+1) → Fin (k+k'+1) := Fin.cons 0 fun i => (i.castAdd k').succ
def ap4 {k k' : ℕ} : Fin (k'+1) → Fin (k+k'+1) := Fin.cons 0 fun i => (i.natAdd k).succ

theorem to_arith {n : ℕ} {P : (Fin n → 𝔐.N) → 𝔐.sets → Prop} (h : Ar1 𝔐 P) :
    ∃ m k, ∃ θ : Fml Tm m (k+1), Arith θ ∧ ∃ (σ : Fin m → Fin n ⊕ 𝔐.N) (V : Fin k → 𝔐.sets), ∀ v X, P v X ↔ Sat θ (val σ v) (cns X V) := by
  have join {n m m' : ℕ} (σ : Fin m → Fin n ⊕ 𝔐.N) (σ' : Fin m' → Fin n ⊕ 𝔐.N) (v : Fin n → 𝔐.N) :
      (fun i => ((Tm.var (i.castAdd m') : Tm (m + m'))).val (val (Fin.append σ σ') v)) = val σ v ∧ (fun i => ((Tm.var (i.natAdd m) : Tm (m + m'))).val (val (Fin.append σ σ') v)) = val σ' v :=
    ⟨funext fun i => by simp [val, Tm.val], funext fun i => by simp [val, Tm.val]⟩
  induction h with
  | eq a b =>
    obtain ⟨m, a, σ, ha⟩ := isTm a; obtain ⟨m', b, σ', hb⟩ := isTm b
    refine ⟨m + m', 0, _, .eq (a.sub fun i => .var (i.castAdd m')) (b.sub fun i => .var (i.natAdd m)), Fin.append σ σ', nil, fun v _ => ?_⟩
    refine (iff_of_eq (congrArg₂ _ (ha v) (hb v))).trans (iff_of_eq (congrArg₂ _ ?_ ?_))
    exacts [((Tm.val_sub _ _ a).trans (congrArg (fun w => a.val w) (join σ σ' v).1)).symm, ((Tm.val_sub _ _ b).trans (congrArg (fun w => b.val w) (join σ σ' v).2)).symm]
  | lt a b =>
    obtain ⟨m, a, σ, ha⟩ := isTm a; obtain ⟨m', b, σ', hb⟩ := isTm b
    refine ⟨m + m', 0, _, .lt (a.sub fun i => .var (i.castAdd m')) (b.sub fun i => .var (i.natAdd m)), Fin.append σ σ', nil, fun v _ => ?_⟩
    refine (iff_of_eq (congrArg₂ _ (ha v) (hb v))).trans (iff_of_eq (congrArg₂ _ ?_ ?_))
    exacts [((Tm.val_sub _ _ a).trans (congrArg (fun w => a.val w) (join σ σ' v).1)).symm, ((Tm.val_sub _ _ b).trans (congrArg (fun w => b.val w) (join σ σ' v).2)).symm]
  | par A a =>
    obtain ⟨m, a, σ, ha⟩ := isTm a
    exact ⟨m, 1, _, .mem a 1, σ, fun _ => A, fun v X => by change _ ∈ A.1 ↔ _ ∈ A.1; exact iff_of_eq (congrArg (· ∈ A.1) (ha v))⟩
  | memX a =>
    obtain ⟨m, a, σ, ha⟩ := isTm a
    exact ⟨m, 0, _, .mem a 0, σ, nil, fun v X => by change _ ∈ X.1 ↔ _ ∈ X.1; exact iff_of_eq (congrArg (· ∈ X.1) (ha v))⟩
  | not _ a => obtain ⟨m, k, φ, h, σ, V, e⟩ := a; exact ⟨m, k, _, h.not, σ, V, fun v X => not_congr (e v X)⟩
  | and _ _ a b =>
    obtain ⟨m, k, φ, h, σ, V, e⟩ := a; obtain ⟨m', k', φ', h', σ', V', e'⟩ := b
    refine ⟨m + m', k + k', _, (arith_sub h (fun i => .var (i.castAdd m')) ap3).and (arith_sub h' (fun i => .var (i.natAdd m)) ap4), Fin.append σ σ', Fin.append V V', fun v X => ?_⟩
    refine and_congr ((e v X).trans ?_) ((e' v X).trans ?_)
    · refine .trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm; rw [(join σ σ' v).1]; congr 1; funext i
      refine Fin.cases rfl (fun i => ?_) i; simp [ap3]
    · refine .trans (iff_of_eq ?_) (sat_sub φ' _ _ _ _).symm; rw [(join σ σ' v).2]; congr 1; funext i
      refine Fin.cases rfl (fun i => ?_) i; simp [ap4]
  | @all n _ _ b =>
    obtain ⟨m, k, φ, h, σ, V, e⟩ := b
    let ρ : Fin m → Tm (m + 1) := fun i => Sum.elim (Fin.cases v0 fun _ => .var i.succ) (fun _ => .var i.succ) (σ i)
    let σ' : Fin m → Fin n ⊕ 𝔐.N := fun i => Sum.elim (Fin.cases (.inr 0) fun j => .inl j) .inr (σ i)
    refine ⟨m, k, _, .all (arith_sub h ρ id), σ', V, fun v X => forall_congr' fun x => (e _ X).trans (.trans (iff_of_eq ?_) (sat_sub φ _ _ _ _).symm)⟩
    congr 1; funext i
    simp only [ρ, val]
    rcases q : σ i with j | c
    · induction j using Fin.cases with
      | zero => rfl
      | succ j => simp [Tm.val, σ', q, val]
    · simp [Tm.val, σ', q, val]

/-- **The scheme of the lane and mine are the same**, in every structure. -/
theorem same : PiCA 𝔐 ↔ MyPi 𝔐 := by
  constructor
  · intro A P h
    obtain ⟨m, k, θ, hθ, σ, V, e⟩ := to_arith h
    let ρ : Fin m → Tm (m+1) := fun i => Sum.elim (fun _ => v0) (fun _ => .var i.succ) (σ i)
    refine ⟨⟨_, A m k (θ.sub ρ id) (arith_sub hθ _ _) V fun i => Sum.elim (fun _ => 0) id (σ i)⟩, fun a => forall_congr' fun X => ((e (fun _ => a) X).trans (.trans (iff_of_eq ?_) (sat_sub θ _ _ _ _).symm)).symm⟩
    congr 1; funext i
    simp only [ρ, val]
    rcases q : σ i with j | c
    · rfl
    · simp [Tm.val, q]
  · intro A m k θ hθ V p
    obtain ⟨Y, h⟩ := A (fun a X => Sat θ (cns a p) (cns X V)) (by
      have := of_arith (𝔐 := 𝔐) hθ (m := 1) (fun i v => (cns (v 0) p : Fin (m+1) → 𝔐.N) i) (fun i => Fin.cases (.var 0) (fun i => .const _) i) (fun X => cns X V)
        fun i => Fin.cases (.inl fun _ => rfl) (fun i => .inr ⟨V i, fun _ => rfl⟩) i
      exact this)
    exact (Set.ext h : Y.1 = _) ▸ Y.2

/-- What is needed of a structure, all in my words, and what is got in it. P, Q arbitrary numbers of the structure. -/
example (R : RCA0 𝔐) (A : MyPi 𝔐) (P Q : 𝔐.N) (G : Set 𝔐.N) (g : IsFun G) (h : ∀ n, Tr P Q (g.val n)) : ∃ i j, i < j ∧ Emb (g.val i) (g.val j) := kt_pi (same.mpr A) P Q G g h
/-- what the axiom says, sets and numbers as parameters; the new set is not in θ -/
example {m k : ℕ} (θ : Fml Tm (m+1) (k+1)) : Tru 𝔐 (compAx θ.allS) ↔ ∀ (V : Fin k → 𝔐.sets) (p : Fin m → 𝔐.N), ∃ Y : 𝔐.sets, ∀ a, a ∈ Y.1 ↔ ∀ X, Sat θ (cns a p) (cns X V) :=
  (tru_comp _).trans (forall_congr' fun V => forall_congr' fun p => ⟨fun h => ⟨⟨_, h⟩, fun _ => Iff.rfl⟩, fun ⟨Y, h⟩ => (Set.ext h : Y.1 = _) ▸ Y.2⟩)
/-- the finite form with k + i rows, in each model: numbers of the model everywhere -/
example (𝔐 : Model.{0}) (m : Mod 𝔐 PI1) [RCA0 𝔐] (k : 𝔐.N) : ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j) :=
  (Fnl.tru_flmArSent 𝔐).mp (prv_iff.{0}.mp pi1_flm 𝔐 m) k

/-! ### The textbook form: the eight basic axioms, induction for sets only, and the scheme -/

theorem of_sig0 {n : ℕ} {P : (Fin n → 𝔐.N) → Prop} (h : Sig0 𝔐 P) : Ar1 𝔐 fun v _ => P v := by
  induction h with
  | eq a b => exact .eq a b
  | lt a b => exact .lt a b
  | mem hX a => exact .par ⟨_, hX⟩ a
  | not _ a => exact .not a
  | and _ _ a b => exact .and a b
  | @ball n t P ht _ a =>
    have e : (fun (v : Fin n → 𝔐.N) (_ : 𝔐.sets) => ∀ x, x < t v → P (Fin.cons x v)) = fun v _ => ∀ x, ¬ ((Fin.cons x v : Fin (n+1) → 𝔐.N) 0 < t (fun i => (Fin.cons x v : Fin (n+1) → 𝔐.N) i.succ) ∧ ¬ P (Fin.cons x v)) := by
      funext v _; refine propext (forall_congr' fun x => ?_); simp only [Fin.cons_zero, Fin.cons_succ, not_and, not_not]
    rw [e]
    exact .all (.not (.and (.lt (.var 0) (ht.subst (σ := fun i v => v i.succ) fun i => .var i.succ)) (.not a)))

/-- Basic axioms, induction for the sets of the structure, and the scheme give RCA₀ (so `PI1` is the usual system, with restricted induction). -/
theorem textbook (b : Mod 𝔐 basic) (ind : ∀ X : 𝔐.sets, 0 ∈ X.1 → (∀ x, x ∈ X.1 → x + 1 ∈ X.1) → ∀ x, x ∈ X.1) (A : MyPi 𝔐) : Mod 𝔐 PI1 := by
  have set1 (P : 𝔐.N → Prop) (h : Sig1 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) : ∃ Y : 𝔐.sets, ∀ a, a ∈ Y.1 ↔ P a := by
    obtain ⟨θ, hθ, e⟩ := h
    have q (a : 𝔐.N) : P a ↔ ¬ ∀ x, ¬ θ (Fin.cons x fun _ => a) := (e fun _ => a).trans (by simp only [not_forall, not_not])
    obtain ⟨Y, hY⟩ := A (fun a _ => P a) (by
      have := Ar1.not (Ar1.all (Ar1.not (of_sig0 hθ)))
      convert this using 3 with v X
      exact (e v).trans (by simp only [not_forall, not_not]))
    exact ⟨Y, fun a => (hY a).trans ⟨fun h => h Y, fun h _ => h⟩⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := basic_iff.mp b
  refine pi1_iff.mpr ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, fun P h z s x => ?_, fun P h _ => ?_⟩, same.mpr A⟩
  · obtain ⟨Y, hY⟩ := set1 P h
    exact (hY x).mp (ind Y ((hY 0).mpr z) (fun x k => (hY _).mpr (s x ((hY x).mp k))) x)
  · obtain ⟨Y, hY⟩ := set1 P h
    exact (Set.ext hY : Y.1 = _) ▸ Y.2
/-- and back -/
theorem textbook' (h : Mod 𝔐 PI1) : Mod 𝔐 basic ∧ (∀ X : 𝔐.sets, 0 ∈ X.1 → (∀ x, x ∈ X.1 → x + 1 ∈ X.1) → ∀ x, x ∈ X.1) ∧ MyPi 𝔐 := by
  obtain ⟨R, A⟩ := pi1_iff.mp h
  exact ⟨fun φ k => h φ (.inl (.inl (.inl k))), fun X z s x => RCA0.induction (fun x => x ∈ X.1) (Sig0.sig1 (.mem X.2 (.var 0))) z s x, same.mp A⟩

#print axioms textbook
#print axioms textbook'
#check @sb_RR
#check @rcg_cap
#check @cov_flm_aca
#check @pi1_ffm
#print axioms same
#print axioms pi1_kt
#print axioms pi1_flm

end LogicUnity.CrossRepo.WeakBase.KpiRead
