import LogicUnity.CrossRepo.RoadWeakBasePitSen
import LogicUnity.CrossRepo.RoadWeakBaseFnlStd
/-! Second reading of `RoadWeakBasePit*`. The type `Q` of bounded formulas and its truth `Q.holds` are written here, over any structure with 0, 1, +, ·, <; nothing of the library is used in them. -/
set_option autoImplicit false
namespace AudPit
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Fnf.Pit RCA0

/-! ## 1. Bounded formulas of number theory, own definition -/
inductive T (n : ℕ) : Type
  | x (i : Fin n) | zero | one | plus (s t : T n) | times (s t : T n)
def T.val {M : Type} [Zero M] [One M] [Add M] [Mul M] {n : ℕ} (v : Fin n → M) : T n → M
  | x i => v i | zero => 0 | one => 1 | plus s t => s.val v + t.val v | times s t => s.val v * t.val v
/-- No clause for sets and none for an unbounded quantifier. The bound t of `allBelow` has no access to the new variable. -/
inductive Q : ℕ → Type
  | eq {n : ℕ} (s t : T n) : Q n
  | lt {n : ℕ} (s t : T n) : Q n
  | not {n : ℕ} (φ : Q n) : Q n
  | and {n : ℕ} (φ ψ : Q n) : Q n
  | allBelow {n : ℕ} (t : T n) (φ : Q (n+1)) : Q n
def Q.holds {M : Type} [Zero M] [One M] [Add M] [Mul M] [LT M] : {n : ℕ} → Q n → (Fin n → M) → Prop
  | _, .eq s t, v => s.val v = t.val v
  | _, .lt s t, v => s.val v < t.val v
  | _, .not φ, v => ¬ φ.holds v
  | _, .and φ ψ, v => φ.holds v ∧ ψ.holds v
  | _, .allBelow t φ, v => ∀ a, a < t.val v → φ.holds (Fin.cons a v : Fin _ → M)

def ofTm {n : ℕ} : Syn.Tm n → T n
  | .var i => .x i | .zero => .zero | .one => .one | .add s t => .plus (ofTm s) (ofTm t) | .mul s t => .times (ofTm s) (ofTm t)
theorem ofTm_val {𝔐 : Model.{0}} {n : ℕ} (v : Fin n → 𝔐.N) (t : Syn.Tm n) : (ofTm t).val v = Syn.ev t v := by
  change _ = t.val v
  induction t with
  | var | zero | one => rfl
  | add _ _ a b => simp only [ofTm, T.val, Syn.Tm.val, a, b]
  | mul _ _ a b => simp only [ofTm, T.val, Syn.Tm.val, a, b]
/-- **`Bdd` without free set variables gives a formula of `Q` with the same truth in every structure.** -/
theorem ofBdd {n k : ℕ} {θ : Syn.Fml Syn.Tm n k} (h : Syn.Bdd θ) : k = 0 → ∃ q : Q n, ∀ (𝔐 : Model.{0}) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets), q.holds v ↔ Syn.Sat θ v V := by
  induction h with
  | eq s t => exact fun _ => ⟨.eq (ofTm s) (ofTm t), fun 𝔐 v V => by simp only [Q.holds, ofTm_val]; rfl⟩
  | lt s t => exact fun _ => ⟨.lt (ofTm s) (ofTm t), fun 𝔐 v V => by simp only [Q.holds, ofTm_val]; rfl⟩
  | mem t X => rintro rfl; exact X.elim0
  | not _ ih => exact fun e => let ⟨q, h⟩ := ih e; ⟨.not q, fun 𝔐 v V => not_congr (h 𝔐 v V)⟩
  | and _ _ ih ih' => exact fun e => let ⟨q, h⟩ := ih e; let ⟨q', h'⟩ := ih' e; ⟨.and q q', fun 𝔐 v V => and_congr (h 𝔐 v V) (h' 𝔐 v V)⟩
  | ball t _ ih => exact fun e => let ⟨q, h⟩ := ih e; ⟨.allBelow (ofTm t) q, fun 𝔐 v V => by
      rw [Syn.sat_ball]; simp only [Q.holds, ofTm_val]; exact forall_congr' fun a => imp_congr Iff.rfl (h 𝔐 _ V)⟩

/-! ## 2. The finite form, written out, and its form ∀k ∃w -/

/-- "Each sequence s of n tapes with at most b(i) rows has a good pair": s is any number of the model, with no bound on it. -/
def D {𝔐 : Model.{0}} [RCA0 𝔐] (b : 𝔐.N → 𝔐.N) (n : 𝔐.N) : Prop := ∀ s : 𝔐.N, (∀ i, i < n → Ls (ent s i) ∧ prs (ent s i) ≠ 0 ∧ leng (ent s i) ≤ b i) →
  ∃ i j, i < j ∧ j < n ∧ (prs (ent s i) ≠ 0 ∧ prs (ent s j) ≠ 0 ∧ Emb (sh (srcT (ent s i))) (sh (srcT (ent s j))))
def two {α : Type} (a b : α) : Fin 2 → α := Fin.cons a fun _ => b
def tri {α : Type} (a b c : α) : Fin 3 → α := Fin.cons a (Fin.cons b fun _ => c)

/-- **Main theorem in my words, for k + i.** One bounded formula q(w,k) for all models of RCA₀, and a bounded formula for D and one for ¬D. -/
theorem main_lin : ∃ (q : Q 2) (p p' : Q 3), ∀ (𝔐 : Model.{0}) [RCA0 𝔐],
    ((∀ k : 𝔐.N, ∃ w, q.holds (two w k)) ↔ ∀ k : 𝔐.N, ∃ n, D (fun i => k + i) n) ∧
    (∀ k : 𝔐.N, (∃ w, q.holds (two w k)) ↔ ∃ n, D (fun i => k + i) n) ∧
    (∀ k n : 𝔐.N, D (fun i => k + i) n ↔ ∃ x, p.holds (tri x n k)) ∧ ∀ k n : 𝔐.N, ¬ D (fun i => k + i) n ↔ ∃ x, p'.holds (tri x n k) := by
  obtain ⟨q, hq⟩ := ofBdd flmSg.b rfl
  obtain ⟨p, hp⟩ := ofBdd flmDec.pos.b rfl
  obtain ⟨p', hp'⟩ := ofBdd flmDec.neg.b rfl
  refine ⟨q, p, p', fun 𝔐 _ => ?_⟩
  have g (k n : 𝔐.N) : D (fun i => k + i) n ↔ Good (fun i => k + i) (k + n) n := good_iff (lin_top k n)
  have a (k : 𝔐.N) : (∃ w, q.holds (two w k)) ↔ ∃ n, D (fun i => k + i) n := by
    simp only [g]; exact (exists_congr fun w => hq 𝔐 _ Syn.nil).trans (flmSg.sat 𝔐 (fun _ => k) Syn.nil).symm
  refine ⟨forall_congr' a, a, fun k n => ?_, fun k n => ?_⟩
  · rw [g]; exact (flmDec.pos.sat 𝔐 (two n k) Syn.nil).trans (exists_congr fun x => (hp 𝔐 _ Syn.nil).symm)
  · rw [g]; exact (flmDec.neg.sat 𝔐 (two n k) Syn.nil).trans (exists_congr fun x => (hp' 𝔐 _ Syn.nil).symm)

/-- **The same for 2^(k^(i+1)).** -/
theorem main_exp : ∃ (q : Q 2) (p p' : Q 3), ∀ (𝔐 : Model.{0}) [RCA0 𝔐],
    (∀ k : 𝔐.N, (∃ w, q.holds (two w k)) ↔ ∃ n, D (fun i => Fnf.pw (1+1) (Fnf.pw k (i+1))) n) ∧
    (∀ k n : 𝔐.N, D (fun i => Fnf.pw (1+1) (Fnf.pw k (i+1))) n ↔ ∃ x, p.holds (tri x n k)) ∧ ∀ k n : 𝔐.N, ¬ D (fun i => Fnf.pw (1+1) (Fnf.pw k (i+1))) n ↔ ∃ x, p'.holds (tri x n k) := by
  obtain ⟨q, hq⟩ := ofBdd ffmSg.b rfl
  obtain ⟨p, hp⟩ := ofBdd ffmDec.pos.b rfl
  obtain ⟨p', hp'⟩ := ofBdd ffmDec.neg.b rfl
  refine ⟨q, p, p', fun 𝔐 _ => ?_⟩
  have g (k n : 𝔐.N) : D (fun i => Fnf.pw (1+1) (Fnf.pw k (i+1))) n ↔ Good (fun i => Fnf.pw (1+1) (Fnf.pw k (i+1))) (Fnf.pw (1+1) (Fnf.pw (k+1) n)) n := good_iff (exp_top k n)
  refine ⟨fun k => ?_, fun k n => ?_, fun k n => ?_⟩
  · simp only [g]; exact (exists_congr fun w => hq 𝔐 _ Syn.nil).trans (ffmSg.sat 𝔐 (fun _ => k) Syn.nil).symm
  · rw [g]; exact (ffmDec.pos.sat 𝔐 (two n k) Syn.nil).trans (exists_congr fun x => (hp 𝔐 _ Syn.nil).symm)
  · rw [g]; exact (ffmDec.neg.sat 𝔐 (two n k) Syn.nil).trans (exists_congr fun x => (hp' 𝔐 _ Syn.nil).symm)
/-- `pw` is the power: its values on ℕ and its two clauses in a model. -/
theorem pw_is {𝔐 : Model.{0}} [RCA0 𝔐] (M t : 𝔐.N) : Fnf.pw M 0 = 1 ∧ Fnf.pw M (t+1) = Fnf.pw M t * M := ⟨Fnf.pw_zero M, Fnf.pw_succ M t⟩

/-! ## 3. What w is -/
/-- **In the sentence, w is larger than some n with D(k,n)**, and each larger number does as well. -/
theorem w_is {𝔐 : Model.{0}} [RCA0 𝔐] (w k : 𝔐.N) (h : Syn.Sat flmSg.θ (Syn.cns w fun _ => k) Syn.nil) :
    (∃ n, n < w ∧ D (fun i => k + i) n) ∧ ∀ w', w < w' → Syn.Sat flmSg.θ (Syn.cns w' fun _ => k) Syn.nil := by
  change Syn.Sat (Fnf.Sg.bx _ (Fnf.Sg.bx _ (Fnf.Sg.rn _ _ _))) _ _ at h
  obtain ⟨n, hn, z, hz, s⟩ : ∃ n, n < w ∧ ∃ z, z < w ∧ Syn.Sat flmDec.pos.θ (Syn.cns z (Syn.cns n fun _ => k)) Syn.nil := by
    simp only [Fnf.Sg.sat_bx, Fnf.Sg.sat_rn] at h
    obtain ⟨n, hn, z, hz, s⟩ := h
    refine ⟨n, hn, z, hz, ?_⟩
    convert s using 1
    funext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i
  refine ⟨⟨n, hn, (good_iff (lin_top k n)).mpr ((flmDec.pos.sat 𝔐 (Syn.cns n fun _ => k) Syn.nil).mpr ⟨z, s⟩)⟩, fun w' l => ?_⟩
  change Syn.Sat (Fnf.Sg.bx _ (Fnf.Sg.bx _ (Fnf.Sg.rn _ _ _))) _ _
  simp only [Fnf.Sg.sat_bx, Fnf.Sg.sat_rn]
  refine ⟨n, lt_trans hn l, z, lt_trans hz l, ?_⟩
  convert s using 1
  funext i; exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i

/-! ## 4. The consistency sentences, and ℕ -/
/-- **∀x and one bounded formula**: neither system derives a contradiction. -/
theorem con_forms : ∃ q q' : Q 1, ∀ (𝔐 : Model.{0}) [RCA0 𝔐],
    ((∀ x : 𝔐.N, q.holds fun _ => x) ↔ ¬ ∃ d : 𝔐.N, Gtz.Der d ∧ Gtz.need d = 0) ∧ ((∀ x : 𝔐.N, q'.holds fun _ => x) ↔ ¬ ∃ d : 𝔐.N, Gtz.Hil.HDer d ∧ Gtz.Hil.fml d = Gtz.Hil.Fa) := by
  obtain ⟨q, hq⟩ := ofBdd (Syn.Bdd.not patSg.b) rfl
  obtain ⟨q', hq'⟩ := ofBdd (Syn.Bdd.not paSg.b) rfl
  have e {α : Type} (x : α) : (fun _ => x : Fin 1 → α) = Syn.cns x Syn.nil := funext fun i => Fin.cases rfl (fun i => i.elim0) i
  refine ⟨q, q', fun 𝔐 _ => ⟨?_, ?_⟩⟩
  · rw [← tru_patPi1]; exact forall_congr' fun x => by rw [e]; exact hq 𝔐 _ Syn.nil
  · rw [← tru_paPi1]; exact forall_congr' fun x => by rw [e]; exact hq' 𝔐 _ Syn.nil
open LogicUnity.CrossRepo.WeakBase.Std LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadFiniteProof.Reduce in
/-- On ℕ, D for codes gives, with the same n, the statement for tapes as finite tables, where a sequence is a function. -/
theorem D_tapes (b : ℕ → ℕ) (n : ℕ) (h : D (𝔐 := standard) b n) (f : ℕ → Pat) (hf : ∀ i, i < n → Recognized (f i) ∧ (f i).length ≤ b i) : ∃ i j, i < j ∧ j < n ∧ Covers (f i) (f j) := by
  have sp := (mkS_spec (𝔐 := standard) (g := fun i : ℕ => ct (f i)) (fn_all (fun i : standard.N => (ct (f i) : standard.N))) n).2.2
  obtain ⟨i, j, l, l', c⟩ := h (mkS (𝔐 := standard) n fun i : ℕ => ct (f i)) fun i hi => by
    rw [sp i hi]; exact ⟨Fnl.ls_tape _, (Fnl.rcg_tape _).mpr (hf i hi).1, by rw [ct_len]; exact nn_le.mpr (hf i hi).2⟩
  rw [sp i (lt_trans l l'), sp j l'] at c
  exact ⟨i, j, l, l', (cov_std _ _).mp c⟩
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadFiniteProof.Reduce in
/-- **On ℕ**: the bounded formula q(w,k) has a w for each k, and a w for k gives an n for k in the statement about tapes. -/
theorem nat_form : ∃ q : Q 2, (∀ k : ℕ, ∃ w : ℕ, q.holds (two w k)) ∧ ∀ k w : ℕ, q.holds (two w k) → ∃ n : ℕ, ∀ f : ℕ → Pat,
    (∀ i, i < n → Recognized (f i) ∧ (f i).length ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Covers (f i) (f j) := by
  obtain ⟨q, p, p', h⟩ := main_lin
  have t : Fnl.Flm standard := (tru_flmPi2 standard).mp pi_nat.1
  refine ⟨q, (h standard).1.mpr t, fun k w hw => ?_⟩
  obtain ⟨n, d⟩ := ((h standard).2.1 k).mp ⟨w, hw⟩
  exact ⟨n, D_tapes (fun i => k + i) n d⟩

/-! ## 5. Derivations; the two older sentences are the same constants as in `RoadWeakBaseKpi*` -/
/-- **The sentence of `RoadWeakBaseKpi*` is literally the one that the equivalence speaks of.** RCA₀: the equivalence, and the implications to the two consistency sentences. ACA₀: covering implies the finite form. `PI1`: the finite form. -/
theorem all_derived : (Syn.Prv Syn.RCA (.iff Fnl.flmArSent flmPi2) ∧ Syn.Prv Syn.RCA (.iff Fnf.ffmArSent ffmPi2)) ∧
    (Syn.Prv Syn.RCA (.imp flmPi2 patPi1) ∧ Syn.Prv Syn.RCA (.imp flmPi2 paPi1) ∧ Syn.Prv Syn.RCA (.imp ffmPi2 flmPi2)) ∧
    (Syn.Prv Syn.ACA (.imp Uni.covSent Fnl.flmArSent) ∧ Syn.Prv Syn.ACA (.imp Uni.covSent Fnf.ffmArSent)) ∧
    (Syn.Prv Kpi.PI1 Fnl.flmArSent ∧ Syn.Prv Kpi.PI1 Fnf.ffmArSent) ∧ (Syn.Tru standard Fnl.flmArSent ∧ Syn.Tru standard Fnf.ffmArSent) :=
  ⟨⟨flm_pi2_prv, ffm_pi2_prv⟩, ⟨flmPi2_patPi1_prv, flmPi2_paPi1_prv, ffmPi2_flmPi2_prv⟩, ⟨Kpi.cov_flm_aca, Kpi.cov_ffm_aca⟩, ⟨Kpi.pi1_flm, Kpi.pi1_ffm⟩, Kpi.flm_true, Kpi.ffm_true⟩
#print axioms main_lin
#print axioms main_exp
#print axioms pw_is
#print axioms w_is
#print axioms con_forms
#print axioms D_tapes
#print axioms nat_form
#print axioms all_derived
#check @Kpi.list_cap
#check @Kpi.rcg_cap
end AudPit
