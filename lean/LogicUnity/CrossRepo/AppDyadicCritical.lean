import LogicUnity.CrossRepo.AppSemanticEvaluator
import Proofs.III25.DyadicLD

/-! Dougherty–Jech critical signatures on the repository's literal
dyadic tables. The local period test avoids finite enumeration. -/
namespace LogicUnity.CrossRepo.AppDyadicCritical

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppRank

def shiftWord : ℕ → LTerm
  | 0 => .gen
  | k+1 => .dot (shiftWord k) .gen

theorem shiftWord_eval (n k : ℕ) : evalL n (shiftWord k) = PositiveResidue (2^n) (k+1) := by
  have hp := Nat.two_pow_pos n
  induction k with
  | zero => exact (positiveResidue_identity Nat.one_pos Nat.one_le_two_pow).symm
  | succ k ih =>
    change value (2^n) (evalL n (shiftWord k)) 1 = _
    rw [ih]
    let a := PositiveResidue (2^n) (k+1)
    have ap : 0<a := positiveResidue_pos _ _
    have aN : a≤2^n := positiveResidue_le hp _
    have re : PositiveResidue (2^n) (a+1)=PositiveResidue (2^n) (k+1+1) := by
      simp [a,PositiveResidue,Nat.mod_add_mod]
    change value (2^n) a 1 = _
    rw [←re]
    by_cases h : a=2^n
    · rw [h,(value_source (2^n)).top Nat.one_pos Nat.one_le_two_pow]
      simp [PositiveResidue]
    · have lt := lt_of_le_of_ne aN h
      rw [(value_source (2^n)).first ap lt]
      exact (positiveResidue_identity (by omega) (by omega)).symm

def dyadic (k : ℕ) : LTerm := shiftWord (2^k-1)

theorem dyadic_eval (n k : ℕ) : evalL n (dyadic k) = PositiveResidue (2^n) (2^k) := by
  unfold dyadic
  rw [shiftWord_eval,Nat.sub_add_cancel (Nat.one_le_two_pow)]

theorem dyadicLD (n : ℕ) (a b c : LTerm) :
    evalL n (.dot a (.dot b c)) = evalL n (.dot (.dot a b) (.dot a c)) := by
  obtain ⟨ap,ab⟩ := evalL_range n a
  obtain ⟨bp,bb⟩ := evalL_range n b
  obtain ⟨cp,cb⟩ := evalL_range n c
  exact Proofs.III25.dyadic_left_distrib n ap ab bp bb cp cb

/-- DJ Proposition 3.2(d) in the form needed for strict growth of the
action on critical signatures: the next period is at most doubled. -/
theorem period_next {a : LTerm} {n p q : ℕ}
    (old : FirstHit (2^n) (evalL n a) p)
    (new : FirstHit (2^(n+1)) (evalL (n+1) a) q) : q≤2*p := by
  obtain ⟨bp,bb⟩ := evalL_range (n+1) a
  have dbl : 2^(n+1)=2*2^n := by rw [pow_succ,Nat.mul_comm]
  by_cases h : evalL (n+1) a = 2^(n+1)
  · have eqQ := firstHit_unique new (show FirstHit (2^(n+1)) (evalL (n+1) a) (2^(n+1)) by
        rw [h]; exact firstHit_top_row (Nat.two_pow_pos (n+1)))
    have h' := evalL_proj n a
    have pr : PositiveResidue (2^n) (2^(n+1)) = 2^n :=
      (positiveResidue_top_iff (Nat.two_pow_pos n) (Nat.two_pow_pos (n+1))).2
        (pow_dvd_pow 2 (Nat.le_succ n))
    rw [h,pr] at h'
    have eqP := firstHit_unique old (show FirstHit (2^n) (evalL n a) (2^n) by
        rw [←h']; exact firstHit_top_row (Nat.two_pow_pos n))
    omega
  · have e := non_top_doubling_period (Nat.two_pow_pos n) (dyadic_top n) bp
      (dbl ▸ lt_of_le_of_ne bb h) (dbl ▸ new) ((evalL_proj n a).symm ▸ old)
    rcases e with e|e <;> omega

/-- At a finite level the zero test against a dyadic column is exactly
divisibility of that power by the literal first-hit period. -/
theorem action_zero {a : LTerm} {n p : ℕ}
    (h : FirstHit (2^n) (evalL n a) p) (k : ℕ) :
    evalL n (.dot a (dyadic k)) = 2^n ↔ p ∣ 2^k := by
  obtain ⟨ap,ab⟩ := evalL_range n a
  obtain ⟨dp,db⟩ := evalL_range n (dyadic k)
  have dvd := (topColumn_iff_periods_dvd _).mp (dyadic_top n) _ _ ap ab h
  change value (2^n) (evalL n a) (evalL n (dyadic k)) = 2^n ↔ _
  rw [hit_iff_dvd ap ab h dp db,dyadic_eval,residue_dvd_iff (Nat.two_pow_pos n) (Nat.two_pow_pos k) dvd]

private theorem period_pow {n a p : ℕ} (ap : 0<a) (ab : a≤2^n)
    (h : FirstHit (2^n) a p) : ∃ t≤n, p=2^t := by
  have pD := (topColumn_iff_periods_dvd _).mp (dyadic_top n) _ _ ap ab h
  exact (Nat.dvd_prime_pow Nat.prime_two).mp pD

/-- A zero dyadic-column read at (n,k) remains zero at (n+1,k+1).
This is why the signature action is strictly increasing, not merely
nondecreasing. -/
theorem action_zero_shift {a : LTerm} {n k : ℕ}
    (h : evalL n (.dot a (dyadic k)) = 2^n) :
    evalL (n+1) (.dot a (dyadic (k+1))) = 2^(n+1) := by
  obtain ⟨ap,ab⟩ := evalL_range n a
  obtain ⟨bp,bb⟩ := evalL_range (n+1) a
  obtain ⟨p,hp⟩ := firstHit_any_row ap ab
  obtain ⟨q,hq⟩ := firstHit_any_row bp bb
  obtain ⟨s,_,es⟩ := period_pow ap ab hp
  obtain ⟨t,_,et⟩ := period_pow bp bb hq
  have hp' := (action_zero hp k).mp h
  have sl : s≤k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact Nat.le_of_dvd (Nat.two_pow_pos k) (es ▸ hp')
  have hb := period_next hp hq
  rw [es,et,←Nat.mul_comm (2^s) 2,←pow_succ] at hb
  have tl := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hb
  exact (action_zero hq (k+1)).mpr (et.symm ▸ pow_dvd_pow 2 (by omega : t≤k+1))


/-- Totality on all one-generator terms, equivalent to totality of
Laver's F by Dougherty–Jech Theorem 4.4. -/
def Leveled : Prop := ∀ a : LTerm, ∃ n, laverLevels.val n a ≠ 0

noncomputable def sig (H : Leveled) (a : LTerm) : ℕ := Nat.find (H a)-1

theorem sig_zero (H : Leveled) (a : LTerm) (n : ℕ) :
    evalL n a = 2^n ↔ n≤sig H a := by
  have min := Nat.find_spec (H a)
  have z : laverLevels.val 0 a=0 := by change evalL 0 a % 1=0; exact Nat.mod_one _
  have p : 0<Nat.find (H a) := by
    by_contra! hi
    have e : Nat.find (H a)=0 := by omega
    rw [e,z] at min
    exact min rfl
  change evalL n a = 2^n ↔ n≤Nat.find (H a)-1
  constructor
  · intro e
    have zn : laverLevels.val n a=0 := by change evalL n a % 2^n=0; rw [e,Nat.mod_self]
    by_contra! ne
    exact min (laverLevels.zero_below zn _ (by omega))
  · intro lt
    by_contra ne
    have b := Nat.find_min' (H a) (laver_val_ne_zero.mpr ne)
    omega

theorem sig_congr (H : Leveled) {a b : LTerm} (eq : ∀ n, evalL n a = evalL n b) :
    sig H a = sig H b := by
  apply le_antisymm
  · exact (sig_zero H b _).mp ((eq _).symm ▸ (sig_zero H a _).mpr le_rfl)
  · exact (sig_zero H a _).mp (eq _ ▸ (sig_zero H b _).mpr le_rfl)

theorem eval_dvd (a : LTerm) {t n : ℕ} (h : t≤n) :
    (2^t ∣ evalL n a) ↔ evalL t a = 2^t := by
  induction n with
  | zero =>
    have e : t=0 := by omega
    subst t
    exact (positiveResidue_top_iff (Nat.two_pow_pos _) (evalL_range _ _).1).symm.trans
      (by rw [positiveResidue_identity (evalL_range _ _).1 (evalL_range _ _).2])
  | succ n ih =>
    by_cases eq : t=n+1
    · subst t
      exact (positiveResidue_top_iff (Nat.two_pow_pos _) (evalL_range _ _).1).symm.trans
        (by rw [positiveResidue_identity (evalL_range _ _).1 (evalL_range _ _).2])
    · rw [←ih (by omega),←evalL_proj n a]
      exact (residue_dvd_iff (Nat.two_pow_pos _) (evalL_range _ _).1 (pow_dvd_pow 2 (by omega))).symm

theorem replace_by_dyadic (H : Leveled) (a b : LTerm) (n : ℕ) :
    evalL n (.dot a b) = 2^n ↔ evalL n (.dot a (dyadic (sig H b))) = 2^n := by
  obtain ⟨ap,ab⟩ := evalL_range n a
  obtain ⟨bp,bb⟩ := evalL_range n b
  obtain ⟨p,hp⟩ := firstHit_any_row ap ab
  obtain ⟨t,tn,eq⟩ := period_pow ap ab hp
  change value (2^n) (evalL n a) (evalL n b) = 2^n ↔ _
  rw [hit_iff_dvd ap ab hp bp bb,action_zero hp,eq,eval_dvd b tn,sig_zero H b]
  exact ⟨pow_dvd_pow 2, fun dvd =>
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) dvd)⟩

noncomputable def action (H : Leveled) (a : LTerm) (k : ℕ) : ℕ := sig H (.dot a (dyadic k))

theorem sig_app (H : Leveled) (a b : LTerm) :
    sig H (.dot a b)=action H a (sig H b) := by
  apply le_antisymm
  · exact (sig_zero H _ _).mp ((replace_by_dyadic H a b _).mp ((sig_zero H _ _).mpr le_rfl))
  · exact (sig_zero H _ _).mp ((replace_by_dyadic H a b _).mpr ((sig_zero H _ _).mpr le_rfl))

theorem action_mono (H : Leveled) (a : LTerm) : StrictMono (action H a) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := action_zero_shift (a:=a) (n:=action H a k) (k:=k)
    ((sig_zero H _ _).mpr le_rfl)
  have b := (sig_zero H _ _).mp h
  exact b

theorem action_fix (H : Leveled) (a : LTerm) {k : ℕ} (hk : k<sig H a) :
    action H a k=k := by
  obtain ⟨ap,ab⟩ := evalL_range k a
  have zero : evalL k (.dot a (dyadic k))=2^k := by
    change value (2^k) (evalL k a) (evalL k (dyadic k)) = _
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos k) le_rfl]
    exact dyadic_top k _ ap ab
  have nonzero : evalL (k+1) (.dot a (dyadic k)) ≠ 2^(k+1) := by
    change value (2^(k+1)) (evalL (k+1) a) (evalL (k+1) (dyadic k)) ≠ _
    have e := (sig_zero H a (k+1)).mpr hk
    rw [e,dyadic_eval,positiveResidue_identity (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) (Nat.le_succ k)),
      (value_source _).top (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) (Nat.le_succ k))]
    exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))
  have lo : k ≤ action H a k := (sig_zero H _ _).mp zero
  have hi : ¬ k+1≤action H a k := fun h => nonzero ((sig_zero H _ _).mpr h)
  omega

theorem action_moves (H : Leveled) (a : LTerm) : sig H a < action H a (sig H a) := by
  let k := sig H a
  have zo : evalL k a=2^k := (sig_zero H a k).mpr le_rfl
  have nz : evalL (k+1) a ≠ 2^(k+1) := fun h => by
    have c := (sig_zero H a (k+1)).mp h
    change k+1≤k at c
    omega
  obtain ⟨ap,ab⟩ := evalL_range (k+1) a
  have ad : 2^k ∣ evalL (k+1) a := (eval_dvd a (Nat.le_succ k)).mpr zo
  have d : evalL (k+1) a=2^k := by
    obtain ⟨m,em⟩ := ad
    have p := Nat.two_pow_pos k
    have lo : 0<m := by
      by_contra! h
      have x : m=0 := by omega
      rw [x,Nat.mul_zero] at em
      omega
    have hi : m<2 := by
      by_contra! h
      have b := Nat.mul_le_mul_left (2^k) h
      rw [←em,←pow_succ] at b
      exact nz (le_antisymm ab b)
    rw [em,show m=1 by omega,Nat.mul_one]
  have z : evalL (k+1) (.dot a (dyadic k))=2^(k+1) := by
    change value (2^(k+1)) (evalL (k+1) a) (evalL (k+1) (dyadic k)) = _
    have le : 2^k≤2^(k+1) := pow_le_pow_right₀ (by decide) (Nat.le_succ k)
    rw [dyadic_eval,positiveResidue_identity (Nat.two_pow_pos k) le]
    have proj := dyadic_projection (N:=2^(k+1)) k (pow_dvd_pow 2 (Nat.le_succ k))
      (evalL (k+1) a) (2^k) ap ab (Nat.two_pow_pos k) le
    rw [evalL_proj,zo,positiveResidue_identity (Nat.two_pow_pos k) le_rfl,
      (value_source _).top (Nat.two_pow_pos k) le_rfl] at proj
    obtain ⟨vp,vb,gt⟩ := value_range ap ab (Nat.two_pow_pos k) le
    have div := (positiveResidue_top_iff (Nat.two_pow_pos k) vp).mp proj
    obtain ⟨i,ei⟩ := div
    have l : 2 ≤ i := by
      by_contra! g
      have x : i=0 ∨ i=1 := by omega
      have e := gt (lt_of_le_of_ne ab nz)
      rw [ei,d] at e
      rcases x with x|x <;> simp [x] at e
    exact le_antisymm vb (by
      rw [ei,pow_succ]
      exact Nat.mul_le_mul_left (2^k) l)
  exact (sig_zero H _ _).mp z


/-- Finite evaluations provide the equations, not syntactic equality
of the freely written terms. Quotient by all the observations. -/
def Observes (a b : LTerm) : Prop := ∀ n, evalL n a=evalL n b

def termSetoid : Setoid LTerm where
  r := Observes
  iseqv := ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h h' n => (h n).trans (h' n)⟩

def Canonical := Quotient termSetoid

theorem dot_congr {a a' b b' : LTerm} (ha : Observes a a') (hb : Observes b b') :
    Observes (.dot a b) (.dot a' b') := by
  intro n
  change value (2^n) (evalL n a) (evalL n b) = value (2^n) (evalL n a') (evalL n b')
  rw [ha n,hb n]

def canonDot (a b : Canonical) : Canonical :=
  Quotient.map₂ LTerm.dot (fun _ _ ha _ _ hb => dot_congr ha hb) a b

theorem canonDot_ld (a b c : Canonical) :
    canonDot a (canonDot b c)=canonDot (canonDot a b) (canonDot a c) := by
  refine Quotient.inductionOn₃ a b c ?_
  intro i j k
  exact Quotient.sound (fun n => dyadicLD n i j k)

noncomputable def canonSig (H : Leveled) (a : Canonical) : ℕ :=
  Quotient.lift (sig H) (fun _ _ h => sig_congr H h) a

noncomputable def canonAction (H : Leveled) (a : Canonical) (k : ℕ) : ℕ :=
  Quotient.lift (fun a => action H a k) (fun _ _ e => sig_congr H (dot_congr e (fun _ => rfl))) a

theorem action_app (H : Leveled) (a b : LTerm) (k : ℕ) :
    action H (.dot a b) (action H a k)=action H a (action H b k) := by
  calc
    _ = sig H (.dot (.dot a b) (.dot a (dyadic k))) :=
      (sig_app H (.dot a b) (.dot a (dyadic k))).symm
    _ = sig H (.dot a (.dot b (dyadic k))) := sig_congr H (fun n => (dyadicLD n a b (dyadic k)).symm)
    _ = _ := sig_app H a (.dot b (dyadic k))

/-- The actual natural-number action of the canonical graded words. -/
noncomputable def canonicalAlgebra (H : Leveled) : EmbeddingAlgebra ℕ where
  A := Canonical
  app := canonDot
  act := canonAction H
  crit := canonSig H
  ld := canonDot_ld
  act_strictMono := fun a => Quotient.inductionOn a (action_mono H)
  crit_lt := fun a => Quotient.inductionOn a (action_moves H)
  crit_fix := fun a => Quotient.inductionOn a (fun a _ h => action_fix H a h)
  crit_app := fun a b => Quotient.inductionOn₂ a b (sig_app H)
  act_app := fun a b => Quotient.inductionOn₂ a b (action_app H)

noncomputable def read (a : Canonical) : LTerm := Quotient.out a

theorem read_mk (a : LTerm) : Observes (read (Quotient.mk termSetoid a)) a :=
  @Quotient.exact LTerm termSetoid (read (Quotient.mk termSetoid a)) a
    (Quotient.out_eq (Quotient.mk termSetoid a))

theorem val_app (H : Leveled) (a b : Canonical) (n : ℕ) :
    laverLevels.val n (read ((canonicalAlgebra H).app a b)) =
      laverLevels.val n (laverLevels.dot (read a) (read b)) := by
  refine Quotient.inductionOn₂ a b ?_
  intro a b
  change evalL n (read (Quotient.mk termSetoid (.dot a b))) % 2^n =
    evalL n (.dot (read (Quotient.mk termSetoid a)) (read (Quotient.mk termSetoid b))) % 2^n
  rw [read_mk, dot_congr (read_mk a) (read_mk b) n]

/-- Cap itself is the common observer, because the critical point is
the last zero level, not just a stage at which the word is visible. -/
theorem active_at_cap (H : Leveled) (cap : ℕ) (a : Canonical)
    (h : (canonicalAlgebra H).crit a < cap) : laverLevels.val cap (read a) ≠ 0 := by
  revert h
  refine Quotient.inductionOn a ?_
  intro b h
  apply laver_val_ne_zero.mpr
  rw [read_mk]
  exact fun z => Nat.not_le_of_lt h ((sig_zero H b cap).mp z)

/-- No external model interface remains: the actual table quotient
supplies both the action and the cap observation. -/
theorem total_of_leveled (H : Leveled) {P : Raw.Pat}
    (v : RawBLPWellFormed.Valid P) {m : ℕ} (hm : 0<m) :
    ∃! u, QiEvaluator.Computes P m u :=
  AppSemanticEvaluator.computes_all_observed (canonicalAlgebra H)
    (Quotient.mk termSetoid LTerm.gen) laverLevels read (val_app H)
    (fun cap => ⟨cap,active_at_cap H cap⟩) v hm

def termDepth : LTerm → ℕ
  | .gen => 0
  | .dot a b => max (termDepth a) (termDepth b)+1

/-- DJ Lemma 2.7, in the actual finite evaluations. -/
theorem absorb (a : LTerm) : ∀ k ≥ termDepth a, ∀ n,
    evalL n (.dot a (uL k)) = evalL n (uL (k+1)) := by
  induction a with
  | gen => exact fun _ _ _ => rfl
  | dot a b ia ib =>
    intro k hk n
    cases k with
    | zero => simp [termDepth] at hk
    | succ k =>
      have al : termDepth a≤k := by
        have hx : max (termDepth a) (termDepth b)+1≤k+1 := hk
        exact (le_max_left ..).trans (Nat.le_of_succ_le_succ hx)
      have bl : termDepth b≤k := by
        have hx : max (termDepth a) (termDepth b)+1≤k+1 := hk
        exact (le_max_right ..).trans (Nat.le_of_succ_le_succ hx)
      have e := dyadicLD n a b (uL k)
      change value (2^n) (evalL n a) (evalL n (.dot b (uL k))) =
          value (2^n) (evalL n (.dot a b)) (evalL n (.dot a (uL k))) at e
      rw [ia k al n,ib k bl n] at e
      exact e.symm.trans (ia (k+1) (al.trans (Nat.le_succ k)) n)

/-- Pointwise termination of F already activates every term. -/
theorem leveled_of_F (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n) : Leveled := by
  intro a
  obtain ⟨n,hn⟩ := h (termDepth a)
  refine ⟨n,laver_val_ne_zero.mpr ?_⟩
  intro zero
  let u := uL (termDepth a)
  have az := absorb a (termDepth a) le_rfl n
  have pu := (evalL_range n u).1
  have bu := (evalL_range n u).2
  change value (2^n) (evalL n a) (evalL n u) = evalL n (.dot .gen u) at az
  rw [zero,(value_source _).top pu bu] at az
  have uz := absorb u (termDepth a) (by
    have z : ∀ k, termDepth (uL k)=k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [uL,termDepth,ih]
    exact le_of_eq (z _)) n
  change value (2^n) (evalL n u) (evalL n u) = evalL n (.dot .gen u) at uz
  have eq := uz.trans az.symm
  have gt := (value_range pu bu pu bu).2.2 (lt_of_le_of_ne bu hn)
  exact (Nat.ne_of_gt gt) eq

/-- One-way canonical bridge from Laver's F to Qi's numeric f. -/
theorem total_of_F (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2^n) {P : Raw.Pat}
    (v : RawBLPWellFormed.Valid P) {m : ℕ} (hm : 0<m) :
    ∃! u, QiEvaluator.Computes P m u := total_of_leveled (leveled_of_F h) v hm

end LogicUnity.CrossRepo.AppDyadicCritical

#print axioms LogicUnity.CrossRepo.AppDyadicCritical.dyadic_eval
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.dyadicLD
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.period_next
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.action_zero
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.action_zero_shift

#print axioms LogicUnity.CrossRepo.AppDyadicCritical.sig_zero
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.replace_by_dyadic
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.sig_app
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.action_mono
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.action_fix
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.action_moves

#print axioms LogicUnity.CrossRepo.AppDyadicCritical.canonicalAlgebra
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.val_app
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.active_at_cap
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.total_of_leveled
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.absorb
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.leveled_of_F
#print axioms LogicUnity.CrossRepo.AppDyadicCritical.total_of_F
