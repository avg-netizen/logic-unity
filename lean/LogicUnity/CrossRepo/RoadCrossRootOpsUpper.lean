import LogicUnity.CrossRepo.RoadCrossRootOpsSlow
import LogicUnity.CrossRepo.RoadCrossRootLeafChain

/-!
# CROSS-ROOT: an upper bound for the run when all steps count

`hG g s x`: the Hardy function along `s` in which every step, at successors and at limits, applies `g` to the argument.

* `hG_both`: monotone, for monotone `g` with `n ≤ g n`. **`hG_fO`**: if `g n + c ≤ F_3 (n+c)` with `c ≥ 4`, then `hG g s x n + c ≤ F_(3+x) (n+c)`, and `3+x = x` for `x ≥ ω`. `fO_three`: `2^(2^(n+1)) ≤ F_3 n`.
* `stretch P`: the number of steps of rules 2 and 5 before the first step of another rule. `run_stretch`: the run after them. `call_rows`: call `k` of a limit tape has at most `2^(k+1) (|P|+1)` rows.
* **`run_upper`**: for every root, all `t`, `d`: if `σ` bounds counter and rows after a stretch from counter and rows before it, then the final counter is at most `hG g x (σ (max k |P|))` with `g m = σ (2^(m+1) (m+1) + m + d + 1)`.
* `stretch_bound`: such a `σ` exists for all ranked valid tapes together (finitely many for each number of rows); **`run_upper_ex`**. No value of it is computed.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
variable {A B N P Q R : Pat} {D : Set O} {s : O → ℕ → O} {v x y z ρ : O} {t d c i j k m n : ℕ} {g σ : ℕ → ℕ}

/-! ## Hardy functions with a given step -/

open Classical in
/-- `n` at 0, `H_y (g n)` at `y+1`, `H_(s x n) (g n)` at limits. -/
noncomputable def hG (g : ℕ → ℕ) (s : O → ℕ → O) (x : O) (n : ℕ) : ℕ :=
  if x = 0 then n else if h : ∃ y, x = y+1 then hG g s h.choose (g n) else if _h : s x n < x then hG g s (s x n) (g n) else n
termination_by x
decreasing_by
  · exact lt_of_lt_of_eq (lt_add_one _) h.choose_spec.symm
  · assumption

theorem hG_zero : hG g s 0 n = n := by rw [hG,if_pos rfl]
theorem hG_succ (x : O) : hG g s (x+1) n = hG g s x (g n) := by
  have h : ∃ y, x+1 = y+1 := ⟨x,rfl⟩
  rw [hG,if_neg (lt_of_le_of_lt zero_le (lt_add_one x)).ne',dif_pos h]
  congr 1
  exact (one_inj h.choose_spec).symm
theorem hG_limit (l : IsSuccLimit x) (h : s x n < x) : hG g s x n = hG g s (s x n) (g n) := by
  rw [hG,if_neg (lim_ne l),dif_neg (lim_nsucc l),dif_pos h]

theorem hG_both (h : FSys D s) (mg : Monotone g) (ig : ∀ n, n ≤ g n) (hx : x ∈ D) : Monotone (hG g s x) ∧ ∀ v k, ODown s k x v → hG g s v k ≤ hG g s x k := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · refine ⟨fun a b l => by rwa [hG_zero,hG_zero],fun v n w => ?_⟩
      rw [le_antisymm (w.le h hx) zero_le]
    · have a := lt_add_one y
      have hy := ih y a (h.down hx a.le)
      refine ⟨fun a b l => by rw [hG_succ,hG_succ]; exact hy.1 (mg l),fun v n w => ?_⟩
      rcases w.cases_head with rfl|⟨c,e|⟨l,_⟩,w⟩
      · exact le_rfl
      · obtain rfl := one_inj e
        rw [hG_succ]; exact (hy.2 v n w).trans (hy.1 (ig n))
      · exact absurd ⟨y,rfl⟩ (lim_nsucc l)
    · have a := h.lt hx lx
      have i := fun n => ih _ (a n) (h.down hx (a n).le)
      refine ⟨monotone_nat_of_le_succ fun n => ?_,fun v n w => ?_⟩
      · rw [hG_limit lx (a n),hG_limit lx (a (n+1))]
        refine ((i n).1 (mg (Nat.le_succ n))).trans ((i (n+1)).2 _ _ ?_)
        have := odown_seq (j:=0) (k:=g (n+1)) h hx lx (n:=n) (by simpa using (h.mono hx lx).monotone (Nat.le_succ n)) (a (n+1)) (Nat.zero_le _)
        simpa using this
      · rcases w.cases_head with rfl|⟨c,e|⟨_,rfl⟩,w⟩
        · exact le_rfl
        · exact absurd ⟨c,e⟩ (lim_nsucc lx)
        · rw [hG_limit lx (a n)]; exact ((i n).2 v n w).trans ((i n).1 (ig n))

/-! ## Against the fast-growing functions -/

theorem fO_one : fO s 1 n = 2*n+1 := by
  rw [← zero_add (1:O),fO_succ,show fO s 0 = (·+1) from funext fun _ => fO_zero,Function.iterate_add]
  simp; omega
/-- `F_2` exactly. -/
theorem fO_two (n : ℕ) : fO s 2 n + 1 = 2^(n+1)*(n+1) := by
  rw [show (2:O) = 1+1 from one_add_one_eq_two.symm,fO_succ,show fO s 1 = fun n => 2*n+1 from funext fun _ => fO_one]
  have : ∀ i m, (fun n => 2*n+1)^[i] m + 1 = 2^i*(m+1) := by
    intro i
    induction i with
    | zero => intro m; simp
    | succ i ih => intro m; rw [iterate_succ_apply,ih,pow_succ,Nat.mul_assoc]; congr 1
  exact this (n+1) n
theorem fO_two_ge (p : 1 ≤ n) : 2^(n+1) ≤ fO s 2 n := by
  have e := fO_two (s:=s) n
  have : 2^(n+1)*2 ≤ 2^(n+1)*(n+1) := Nat.mul_le_mul_left _ (by omega)
  have := Nat.two_pow_pos (n+1)
  omega
/-- A lower bound for `F_3`. -/
theorem fO_three (p : 1 ≤ n) : 2^(2^(n+1)) ≤ fO s 3 n := by
  have e : (3:O) = 2+1 := by norm_num
  have big : ∀ m, m < fO s 2 m := fun m => by
    have e := fO_two (s:=s) m
    have : 2*(m+1) ≤ 2^(m+1)*(m+1) := Nat.mul_le_mul_right _ (by rw [pow_succ]; have := Nat.two_pow_pos m; omega)
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [e,fO_succ,show (fO s 2)^[1+i+1] (1+i) = (fO s 2)^[i] ((fO s 2)^[2] (1+i)) by rw [← Function.iterate_add_apply]; congr 1; omega]
  refine le_trans ?_ ((Nat.le_add_right _ i).trans (CNam.iter_ge big i _))
  calc 2^(2^(1+i+1)) ≤ 2^(fO s 2 (1+i)+1) := Nat.pow_le_pow_right (by omega) ((fO_two_ge p).trans (Nat.le_succ _))
    _ ≤ fO s 2 (fO s 2 (1+i)) := fO_two_ge (p.trans (big _).le)

theorem three_add (inf : ω ≤ x) : (3:O)+x = x := by exact_mod_cast natCast_add_of_omega0_le inf 3

/-- **The bound by a fast-growing function**, for a step `g` with `g n + c ≤ F_3 (n+c)`. -/
theorem hG_fO (h : FSys D s) (c4 : 4 ≤ c) (H : ∀ n, g n + c ≤ fO s 3 (n+c)) (hx : 3+x ∈ D) (n : ℕ) :
    hG g s x n + c ≤ fO s (3+x) (n+c) := by
  -- `F_3 ≤ F_(3+x)` for arguments from 3 on
  have low : ∀ {x : O}, 3+x ∈ D → ∀ k, 3 ≤ k → fO s 3 k ≤ fO s (3+x) k := fun {x} hx k l =>
    (fO_both h hx).2.2 _ _ (odown_of h hx (fun z lz _ q => by
      have := seq_gap h (h.down hx q) lz 0 k
      rw [Nat.zero_add] at this
      exact (show (3:O) ≤ (k:O) by exact_mod_cast l).trans (le_add_self.trans this)) le_self_add)
  -- two applications are below the successor
  have twice : ∀ {x : O}, 3+x ∈ D → ∀ n, fO s (3+x) (g n + c) ≤ fO s (3+x+1) (n+c) := fun {x} hx n => by
    obtain ⟨a,b,_⟩ := fO_both h hx
    rw [fO_succ,show n+c+1 = (n+c-1)+2 by omega,Function.iterate_add_apply]
    exact (b.monotone ((H n).trans (low hx _ (by omega)))).trans ((Nat.le_add_right _ _).trans (CNam.iter_ge a _ _))
  induction x using WellFoundedLT.induction generalizing n with
  | ind x ih =>
    rcases ord_kinds x with rfl|⟨y,rfl⟩|lx
    · rw [hG_zero,add_zero]
      exact (Nat.le_of_lt ((fO_both h (by simpa using hx)).1 (n+c)))
    · rw [← add_assoc] at hx
      have hy := h.down hx (lt_add_one _).le
      rw [hG_succ,← add_assoc]
      exact (ih y (lt_add_one y) hy (g n)).trans (twice hy n)
    · have inf : ω ≤ x := omega0_le_of_isSuccLimit lx
      rw [three_add inf] at hx ⊢
      have a := h.lt hx lx
      have h3 : ∀ {v : O}, v < x → 3+v ≤ x := fun {v} l => by
        have := add_le_add_right l.le (3:O)
        rwa [three_add inf] at this
      have hv := h.down hx (h3 (a n))
      rw [hG_limit lx (a n),fO_limit lx (a (n+c))]
      refine (ih _ (a n) hv (g n)).trans ((twice hv n).trans ?_)
      obtain ⟨i,i4,e⟩ : ∃ i : ℕ, i ≤ 4 ∧ 3+s x n+1 = s x n + (i:O) := by
        rcases lt_or_ge (s x n) ω with l|l
        · obtain ⟨j,e⟩ := lt_omega0.mp l
          exact ⟨4,le_rfl,by rw [e]; norm_cast; omega⟩
        · exact ⟨1,by omega,by rw [three_add l,Nat.cast_one]⟩
      rw [e]
      refine (fO_both h (h.down hx (a _).le)).2.2 _ _ (odown_seq h hx lx ?_ (a _) (by omega))
      exact (seq_gap h hx lx n i).trans ((h.mono hx lx).monotone (by omega))

/-! ## Stretches of rules 2 and 5 -/

/-- The number of steps of rules 2 and 5 before the first step of another rule, or the end. -/
def stretch (P : Pat) (r : Ranked P) : ℕ := Nat.find (stop_ex r)
theorem stop_ranked (r : Ranked P) : Ranked (stopT P r) := r.elim fun x h => ⟨x,(stopT_spec r h).2.2⟩

theorem run_tie (r : Ranked P) : ∀ j k, (∀ i < j, Raw.case (tie i P) = .M ∨ Raw.case (tie i P) = .del) → ∀ q : Ranked (tie j P),
    runK t d P r k = runK t d (tie j P) q (k+t*j) := by
  intro j
  induction j generalizing P with
  | zero => intro k _ q; rfl
  | succ j ih =>
    intro k H q
    have c := H 0 (Nat.succ_pos j)
    have e : rstep t d (P,k) = (tie1 P,k+t) := by
      rcases c with c|c
      · change Raw.case P = .M at c; simp only [rstep,tie1,c]
      · change Raw.case P = .del at c; simp only [rstep,tie1,c]
    have nz : Raw.case P ≠ .zero := by
      rcases c with c|c <;> · change Raw.case P = _ at c; rw [c]; decide
    have r1 : Ranked (tie1 P) := by
      obtain ⟨x,h⟩ := r
      cases h with
      | zero d => exact absurd d nz
      | succ d _ => rcases c with c|c <;> · change Raw.case P = _ at c; rw [d] at c; cases c
      | lim _ _ d _ _ => rcases c with c|c <;> · change Raw.case P = _ at c; rw [d] at c; cases c
      | del d h => exact ⟨_,by rw [show tie1 P = P.dropLast by simp only [tie1,d]]; exact h⟩
      | @trans _ q _ d m h => exact ⟨_,by rw [show tie1 P = q by simp only [tie1,d,m,Option.getD_some]]; exact h⟩
    rw [(run_next r r1 nz e).2,ih r1 (k+t) (fun i l => H (i+1) (Nat.succ_lt_succ l)) q]
    congr 1; rw [Nat.mul_succ]; omega

/-- **The run after the first stretch.** -/
theorem run_stretch (r : Ranked P) (k : ℕ) : runK t d P r k = runK t d (stopT P r) (stop_ranked r) (k+t*stretch P r) :=
  run_tie r _ k (fun i l => by have := Nat.find_min (stop_ex r) l; tauto) _

/-- **The rows of a call**: at most `2^(k+1) (|P|+1)`. -/
theorem call_rows (c : Raw.case P = .limit) (e : rawStep P k = some Q) : Q.length+2 ≤ 2^(k+1)*(P.length+1) := by
  simp only [rawStep,c] at e
  have it : ∀ (a m : ℕ) {A Q : Pat}, Eiter a m A = some Q → Q.length+2 ≤ 2^m*(A.length+2) := by
    intro a m
    induction m with
    | zero => intro A Q e; obtain rfl := Option.some.inj e; simp
    | succ m ih =>
      intro A Q e
      rw [Eiter,Option.bind_eq_some_iff] at e
      obtain ⟨B,e1,e2⟩ := e
      have l := copied_length e1
      rw [List.length_append,List.length_singleton] at l
      refine (ih e2).trans ?_
      rw [pow_succ,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  unfold E at e
  cases g : P.getLast? with
  | none => rw [g] at e; cases e
  | some t =>
    rw [g] at e
    have b := it _ _ e
    rw [List.length_dropLast] at b
    have ne : P ≠ [] := by rintro rfl; cases g
    have := List.length_pos_iff.mpr ne
    rwa [show P.length-1+2 = P.length+1 by omega] at b

/-! ## The bound -/

/-- Counter and rows after one step of rule 3 or 4, both at most `m` before it. -/
def callB (d m : ℕ) : ℕ := 2^(m+1)*(m+1)+m+d+1
theorem callB_mono : Monotone (callB d) := fun a b l => by
  have := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 2 > 0) (Nat.succ_le_succ l)) (Nat.succ_le_succ l)
  unfold callB; simp only [Nat.succ_eq_add_one] at this; omega

/-- **The upper bound**, for every root and all ways of counting, relative to a bound `σ` for the stretches of rules 2 and 5. -/
theorem run_upper (h : Root R) (rR : HasRankRaw R ρ) (mσ : Monotone σ) (iσ : ∀ m, m ≤ σ m)
    (H : ∀ Q, Reaches R Q → ∀ (q : Ranked Q) (k m : ℕ), k ≤ m → Q.length ≤ m → k+t*stretch Q q ≤ σ m ∧ (stopT Q q).length ≤ σ m)
    (w : Reaches R P) (r : HasRankRaw P x) (k : ℕ) :
    runK t d P ⟨x,r⟩ k ≤ hG (fun m => σ (callB d m)) (coneSeq R) x (σ (max k P.length)) := by
  have F := cone_system h rR
  have hx0 : x ≤ ρ := (literal_rank_spectrum rR).mp ⟨P,w,r⟩
  have mg : Monotone fun m => σ (callB d m) := fun a b l => mσ (callB_mono l)
  have ig : ∀ m, m ≤ (fun m => σ (callB d m)) m := fun m => (show m ≤ callB d m by unfold callB; omega).trans (iσ _)
  induction x using WellFoundedLT.induction generalizing P k with
  | ind x ih =>
    obtain ⟨a,b⟩ := H P w ⟨x,r⟩ k (max k P.length) (le_max_left _ _) (le_max_right _ _)
    obtain ⟨cs,g,q⟩ := stopT_spec ⟨x,r⟩ r
    rw [run_stretch ⟨x,r⟩ k]
    generalize σ (max k P.length) = S at a b ⊢
    generalize k+t*stretch P ⟨x,r⟩ = K at a ⊢
    have key : ∀ (N : Pat) (rN : Ranked N), Raw.case N ≠ .M ∧ Raw.case N ≠ .del → Reaches R N → HasRankRaw N x → N.length ≤ S →
        runK t d N rN K ≤ hG (fun m => σ (callB d m)) (coneSeq R) x S := by
      intro N rN cs wN q b
      have hN := h.reached wN
      cases c : Raw.case N with
      | M => exact absurd c cs.1
      | del => exact absurd c cs.2
      | zero =>
        rw [(run_zero rN c K).2,hasRankRaw_unique q (.zero c),hG_zero]; exact a
      | successor =>
        have e : rawStep N 0 = some N.dropLast := by simp [rawStep,c]
        obtain ⟨y,ry⟩ := (hN.child e).ranked
        obtain rfl := hasRankRaw_unique q (.succ c ry)
        have ly := lt_add_one y
        rw [(run_next rN ⟨y,ry⟩ (by rw [c]; decide) (rstep_succ c K)).2,hG_succ]
        refine (ih y ly (wN.trans (.call ⟨0,e⟩)) ry (K+1) (ly.le.trans hx0)).trans ((hG_both F mg ig (x:=y) (ly.le.trans hx0)).1 (mσ ?_))
        rw [List.length_dropLast]; unfold callB
        exact max_le (by omega) (by omega)
      | limit =>
        have lx := limit_rank hN c q
        obtain ⟨Q,e,rQ,l⟩ := cone_call h wN c q K
        rw [(run_next rN ⟨_,rQ⟩ (by rw [c]; decide) (rstep_lim c e)).2,hG_limit lx (F.lt hx0 lx S)]
        refine (ih _ l (wN.trans (.call ⟨K,e⟩)) rQ (K+d) (l.le.trans hx0)).trans ?_
        have rows := call_rows c e
        have p := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 2 > 0) (Nat.succ_le_succ a)) (Nat.succ_le_succ b)
        simp only [Nat.succ_eq_add_one] at p
        refine ((hG_both F mg ig (x:=coneSeq R x K) (l.le.trans hx0)).1 (mσ (show _ ≤ callB d S from ?_))).trans ?_
        · unfold callB; exact max_le (by omega) (by omega)
        · refine (hG_both F mg ig (x:=coneSeq R x S) ((F.lt hx0 lx S).le.trans hx0)).2 _ _ ?_
          have := odown_seq (j:=0) (k:=σ (callB d S)) F hx0 lx (n:=K) (y:=coneSeq R x S) (by simpa using (F.mono hx0 lx).monotone a) (F.lt hx0 lx S) (Nat.zero_le _)
          simpa using this
    exact key _ _ cs (w.trans g) q b

/-- **Such a bound exists**, one for all valid ranked tapes: for each number of rows there are finitely many. It is not computed. -/
theorem stretch_bound (t : ℕ) : ∃ σ : ℕ → ℕ, Monotone σ ∧ (∀ m, m ≤ σ m) ∧ ∀ Q, Valid Q → ∀ (q : Ranked Q) (k m : ℕ), k ≤ m → Q.length ≤ m →
    k+t*stretch Q q ≤ σ m ∧ (stopT Q q).length ≤ σ m := by
  classical
  let f : Pat → ℕ := fun Q => if q : Ranked Q then t*stretch Q q + (stopT Q q).length else 0
  have fin := finite_tapes
  let τ : ℕ → ℕ := fun L => (fin L).toFinset.sup f
  have mτ : Monotone τ := fun a b l => Finset.sup_mono fun Q m => by
    rw [Set.Finite.mem_toFinset] at m ⊢; exact ⟨m.1,m.2.trans l⟩
  refine ⟨fun m => m+τ m,fun a b l => add_le_add l (mτ l),fun m => Nat.le_add_right _ _,fun Q v q k m a b => ?_⟩
  have := Finset.le_sup (f:=f) ((fin m).mem_toFinset.mpr ⟨v,b⟩)
  have e : f Q = t*stretch Q q + (stopT Q q).length := dif_pos q
  change f Q ≤ τ m at this
  dsimp only
  omega

/-- **One step function for all roots**: the final counter when rules 2 and 5 raise the counter by `t`, rule 3 by 1, rule 4 by `d`. Existence only. -/
theorem run_upper_ex (t d : ℕ) : ∃ σ : ℕ → ℕ, Monotone σ ∧ (∀ m, m ≤ σ m) ∧ ∀ {P : Pat} {x : O} (_ : Root P) (r : HasRankRaw P x) (k : ℕ),
    runK t d P ⟨x,r⟩ k ≤ hG (fun m => σ (callB d m)) (coneSeq P) x (σ (max k P.length)) := by
  obtain ⟨σ,a,b,c⟩ := stretch_bound t
  exact ⟨σ,a,b,fun h r k => run_upper h r a b (fun Q w => c Q (h.reached w).valid) (.refl _) r k⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.hG_fO
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_upper
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_upper_ex
