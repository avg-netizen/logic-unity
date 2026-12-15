import LogicUnity.CrossRepo.AppDyadicFuel
import LogicUnity.CrossRepo.AppLiningShorten
import LogicUnity.CrossRepo.RawMinimalBadSpine

/-! A single dyadic witness controls every raw path with bounded E widths,
including arbitrary valid-prefix cuts. Numeric arguments need not agree
between different E moves along the path. -/
namespace LogicUnity.CrossRepo.AppDyadicBoundedPaths

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open RawBLPWellFormed RawCallOrder AppMixedSuffix AppSemanticCompletion
open QiEvaluator AppDyadicCritical AppDyadicOutputBound

structure Chart (H : Leveled) (B : ℕ) (P : Pat) where
  valid : Valid P
  pins : ℕ → ℕ
  mono : StrictMono pins
  words : List (canonicalAlgebra H).A
  rows : Rows (canonicalAlgebra H) pins P words
  cap : Capped (canonicalAlgebra H)
  last : words.getLast? = some cap.word
  top : cap.top = pins (P.length+1)
  lined : LinedC (canonicalAlgebra H) (pins 0) B (pins 1) (pins 2)

variable {H : Leveled} {B : ℕ} {P Q R : Pat}

private theorem capped_eq {x y : Capped (canonicalAlgebra H)}
    (ht : x.top=y.top) (hw : x.word=y.word) : x=y := by
  cases x
  cases y
  simp_all

private theorem last_exists {θ : ℕ → ℕ} {ws : List (canonicalAlgebra H).A}
    (rows : Rows (canonicalAlgebra H) θ P ws) (v : Valid P) :
    ∃ j, ws.getLast? = some j := by
  cases h : ws.getLast? with
  | some j => exact ⟨j,rfl⟩
  | none =>
    have eq := rows.length_eq
    rw [List.getLast?_eq_none_iff.mp h,List.length_nil] at eq
    have := v.base_len
    omega

theorem initial (H : Leveled) (v : Valid P) (hB : 0<B) :
    ∃ C : Chart H B P, C.cap.top = sig H (uL (B+P.length)) := by
  let A := canonicalAlgebra H
  let θ := AppSourceSupply.chart A generator B
  obtain ⟨ws,rows,mono,lining,cap⟩ := AppSourceSupply.realize_valid A generator v hB
  obtain ⟨j,jlast⟩ := last_exists rows v
  exact ⟨⟨v,θ,mono,ws,rows,⟨_,j,rows_last_crit_lt rows v mono jlast⟩,jlast,rfl,lining⟩,
    cap.trans (kappa_eq_F H _)⟩

def Move (B : ℕ) (R P : Pat) : Prop :=
  ∃ j Q, rawStep P j = some Q ∧ (Raw.case P = .limit → j+1 ≤ B) ∧ R <+: Q ∧ 2 ≤ R.length

theorem Chart.prefix (C : Chart H B P) (pre : Q <+: P) (v : Valid Q) :
    ∃ D : Chart H B Q, D.cap.top ≤ C.cap.top ∧ fuelKey D.cap ≤ fuelKey C.cap := by
  have len := pre.length_le
  rcases eq_or_lt_of_le len with eq|lt
  · cases pre.eq_of_length eq
    exact ⟨C,le_rfl,le_rfl⟩
  · have take : P.take Q.length = Q := (List.prefix_iff_eq_take.mp pre).symm
    have rows : Rows (canonicalAlgebra H) C.pins Q (C.words.take Q.length) :=
      by simpa only [take] using AppPartialCopy.take_rows C.rows len
    obtain ⟨j,jlast⟩ := last_exists rows v
    let cap : Capped (canonicalAlgebra H) :=
      ⟨C.pins (Q.length+1),j,rows_last_crit_lt rows v C.mono jlast⟩
    have down : cap.top < C.cap.top := C.top.symm ▸ C.mono (by omega)
    exact ⟨⟨v,C.pins,C.mono,_,rows,cap,jlast,rfl,C.lined⟩,down.le,
      (fuelKey_lt (Or.inl down)).le⟩

/-- Endpoint-preserving shortening is the only new algebraic input. -/
def CanShorten (H : Leveled) : Prop :=
  ∀ {c n m x y : ℕ}, 0<m → m≤n →
    LinedC (canonicalAlgebra H) c n x y → LinedC (canonicalAlgebra H) c m x y

theorem Chart.edge_semantic (C : Chart H B P) (short : CanShorten H)
    {j : ℕ} (run : rawStep P j = some Q) (fits : Raw.case P = .limit → j+1≤B) :
    ∃ D : Chart H B Q, D.cap.top ≤ C.cap.top ∧
      Relation.TransGen Capped.Below D.cap C.cap ∧ ∀ i≤2, D.pins i=C.pins i := by
  have vQ := raw_call_valid C.valid run
  have cut (eq : Q=P.dropLast) : ∃ D : Chart H B Q,
      D.cap.top ≤ C.cap.top ∧ Relation.TransGen Capped.Below D.cap C.cap ∧
          ∀ i≤2, D.pins i=C.pins i := by
    have len : Q.length < P.length := by
      have := C.valid.base_len
      rw [eq,List.length_dropLast]
      omega
    have take : Q = P.take Q.length := by simp [eq,List.dropLast_eq_take]
    have rows : Rows (canonicalAlgebra H) C.pins Q (C.words.take Q.length) :=
      by simpa only [← take] using AppPartialCopy.take_rows C.rows len.le
    obtain ⟨w,wl⟩ := last_exists rows vQ
    let cap : Capped (canonicalAlgebra H) :=
      ⟨C.pins (Q.length+1),w,rows_last_crit_lt rows vQ C.mono wl⟩
    have down : cap.top < C.cap.top := C.top.symm ▸ C.mono (by omega)
    exact ⟨⟨vQ,C.pins,C.mono,_,rows,cap,wl,rfl,C.lined⟩,down.le,.single (Or.inl down),fun _ _ => rfl⟩
  cases tag : Raw.case P with
  | zero => simp [rawStep,tag] at run
  | del =>
    by_cases h : j=0
    · exact cut (by simpa [rawStep,tag,h,eq_comm] using run)
    · simp [rawStep,tag,h] at run
  | successor =>
    by_cases h : j=0
    · exact cut (by simpa [rawStep,tag,h,eq_comm] using run)
    · simp [rawStep,tag,h] at run
  | limit =>
    have lining := short (Nat.succ_pos j) (fits tag) C.lined
    obtain ⟨Y,ψ,ws,parent,middle,child,call,mono,valid,rows,last,word,top,midtop,ct,ht,down,up,keep,_⟩ :=
      realize_limit_step C.valid tag C.rows C.mono C.last lining
    have eq : Y=Q := Option.some.inj (call.symm.trans run)
    subst Y
    have peq : parent = C.cap := capped_eq (top.trans C.top.symm) word
    have old : LinedC (canonicalAlgebra H) (ψ 0) B (ψ 1) (ψ 2) := by
      rw [keep 0 (by decide),keep 1 (by decide),keep 2 (by decide)]
      exact C.lined
    exact ⟨⟨valid,ψ,mono,ws,rows,child,last,ht,old⟩,
      (ct.trans (congrArg Capped.top peq)).le,
      (Relation.TransGen.single down).tail (peq ▸ up),keep⟩
  | M =>
    by_cases h : j=0
    · have call : M P = some Q := by simpa [rawStep,tag,h] using run
      obtain ⟨ψ,ws,parent,child,mono,valid,rows,last,word,top,ct,ht,down,keep,lined⟩ :=
        realize_M C.valid C.rows C.mono C.last call C.lined
      have peq : parent = C.cap := capped_eq (top.trans C.top.symm) word
      exact ⟨⟨valid,ψ,mono,ws,rows,child,last,ct,lined⟩,
        (ht.trans (congrArg Capped.top peq)).le,.single (peq ▸ down),keep⟩
    · simp [rawStep,tag,h] at run

theorem Chart.edge (C : Chart H B P) (short : CanShorten H)
    {j : ℕ} (run : rawStep P j = some Q) (fits : Raw.case P = .limit → j+1≤B) :
    ∃ D : Chart H B Q, D.cap.top ≤ C.cap.top ∧ fuelKey D.cap < fuelKey C.cap := by
  obtain ⟨D,le,path,_⟩ := C.edge_semantic short run fits
  have descent {x y : Capped (canonicalAlgebra H)}
      (h : Relation.TransGen Capped.Below x y) : fuelKey x<fuelKey y := by
    induction h with
    | single h => exact fuelKey_lt h
    | tail h e ih => exact ih.trans (fuelKey_lt e)
  exact ⟨D,le,descent path⟩

theorem Chart.move (C : Chart H B P) (short : CanShorten H) (step : Move B R P) :
    ∃ D : Chart H B R, D.cap.top ≤ C.cap.top ∧ fuelKey D.cap < fuelKey C.cap := by
  obtain ⟨j,Q,call,fits,pre,len⟩ := step
  obtain ⟨Y,top,key⟩ := C.edge short call fits
  have bp : base <+: R := List.prefix_of_prefix_length_le Y.valid.starts pre
    (by simpa [base] using len)
  obtain ⟨D,t,k⟩ := Y.prefix pre (Y.valid.prefix bp pre)
  exact ⟨D,t.trans top,k.trans_lt key⟩

theorem Chart.length_le_top (C : Chart H B P) : P.length+1 ≤ C.cap.top := by
  rw [C.top]
  have h (n : ℕ) : n ≤ C.pins n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have step : C.pins n < C.pins (n+1) := C.mono (Nat.lt_succ_self n)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih step)
  exact h _

theorem Chart.fuel_lt (C : Chart H B P) : fuelKey C.cap < 2^(C.cap.top+1) := by
  have pos := active_at_cap H C.cap.top C.cap.word C.cap.active
  have hp := Nat.two_pow_pos (C.cap.top+1)
  unfold fuelKey
  omega

/-- The same initial key bounds every finite path, without choosing the
future E parameters when choosing the root witness. -/
theorem Chart.path (short : CanShorten H) (w : ℕ → Pat)
    (C : Chart H B (w 0)) (n : ℕ) (steps : ∀ i<n, Move B (w (i+1)) (w i)) :
    ∃ D : Chart H B (w n), D.cap.top ≤ C.cap.top ∧ fuelKey D.cap+n ≤ fuelKey C.cap := by
  induction n with
  | zero => exact ⟨C,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨Y,top,budget⟩ := ih (fun i hi => steps i (by omega))
    obtain ⟨D,down,k⟩ := Y.move short (steps n (by omega))
    exact ⟨D,down.trans top,by omega⟩

theorem path_budget (H : Leveled) (short : CanShorten H) (hB : 0<B)
    (w : ℕ → Pat) (v : Valid (w 0)) (n : ℕ) (steps : ∀ i<n, Move B (w (i+1)) (w i)) :
    (w n).length+1 ≤ sig H (uL (B+(w 0).length)) ∧
      n < 2^(sig H (uL (B+(w 0).length))+1) := by
  obtain ⟨C,cap⟩ := initial H v hB
  obtain ⟨D,le,budget⟩ := C.path short w n steps
  exact ⟨cap ▸ D.length_le_top.trans le,cap ▸ (by have h := C.fuel_lt; omega)⟩

theorem dyadic_shortens (H : Leveled) : CanShorten H :=
  fun hm fit lining => AppLiningShorten.shorten (canonicalAlgebra H) hm fit lining

/-- Total F pays for depth and tape size throughout the whole tree
with E indices bounded by B, even after arbitrary valid-prefix cuts. -/
theorem path_budget_of_F (h : ∀ k, ∃ q, evalL q (uL k) ≠ 2^q) (hB : 0<B)
    (w : ℕ → Pat) (v : Valid (w 0)) (n : ℕ) (steps : ∀ i<n, Move B (w (i+1)) (w i)) :
    (w n).length+1 ≤ sig (leveled_of_F h) (uL (B+(w 0).length)) ∧
      n < 2^(sig (leveled_of_F h) (uL (B+(w 0).length))+1) :=
  path_budget _ (dyadic_shortens _) hB w v n steps

/-- A first-bad spine must keep requiring arbitrarily large E
indices. This quantifies over even the least possible opening index
for the next first-bad prefix, not just one deliberately large choice. -/
theorem first_bad_unbounded_required_width (h : ∀ k, ∃ q, evalL q (uL k) ≠ 2^q)
    (w : ℕ → Pat) (bad : ∀ n, RawMinimalBadSpine.FirstBad (w n))
    (B N : ℕ) (hB : 0<B) :
    ∃ i≥N, ¬ Move B (w (i+1)) (w i) := by
  by_contra! bound
  let tail : ℕ → Pat := fun i => w (N+i)
  have steps (i : ℕ) : Move B (tail (i+1)) (tail i) := by
    simpa only [tail,Nat.add_assoc] using bound (N+i) (by omega)
  let limit := 2^(sig (leveled_of_F h) (uL (B+(tail 0).length))+1)
  exact (Nat.lt_irrefl limit) (path_budget_of_F h hB tail (bad N).valid limit
    (fun i _ => steps i)).2

theorem raw_step_is_move {j : ℕ} (run : rawStep P j=some Q)
    (fits : Raw.case P = .limit → j+1≤B) (v : Valid P) : Move B Q P :=
  ⟨j,Q,run,fits,by simp,(raw_call_valid v run).base_len⟩

/-- All numerical evaluations at parameter at most B, at all
descendants reached with that width ceiling, share one F-entry
for their output bound and their literal evaluator fuel. -/
theorem controlled_output_of_F (h : ∀ k, ∃ q, evalL q (uL k) ≠ 2^q)
    (w : ℕ → Pat) (v : Valid (w 0)) (n : ℕ)
    (steps : ∀ i<n, Move B (w (i+1)) (w i)) {m : ℕ} (hm : 0<m) (fit : m≤B) :
    ∃ u, Computes (w n) m u ∧ 2^u ≤ sig (leveled_of_F h) (uL (B+(w 0).length)) ∧
      eval (2^(sig (leveled_of_F h) (uL (B+(w 0).length))+1)) (w n) m=some u := by
  let H := leveled_of_F h
  obtain ⟨C,cap⟩ := initial H v (hm.trans_le fit)
  obtain ⟨D,top,_⟩ := C.path (dyadic_shortens H) w n steps
  have pow : 2^(D.cap.top+1) ≤ 2^(sig H (uL (B+(w 0).length))+1) :=
    pow_le_pow_right₀ (by decide) (Nat.succ_le_succ (cap ▸ top))
  obtain ⟨u,run,lined⟩ := AppDyadicFuel.eval_lined fuelKey (fun rel => fuelKey_lt rel)
    D.cap (w n) D.pins D.words D.valid D.mono D.rows D.last D.top m hm
    (dyadic_shortens H hm fit D.lined) _ (D.fuel_lt.trans_le pow)
  have lb := lin_nat (canonicalAlgebra H) lined
  have bd : 2^u ≤ D.cap.top := by omega
  exact ⟨u,eval_sound run,bd.trans (cap ▸ top),run⟩

#print axioms Chart.edge_semantic
#print axioms path_budget_of_F
#print axioms first_bad_unbounded_required_width
#print axioms controlled_output_of_F

end LogicUnity.CrossRepo.AppDyadicBoundedPaths
