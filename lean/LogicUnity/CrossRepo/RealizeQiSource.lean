import LogicUnity.CrossRepo.RealizeClosedComposition
import LogicUnity.CrossRepo.RealizeDyadicLift

/-!
# A uniform compiler for the source rows of Qi patterns

No search for row witnesses. Start with a composition power on consecutive
orbit points. Insert all gaps by left application of shifts of the orbit.
The output term depends only on the row. Evaluate it in any embedding
algebra equipped with actual composition.
-/

namespace LogicUnity.CrossRepo.RealizeQiSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppMixedSuffix AppDyadicCritical
open RealizeDyadicSlots RealizeClosedShifts RealizeDyadicLift
open TriplesMeasureSeeds SubtleOmega CompletionLos ReflectionCertificates

inductive Code where
  | gen
  | app (a b : Code)
  | comp (a b : Code)
  deriving DecidableEq, Repr

def power : ℕ → Code
  | 0 => .gen
  | n+1 => .comp .gen (power n)

def orbitWord : ℕ → Code
  | 0 => .gen
  | n+1 => .app .gen (orbitWord n)

def insertGap (p : ℕ) (w : Code) : ℕ → Code
  | 0 => w
  | d+1 => .app (orbitWord p) (insertGap p w d)

def place : Row → ℕ → Code → Code
  | [], _, w => w
  | a :: xs, p, w => place xs (a+1) (insertGap p w (a-p))

def compile (r : Row × ℕ) := place r.1 0 (power (r.2-1))

def program (P : Pat) : List Code := P.map compile

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
variable (C : ComposeLaws E) (j : E.A)

def eval : Code → E.A
  | .gen => j
  | .app a b => E.app (eval a) (eval b)
  | .comp a b => C.comp (eval a) (eval b)

theorem eval_power (n : ℕ) : eval C j (power n) = C.power j n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,eval,ih]; rfl

theorem eval_orbit (n : ℕ) : eval C j (orbitWord n) = uWord E j n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbitWord,eval,ih]; rfl

theorem orbit_shift (p i : ℕ) :
    E.act (uWord E j p) (kappa E j i) = kappa E j (if i < p then i else i+1) := by
  induction p generalizing i with
  | zero => rw [if_neg (by omega : ¬i<0)]; rfl
  | succ p ih =>
    by_cases e : i < p+1
    · rw [if_pos e]
      exact E.crit_fix _ _ (by rw [crit_uWord]; exact kappa_strictMono E j e)
    · rw [if_neg e]
      cases i with
      | zero => omega
      | succ i =>
        rw [uWord,kappa,E.act_app,ih,if_neg (by omega : ¬i<p)]
        rfl

theorem place_gap {pre : Row} {w : Code} {l p m : ℕ} (d : ℕ)
    (pr : ∀ i ∈ pre, i < p)
    (r : RowActs E (eval C j w) ((pre ++ List.range' p m).map (kappa E j)) l) :
    RowActs E (eval C j (insertGap p w d)) ((pre ++ List.range' (p+d) m).map (kappa E j)) l := by
  induction d with
  | zero => exact r
  | succ d ih =>
    rw [insertGap,eval,eval_orbit]
    have a := rowActs_app E ih (uWord E j p)
    have low : (pre.map (kappa E j)).map (E.act (uWord E j p)) = pre.map (kappa E j) := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => by rw [Function.comp_apply,orbit_shift,if_pos (pr i hi)]
    have high : ((List.range' (p+d) m).map (kappa E j)).map (E.act (uWord E j p)) =
        (List.range' (p+(d+1)) m).map (kappa E j) := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp only [List.getElem_map,List.getElem_range']
        rw [orbit_shift,if_neg (by omega)]
        congr 1
        omega
    rw [List.map_append,List.map_append,low,high] at a
    rwa [List.map_append]

theorem place_row (xs : Row) :
    ∀ {pre : Row} {w : Code} {l p : ℕ}, xs.Pairwise (· < ·) →
      (∀ i ∈ pre, i < p) → (∀ i ∈ xs, p ≤ i) →
      RowActs E (eval C j w) ((pre ++ List.range' p xs.length).map (kappa E j)) l →
      RowActs E (eval C j (place xs p w)) ((pre ++ xs).map (kappa E j)) l := by
  induction xs with
  | nil => intro pre w l p _ _ _ r; simpa [place] using r
  | cons a xs ih =>
    intro pre w l p order pr xl r
    have pa := xl a (by simp)
    have h := place_gap C j (a-p) pr r
    rw [show p+(a-p)=a by omega,List.length_cons,List.range'_succ] at h
    rw [place,←List.singleton_append,←List.append_assoc]
    apply ih (List.pairwise_cons.mp order).2
    · intro i hi
      rcases List.mem_append.mp hi with m|m
      · exact (pr i m).trans_le (by omega)
      · simp at m; omega
    · exact fun i hi => (List.pairwise_cons.mp order).1 i hi
    · simpa only [List.append_assoc,List.singleton_append] using h

theorem compile_spec (r : Row × ℕ) (pos : 0 < r.2) (nz : 0 < r.1.length)
    (ord : r.1.Pairwise (· < ·)) :
    RowActs E (eval C j (compile r)) (r.1.map (kappa E j)) r.2 := by
  apply place_row C j r.1 (pre:=[]) (p:=0) (w:=power (r.2-1)) ord
    (by simp) (by simp)
  rw [List.nil_append,eval_power]
  refine ⟨⟨by simpa using nz,?_⟩,?_⟩
  · rw [List.getElem_map,List.getElem_range',C.power_crit]; rfl
  · intro i hi
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add,C.power_on_kappa]
    congr 1
    omega

theorem all_rows {P : Pat} (v : Valid P) :
    Rows E (kappa E j) P ((program P).map (eval C j)) := by
  have each : ∀ r ∈ P, RowActs E (eval C j (compile r)) (r.1.map (kappa E j)) r.2 := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have row := v.rows i hi
    exact compile_spec C j _ row.step_pos (by have := row.nontrivial; omega) row.increasing
  clear v
  induction P with
  | nil => exact .nil
  | cons r P ih => exact .cons (each r (by simp)) (ih (fun s hs => each s (by simp [hs])))

theorem prefix_program (P Q : Pat) : program (P ++ Q) = program P ++ program Q :=
  List.map_append

variable (H : Leveled)

theorem orbit_indices (n : ℕ) :
    kappa (system H) (gen H) n = start (sig H (uL n)) := by
  induction n with
  | zero =>
    exact (first_cut (gen H)).unique (first_word H .gen)
  | succ n ih =>
    rw [kappa,ih,uL]
    change move H .gen _ = _
    rw [move_start,sig_app]

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

noncomputable def actionSystem := lifted U (system H)

noncomputable def compSystem : ComposeLaws (actionSystem H U) where
  comp := compose
  act_comp := by
    intro a b x
    exact shift_comp U ((system H).act a) ((system H).act b)
      ((system H).act_strictMono a) ((system H).act_strictMono b) x
  crit_comp := by
    intro a b
    exact (congrArg (seed (M:=U)) ((compositions H).crit_comp a b)).trans
      ((seed_strictMono U).monotone.map_min)

noncomputable def chart (i : ℕ) := seed (M:=U) (start (sig H (uL i)))

theorem source_chart :
    chart H U = kappa (actionSystem H U) (gen H) := by
  funext i
  have e : kappa (actionSystem H U) (gen H) i =
      seed (M:=U) (kappa (system H) (gen H) i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [kappa,ih]; exact lift_seed U (system H) (gen H) _
  rw [e,orbit_indices]
  rfl

theorem source_valid {P : Pat} (v : Valid P) :
    StrictMono (chart H U) ∧
    Rows (actionSystem H U) (chart H U) P ((program P).map (eval (compSystem H U) (gen H))) ∧
    Cert (imageSystem (IterUlt U)).toSys P (chart H U) := by
  have m : StrictMono (kappa (system H) (gen H)) := kappa_strictMono _ _
  have mc : StrictMono (chart H U) := by rw [source_chart]; exact kappa_strictMono _ _
  refine ⟨mc,by rw [source_chart]; exact all_rows (compSystem H U) (gen H) v,
    ?_,?_⟩
  · exact fun _ _ h _ => mc h
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have row := v.rows i hi
    have eq : chart H U = seed (M:=U) ∘ kappa (system H) (gen H) := by
      funext x
      rw [Function.comp_apply,orbit_indices]; rfl
    rw [eq,←List.map_map]
    exact seed_fact (List.pairwise_map.mpr (row.increasing.imp fun h => m h))
      row.step_pos (by rw [List.length_map]; have := row.step_fits; omega)

end LogicUnity.CrossRepo.RealizeQiSource

#print axioms LogicUnity.CrossRepo.RealizeQiSource.compile_spec
#print axioms LogicUnity.CrossRepo.RealizeQiSource.all_rows
#print axioms LogicUnity.CrossRepo.RealizeQiSource.orbit_indices
#print axioms LogicUnity.CrossRepo.RealizeQiSource.compSystem
#print axioms LogicUnity.CrossRepo.RealizeQiSource.source_valid
