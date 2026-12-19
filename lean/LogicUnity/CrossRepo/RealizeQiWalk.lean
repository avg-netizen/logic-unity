import LogicUnity.CrossRepo.RealizeQiExpansion

/-!
# Executable chart and witness transport along every raw call path

The unmodified source is enough for all finite paths. A single optional
initial change of lining makes every top nonincreasing on the entire tree
of calls of bounded index, with exactly the same update algorithm.
-/

namespace LogicUnity.CrossRepo.RealizeQiTrace

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppMixedSuffix RawCallOrder RealizeQiSource
open RealizeClosedShifts RealizeDyadicLift AppDyadicCritical
open TriplesMeasureSeeds SubtleOmega CompletionLos ReflectionCertificates

def update (P : Pat) (D : Deck) (m : ℕ) : Deck :=
  match Raw.case P with
  | .limit => branch P D m
  | .M => transient P D
  | _ => truncate D

def trace (P : Pat) (D : Deck) : List ℕ → Deck
  | [] => D
  | m :: ms =>
    match rawStep P m with
    | none => D
    | some nextP => trace nextP (update P D m) ms

def line (P : Pat) : ℕ → Deck
  | 0 => source P
  | b+1 => push (orbitWord 2) (line P b)

theorem trace_append {P Q : Pat} {ms : List ℕ} (e : walk rawStep P ms = some Q)
    (D : Deck) (ks : List ℕ) :
    trace P D (ms ++ ks) = trace Q (trace P D ms) ks := by
  induction ms generalizing P D with
  | nil =>
    have : P=Q := Option.some.inj e
    subst Q
    rfl
  | cons m ms ih =>
    rw [walk] at e
    obtain ⟨R,h,g⟩ := Option.bind_eq_some_iff.mp e
    simp only [List.cons_append,trace,h]
    exact ih g _

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
variable (C : ComposeLaws E) (j : E.A)

def top (P : Pat) (D : Deck) := (interpret C j D).1 (P.length+1)

def Aligned (D : Deck) := ∀ i ≤ 1, (interpret C j D).1 i = kappa E j i

theorem line_spec {P : Pat} (v : Valid P) (b : ℕ) :
    Realized C j P (line P b) ∧ Aligned C j (line P b) ∧
    (interpret C j (line P b)).1 2 = kappa E j (b+2) := by
  induction b with
  | zero =>
    refine ⟨initial C j v,?_,?_⟩
    · intro i _
      rw [line,source_eq]
    · rw [line,source_eq]
  | succ b ih =>
    have eq (i) : (interpret C j (line P (b+1))).1 i =
        E.act (uWord E j 2) ((interpret C j (line P b)).1 i) := by
      rw [← eval_orbit C j 2]
      exact E.crit_app _ _
    refine ⟨ih.1.push _,?_,?_⟩
    · intro i hi
      rw [eq,ih.2.1 i hi,orbit_shift,if_pos (by omega)]
    · rw [eq,ih.2.2,orbit_shift,if_neg (by omega)]

variable {C j} {P Q : Pat} {D : Deck}

theorem Realized.step (h : Realized C j P D) (lo : Aligned C j D)
    {m : ℕ} (run : rawStep P m = some Q) :
    Realized C j Q (update P D m) ∧
      (∀ i ≤ 2, (interpret C j (update P D m)).1 i = (interpret C j D).1 i) ∧
      (kappa E j (m+2) ≤ (interpret C j D).1 2 → top C j Q (update P D m) ≤ top C j P D) := by
  have nz : Raw.case P ≠ .zero := fun e => by simp [rawStep,e] at run
  have l := case_nonzero_size h.valid nz
  have trim : top C j P.dropLast (RealizeQiTrace.truncate D) < top C j P D := by
    apply h.mono
    rw [List.length_dropLast]
    omega
  unfold rawStep at run
  unfold update
  cases e : Raw.case P with
  | zero => contradiction
  | del | successor =>
    rw [e] at run
    by_cases z : m=0
    · have eq : P.dropLast = Q := by simpa [z] using run
      subst Q
      exact ⟨h.truncate l,fun _ _ => rfl,fun _ => trim.le⟩
    · simp [z] at run
  | M =>
    rw [e] at run
    by_cases z : m=0
    · have eq : M P = some Q := by simpa [z] using run
      obtain ⟨g,t,small⟩ := h.transient eq
      exact ⟨g,small,fun _ => t.le⟩
    · simp [z] at run
  | limit =>
    rw [e] at run
    obtain ⟨g,small,J,_,t,u⟩ := h.branch (m:=m) e run lo
    refine ⟨g,small,?_⟩
    intro bound
    unfold top
    rw [t,u]
    exact (E.act_strictMono _).monotone bound

theorem Realized.walk (h : Realized C j P D) (lo : Aligned C j D)
    {ms : List ℕ} (run : RawCallOrder.walk rawStep P ms = some Q) :
    Realized C j Q (trace P D ms) ∧
      (∀ i ≤ 2, (interpret C j (trace P D ms)).1 i = (interpret C j D).1 i) ∧
      ((∀ m ∈ ms, kappa E j (m+2) ≤ (interpret C j D).1 2) →
        top C j Q (trace P D ms) ≤ top C j P D) := by
  induction ms generalizing P D with
  | nil =>
    have : P=Q := Option.some.inj run
    subst Q
    exact ⟨h,fun _ _ => rfl,fun _ => le_rfl⟩
  | cons m ms ih =>
    rw [RawCallOrder.walk] at run
    obtain ⟨R,e,r⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨g,l,t⟩ := h.step lo e
    have low : Aligned C j (update P D m) := fun i hi => (l i (by omega)).trans (lo i hi)
    obtain ⟨f,l',t'⟩ := ih g low r
    rw [trace,e]
    refine ⟨f,fun i hi => (l' i hi).trans (l i hi),?_⟩
    intro b
    exact (t' (fun k hk => (b k (by simp [hk])).trans_eq (l 2 le_rfl).symm)).trans
      (t (b m (by simp)))

theorem walk_bounded (C : ComposeLaws E) (j : E.A) (v : Valid P) {ms : List ℕ}
    (run : walk rawStep P ms = some Q) (b : ℕ) (bd : ∀ m ∈ ms, m ≤ b) :
    Realized C j Q (trace P (line P b) ms) ∧
      top C j Q (trace P (line P b) ms) ≤ top C j P (line P b) := by
  obtain ⟨h,l,t⟩ := line_spec C j v b
  obtain ⟨g,_,u⟩ := h.walk l run
  exact ⟨g,u fun m hm => by rw [t]; exact (kappa_strictMono E j).monotone (by have := bd m hm; omega)⟩

theorem walk_all (C : ComposeLaws E) (j : E.A) (v : Valid P) {ms : List ℕ}
    (run : walk rawStep P ms = some Q) : Realized C j Q (trace P (source P) ms) :=
  ((initial C j v).walk (line_spec C j v 0).2.1 run).1

universe u
variable (H : Leveled) {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

noncomputable def wordAt := eval (compositions H) (gen H)

theorem word_lift (w : Code) :
    eval (compSystem H U) (gen H) w = wordAt H w := by
  induction w with
  | gen => rfl
  | app a b ha hb =>
    unfold wordAt at *
    rw [eval,eval,ha,hb]; rfl
  | comp a b ha hb =>
    unfold wordAt at *
    rw [eval,eval,ha,hb]; rfl

noncomputable def slotOf (w : Code) := cut (wordAt H w)
noncomputable def points (D : Deck) (i : ℕ) := seed (M:=U) (slotOf H (D.1 i))

theorem points_eq (D : Deck) :
    (interpret (compSystem H U) (gen H) D).1 = points H U D := by
  funext i
  simp only [interpret,Function.comp_apply,pin,word_lift]
  rfl

theorem certificate (h : Realized (compSystem H U) (gen H) P D) :
    Cert (imageSystem (IterUlt U)).toSys P (points H U D) := by
  have m := h.mono
  rw [points_eq] at m
  have low : StrictMono (slotOf H ∘ D.1) := fun _ _ l => (seed_strictMono U).lt_iff_lt.mp (m l)
  refine ⟨fun _ _ l _ => m l,?_⟩
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  have row := h.valid.rows i hi
  have eq : points H U D = seed (M:=U) ∘ (slotOf H ∘ D.1) := rfl
  rw [eq,←List.map_map]
  exact seed_fact (List.pairwise_map.mpr (row.increasing.imp fun h => low h))
    row.step_pos (by rw [List.length_map]; have := row.step_fits; omega)

theorem lifted_walk (v : Valid P) {ms : List ℕ} (run : walk rawStep P ms = some Q) :
    let D := trace P (source P) ms
    Realized (compSystem H U) (gen H) Q D ∧
      Cert (imageSystem (IterUlt U)).toSys Q (points H U D) := by
  have h := walk_all (compSystem H U) (gen H) v run
  exact ⟨h,certificate H U h⟩

end LogicUnity.CrossRepo.RealizeQiTrace

#print axioms LogicUnity.CrossRepo.RealizeQiTrace.trace_append
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.Realized.step
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.walk_bounded
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.walk_all
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.certificate
#print axioms LogicUnity.CrossRepo.RealizeQiTrace.lifted_walk
