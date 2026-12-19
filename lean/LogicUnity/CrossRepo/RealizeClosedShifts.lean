import LogicUnity.CrossRepo.RealizeDyadicApplication

/-!
# Pointwise closure of the faithful slot action

Close the actual functions under pointwise eventual agreement. The four
queries make application continuous on this closure. Finite composition
approximation gives closure under actual function composition as well.
-/

namespace LogicUnity.CrossRepo.RealizeClosedShifts

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical
open RealizeDyadicSlots RealizeDyadicApplication AppSourceSupply AppFiniteCriticalAction
open Filter

def Converges (H : Leveled) (a : ℕ → LTerm) (f : Map) :=
  ∀ i, ∀ᶠ n in atTop, f i = move H (a n) i

def Closed (H : Leveled) (f : Map) := ∃ a, Converges H a f

variable {H : Leveled} {a b c : ℕ → LTerm} {f g h : Map}

theorem word (H : Leveled) (t : LTerm) : Closed H (move H t) :=
  ⟨fun _ => t, fun _ => Eventually.of_forall fun _ => rfl⟩

theorem canonical (H : Leveled) (t : Canonical) : Closed H (slots H t) :=
  Quotient.inductionOn t (word H)

theorem Closed.mono (cf : Closed H f) : StrictMono f := by
  obtain ⟨a,ha⟩ := cf
  intro i j l
  obtain ⟨n,e,d⟩ := ((ha i).and (ha j)).exists
  rw [e,d]
  exact move_mono H _ l

theorem Converges.product (ha : Converges H a f) (hb : Converges H b g) :
    Converges H (fun n => .dot (a n) (b n)) (query f g) := by
  intro i
  filter_upwards [hb (start (level i)), ha (g (start (level i))),
    ha (mark (bound f g (level i)) .gen), hb (mark (bound f g (level i)) .gen)]
    with n e₀ e₁ e₂ e₃
  rw [←query_move]
  exact four_queries e₀ e₁ e₂ e₃

theorem Converges.table_eq (ha : Converges H a f) (k : ℕ) :
    ∀ᶠ n in atTop, table f k = evalL k (a n) := by
  filter_upwards [ha (mark k .gen)] with n e
  rw [←table_move H,table,table,e]

theorem Closed.product (cf : Closed H f) (cg : Closed H g) : Closed H (query f g) := by
  obtain ⟨_,ha⟩ := cf
  obtain ⟨_,hb⟩ := cg
  exact ⟨_, ha.product hb⟩

theorem of_finite (H : Leveled) (f : Map) (hf : ∀ N, ∃ g, Closed H g ∧ ∀ i ≤ N, f i = g i) :
    Closed H f := by
  have each (N : ℕ) : ∃ t, ∀ i ≤ N, f i = move H t i := by
    obtain ⟨g,⟨a,ha⟩,e⟩ := hf N
    have ev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (N+1), f i = move H (a n) i := by
      apply (Filter.eventually_all_finset _).mpr
      intro i hi
      filter_upwards [ha i] with n he
      rw [e i (by simp at hi; omega),he]
    obtain ⟨n,en⟩ := ev.exists
    exact ⟨a n,fun i hi => en i (by simp; omega)⟩
  choose t ht using each
  exact ⟨t,fun i => (eventually_ge_atTop i).mono fun n h => ht n i h⟩

theorem Closed.comp (cf : Closed H f) (cg : Closed H g) : Closed H (f ∘ g) := by
  obtain ⟨a,ha⟩ := cf
  obtain ⟨b,hb⟩ := cg
  apply of_finite
  intro N
  have ev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (N+1),
      f (g i) = move H (a n) (move H (b n) i) := by
    apply (Filter.eventually_all_finset _).mpr
    intro i _
    filter_upwards [ha (g i),hb i] with n e d
    rw [e,d]
  obtain ⟨n,en⟩ := ev.exists
  obtain ⟨w,hw⟩ := approximate_comp (algebra H) (Quotient.mk termSetoid (a n))
    (Quotient.mk termSetoid (b n)) N
  refine ⟨_,canonical H w,?_⟩
  intro i hi
  exact (en i (by simp; omega)).trans (hw i hi).symm

theorem unit (H : Leveled) : Closed H id := by
  let A := algebra H
  let j : A.A := Quotient.mk termSetoid .gen
  apply of_finite
  intro N
  have lo : N < kappa A j (N+1) :=
    lt_of_lt_of_le (Nat.lt_succ_self N) (kappa_strictMono A j |>.id_le _)
  refine ⟨_,canonical H (uWord A j (N+1)),?_⟩
  intro i hi
  exact (A.crit_fix _ _ (by rw [crit_uWord]; exact hi.trans_lt lo)).symm

theorem Closed.intertwines (cf : Closed H f) (cg : Closed H g) (i : ℕ) :
    query f g (f i) = f (g i) := by
  obtain ⟨a,ha⟩ := cf
  obtain ⟨b,hb⟩ := cg
  obtain ⟨n,p,e,d,w⟩ := (((ha.product hb) (f i)).and
    ((ha i).and ((ha (g i)).and (hb i)))).exists
  rw [p,d,e,w,move_app]

theorem Closed.ld (cf : Closed H f) (cg : Closed H g) (ch : Closed H h) :
    query f (query g h) = query (query f g) (query f h) := by
  obtain ⟨a,ha⟩ := cf
  obtain ⟨b,hb⟩ := cg
  obtain ⟨c,hc⟩ := ch
  funext i
  obtain ⟨n,p,q⟩ := (((ha.product (hb.product hc)) i).and
    (((ha.product hb).product (ha.product hc)) i)).exists
  rw [p,q,move_congr H (show Observes (.dot (a n) (.dot (b n) (c n))) _
    from fun k => dyadicLD k (a n) (b n) (c n))]

/-- The critical-point test is closed when the critical slot is specified. -/
def First (g : Map) (k : ℕ) : Prop := (∀ i < k, g i = i) ∧ k < g k

theorem First.unique {j k : ℕ} (a : First g j) (b : First g k) : j = k := by
  rcases lt_trichotomy j k with l|l|l
  · exact False.elim (a.2.ne (b.1 _ l).symm)
  · exact l
  · exact False.elim (b.2.ne (a.1 _ l).symm)

theorem first_of_ne (m : StrictMono f) (ne : f ≠ id) : ∃ j, First f j := by
  have e : ∃ i, i < f i := by
    by_contra! bad
    exact ne (funext fun i => le_antisymm (bad i) (m.id_le i))
  exact ⟨Nat.find e,fun i hi => le_antisymm (le_of_not_gt (Nat.find_min e hi))
    (m.id_le i),Nat.find_spec e⟩

theorem first_word (H : Leveled) (t : LTerm) : First (move H t) (start (sig H t)) :=
  ⟨move_fix H t,by rw [move_start]; exact start_mono (action_moves H t)⟩

theorem Converges.first {j : ℕ} (ha : Converges H a f) (hf : First f j) :
    ∀ᶠ n in atTop, start (sig H (a n)) = j := by
  have ev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (j+1), f i = move H (a n) i :=
    (Filter.eventually_all_finset _).mpr fun i _ => ha i
  filter_upwards [ev] with n en
  apply (first_word H (a n)).unique
  exact ⟨fun i hi => (en i (by simp; omega)).symm.trans (hf.1 i hi),
    hf.2.trans_eq (en j (by simp))⟩

theorem Closed.first_product (cf : Closed H f) (cg : Closed H g) {j : ℕ} (hg : First g j) :
    First (query f g) (f j) := by
  refine ⟨?_,by rw [cf.intertwines cg]; exact cf.mono hg.2⟩
  obtain ⟨a,ha⟩ := cf
  obtain ⟨b,hb⟩ := cg
  intro i hi
  obtain ⟨n,p,e,d⟩ := (((ha.product hb) i).and ((ha j).and (hb.first hg))).exists
  rw [p]
  apply move_fix
  rw [sig_app,←move_start,d,←e]
  exact hi

theorem Closed.table_range (cf : Closed H f) (n : ℕ) :
    0 < table f n ∧ table f n ≤ 2^n := by
  obtain ⟨a,ha⟩ := cf
  obtain ⟨m,e⟩ := (ha.table_eq n).exists
  rw [e]
  exact evalL_range n _

theorem Closed.table_product (cf : Closed H f) (cg : Closed H g) (n : ℕ) :
    table (query f g) n = value (2^n) (table f n) (table g n) := by
  obtain ⟨a,ha⟩ := cf
  obtain ⟨b,hb⟩ := cg
  obtain ⟨m,e,d,w⟩ := (((ha.product hb).table_eq n).and
    ((ha.table_eq n).and (hb.table_eq n))).exists
  rw [e,d,w]
  rfl

theorem Closed.ext (cf : Closed H f) (cg : Closed H g) (eq : ∀ n, table f n = table g n) :
    f = g := by
  obtain ⟨a,ha⟩ := cf
  obtain ⟨b,hb⟩ := cg
  funext i
  let n := level i
  let N := max (level (f i)) (level (g i))
  obtain ⟨k,p,q,e,d⟩ := ((ha i).and ((hb i).and
    ((ha.table_eq N).and (hb.table_eq N)))).exists
  have same := e.symm.trans ((eq N).trans d)
  have lo : action H (a k) n ≤ N := by
    apply le_trans _ (le_max_left ..)
    rw [p,move,level_mark]
  have hi : action H (b k) n ≤ N := by
    apply le_trans _ (le_max_right ..)
    rw [q,move,level_mark]
  have t := (act_of_table H (rfl : evalL N (a k) = evalL N (a k)) n lo).symm.trans
    (act_of_table H same n hi)
  rw [p,q,move,move]
  change mark (action H (a k) n) _ = mark (action H (b k) n) _
  rw [t,mark_eq]
  refine ⟨rfl,?_⟩
  change value _ (evalL _ (a k)) _ = value _ (evalL _ (b k)) _
  rw [agree_below same _ hi]

end LogicUnity.CrossRepo.RealizeClosedShifts

#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.comp
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.product
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.ld
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.intertwines
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.first_product
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.ext
