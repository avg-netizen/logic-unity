import LogicUnity.CrossRepo.RealizeProfiniteDensity
import LogicUnity.CrossRepo.RealizeQiProcess

/-!
# What the compact limit retains for the actual Qi schedules

A fast schedule preserves all profiles at each stage. Its promoted
images are dense but miss even the generator. A slow schedule also
has the full profinite colimit, although every compact leg has finite
image and no active regular profile is inherited in that image.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open LogicUnity.TrackA AppDyadicCritical RealizeDyadicApplication RealizeDyadicSlots
open RealizeClosedShifts (Active cut first_cut applyActive)
open RealizeOrbitSchedule Filter Topology

variable {H : Leveled}

def readActive (x : Active H) : Point := ⟨table x.val,coherent_table x.prop.1⟩

theorem regular_active (x : Active H) : Regular (readActive x) := regular_table x.prop.1

theorem render_active (x : Active H) : render (regular_active x) = x.val :=
  (closed _ H).ext x.prop.1 (fun n => render_table _ H n)

theorem read_app (x y : Active H) : readActive (applyActive x y) = app (readActive x) (readActive y) :=
  ext _ _ fun n => x.prop.1.table_product y.prop.1 n

theorem active_at (x : Active H) : At (readActive x) (level (cut x)) :=
  fun n => (RealizeQiComparison.cut_spec H x n).2

theorem singular_left {x y : Point} (s : ¬ Regular x) (r : Regular (app x y)) :
    app x y = top := by
  by_contra u
  obtain ⟨k,h⟩ := at_of_ne u
  have t := h (k+1)
  have v := mt (app_top_iff x y (k+1)).mpr (mt t.mp (Nat.not_succ_le_self _))
  classical

  unfold Regular at s
  push Not at s
  obtain ⟨B,g⟩ := s
  let P (a : ℕ) := ∃ m, width x m = a
  obtain ⟨j,e⟩ := Nat.findGreatest_spec (P:=P) (g (k+1)) ⟨k+1,rfl⟩
  obtain ⟨t,a⟩ := r j
  have m := width_mono x a.le
  rw [width_app] at m
  have z := (m.trans (width_mono y (Nat.le_findGreatest (P:=P) (g t) ⟨t,rfl⟩)))
  rw [e] at z
  have q := (width_full y _).mp (le_antisymm (width_le _ _) z)
  exact v (earlier y top (Nat.le_findGreatest (P:=P) (g (k+1)) ⟨k+1,rfl⟩) q)

variable (S : Scheme)

noncomputable def flow (i : ℕ) := readActive (S.step i)

theorem flow_regular (i : ℕ) : Regular (flow S i) := regular_active _

theorem flow_ne (i : ℕ) : flow S i ≠ top := (active_at (S.step i)).ne

theorem flow_top : Tendsto (flow S) atTop (𝓝 top) := by
  apply tends_iff_reads.mpr
  intro n
  filter_upwards [eventually_ge_atTop (start n)] with i h
  apply (active_at (S.step i) n).mpr
  apply start_mono.le_iff_le.mp
  rw [← (RealizeQiComparison.cut_spec S.H (S.step i) 0).1,
      (first_cut _).unique (S.step_crit i)]
  exact h.trans ((S.inc.id_le _).trans (S.point_mono.id_le _))

theorem flow_bounded : Bounded (flow S) ↔ S.Fast := by
  rw [←slot_cocone (flow_regular S)]
  have eq : (fun i => render (flow_regular S i)) = fun i => (S.step i).val :=
    funext (fun _ => render_active _)
  rw [eq]
  refine ⟨?_,fun a => ⟨S.settle a,fun i => (S.settle_closed a i).mono,S.settle_bond a⟩⟩
  rintro ⟨g,m,c⟩
  unfold Scheme.Fast
  by_contra! d
  obtain ⟨q,l⟩ := d
  have e (n) : g n (S.point (n+q)) = g 0 (S.point q) := by
    induction n with
    | zero => rw [zero_add]
    | succ n ih =>
      have r := c n (S.point (n+q))
      dsimp only at r
      rw [S.orbit,if_neg (not_lt.mpr (l n).le)] at r
      rw [show n+1+q=n+q+1 by omega,r,ih]
  let t := g 0 (S.point q) + 1
  have u := ((S.point_mono.id_le (t+q)).trans ((m t).id_le _)).trans_eq (e t)
  exact Nat.not_succ_le_self _ ((Nat.le_add_right t q).trans u)

theorem render_run (s i : ℕ) :
    render (prefix_regular s i (flow_regular S)) = S.run s i := by
  induction i with
  | zero => exact render_id
  | succ i ih =>
    change render ((regular_active (S.step (s+i))).comp (prefix_regular s i (flow_regular S))) = _
    rw [render_split (regular_active (S.step (s+i))) (prefix_regular s i (flow_regular S)),
        render_active,ih,Scheme.run]

theorem fast_limit (h : S.Fast) (s : ℕ) :
    infinity (flow S) s = readActive (S.into h s) := by
  apply ext
  intro n
  let k := mark n .gen
  obtain ⟨i,a,b⟩ := ((tends_iff_reads.mp (all_forward (flow S) s) n).and (S.eventual h s k)).exists
  rw [←a,←render_table (prefix_regular s i (flow_regular S)) S.H,render_run]
  exact congrArg (fun j => Proofs.III25.PositiveResidue (2^n) (undo j)) b

theorem flow_promote (h : S.Fast) (i : ℕ) (x : Active S.H) :
    readActive (S.promote h i x) = Legs (flow S) i (readActive x) := by
  rw [Legs,fast_limit S h]
  exact read_app _ _

theorem flow_missing : Dense (old (flow S)) ∧ IsMeagre (old (flow S)) ∧ gen ∉ old (flow S) := by
  have u : ¬ ∀ᶠ i in atTop, flow S i = top := fun e =>
    let ⟨i,t⟩ := e.exists
    flow_ne S i t
  exact ⟨old_dense_iff.mpr (flow_top S),old_meagre u,mt old_gen.mp u⟩

theorem slow_condition (h : ¬ S.Fast) (i : ℕ) : ¬ Regular (infinity (flow S) i) := by
  intro r
  have a := (infinity_cone (flow S)).along 0 i
  rw [zero_add] at a
  exact h ((flow_bounded S).mp ((bounded_iff _).mpr
    (a ▸ (r.comp (prefix_regular 0 i (flow_regular S))))))

theorem slow_old (h : ¬ S.Fast) :
    (old (flow S)).Countable ∧ ∀ x ∈ old (flow S), Regular x → x = top := by
  refine ⟨Set.countable_iUnion fun i => (finite_app (slow_condition S h i)).countable,?_⟩
  intro x e
  obtain ⟨i,y,rfl⟩ := Set.mem_iUnion.mp e
  exact singular_left (slow_condition S h i)

theorem process_boundary (H : Leveled) (D : RealizeQiTrace.Deck) (k : ℕ) :
    let f := flow (RealizeQiProcess.process H D k)
    Bounded f ∧ Dense (old f) ∧ Dense {x : Point | Regular x ∧ x ∉ old f} ∧ gen ∉ old f := by
  intro f
  have b : Bounded f := (flow_bounded _).mpr (RealizeQiProcess.speed H D k)
  have e : gen ∉ old f := (flow_missing _).2.2
  exact ⟨b,(flow_missing _).1,(missing_regular b (mt old_gen.mpr e)).2,e⟩

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.flow_bounded
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.fast_limit
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.flow_promote
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.slow_old
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.process_boundary
