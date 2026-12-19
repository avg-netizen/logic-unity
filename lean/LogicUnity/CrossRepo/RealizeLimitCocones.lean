import LogicUnity.CrossRepo.RealizeLimitEnd

/-!
# Every forward product converges in the compact algebra

Take an arbitrary ultrafilter of late stages. Its limiting legs form
a cocone. Every cocone converges along its own leg index and factors
through these legs. The limiting idempotent is forced by eventual
identity levels of the bonds, so changing the ultrafilter has no effect.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Filter Topology

def Cone (f a : ℕ → Point) := ∀ i, comp (a (i+1)) (f i) = a i

variable {f a : ℕ → Point}

theorem Cone.along (c : Cone f a) (s i : ℕ) :
    comp (a (s+i)) (forward f s i) = a s := by
  induction i with
  | zero => rw [forward,comp_top,add_zero]
  | succ i ih => rw [forward,←assoc,←add_assoc,c _,ih]

theorem Cone.increasing (c : Cone f a) (n : ℕ) :
    Monotone fun i => width (a i) n := by
  apply monotone_nat_of_le_succ
  intro i
  rw [←c i,width_comp]
  exact width_le _ _

theorem Cone.hold (c : Cone f a) (n : ℕ) {i j : ℕ} (l : i ≤ j)
    (e : width (a i) n = width (a j) n) : (a i).val n = (a j).val n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  have d := c.along i t
  exact (congrArg (fun p : Point => p.val n) d).symm.trans
    ((same_width_iff _ _ _).mp (by rw [d];exact e))

theorem Cone.converges (c : Cone f a) : ∃ A : Point, Tendsto a atTop (𝓝 A) := by
  classical
  apply limit_of_reads
  intro n
  let P (k) := ∃ i, width (a i) n = k
  obtain ⟨i,e⟩ := Nat.findGreatest_spec (P:=P) (width_le (a 0) n) ⟨0,rfl⟩
  refine ⟨(a i).val n,?_⟩
  filter_upwards [eventually_ge_atTop i] with j l
  have b := Nat.le_findGreatest (P:=P) (width_le (a j) n) ⟨j,rfl⟩
  exact (c.hold n l (le_antisymm (c.increasing n l) (b.trans_eq e.symm))).symm

noncomputable def endpoint (c : Cone f a) := c.converges.choose

theorem Cone.tends (c : Cone f a) : Tendsto a atTop (𝓝 (endpoint c)) :=
  c.converges.choose_spec

theorem Cone.factor {l : ℕ → Point} {F : Filter ℕ} [F.NeBot] (h : F ≤ atTop)
    (u : ∀ i, Tendsto (fun n => forward f i (n-i)) F (𝓝 (l i)))
    (c : Cone f a) (s : ℕ) : comp (endpoint c) (l s) = a s := by
  have p : Tendsto (fun n => comp (a n) (forward f s (n-s))) F (𝓝 (comp (endpoint c) (l s))) :=
    cont_comp.continuousAt.tendsto.comp ((c.tends.mono_left h).prodMk_nhds (u s))
  refine tendsto_nhds_unique p (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [(eventually_ge_atTop s).filter_mono h] with n e
  have v := c.along s (n-s)
  rwa [Nat.add_sub_of_le e] at v

variable (f) (U : Ultrafilter ℕ)

noncomputable def late (s : ℕ) := lim U fun n => forward f s (n-s)

theorem tends_late (s : ℕ) :
    Tendsto (fun n => forward f s (n-s)) (U : Filter ℕ) (𝓝 (late f U s)) :=
  tends_lim _ _

variable {U} (u : (U : Filter ℕ) ≤ atTop)

include u in
theorem late_cone : Cone f (late f U) := by
  intro s
  have p : Tendsto (fun n => comp (forward f (s+1) (n-(s+1))) (f s)) (U : Filter ℕ)
      (𝓝 (comp (late f U (s+1)) (f s))) :=
    cont_comp.continuousAt.tendsto.comp ((tends_late f U (s+1)).prodMk_nhds tendsto_const_nhds)
  refine tendsto_nhds_unique p ((tends_late f U s).congr' ?_)
  filter_upwards [(eventually_ge_atTop (s+1)).filter_mono u] with n b
  have e := forward_split f s 1 (n-(s+1))
  rw [show 1+(n-(s+1)) = n-s by omega,show forward f s 1 = f s by rw [forward,forward,comp_top,add_zero]] at e
  exact e

variable {f}

theorem Cone.limit_factor {b : ℕ → Point} (c : Cone f a) (d : Cone f b)
    (e : ∀ i, comp (endpoint c) (b i) = a i) :
    comp (endpoint c) (endpoint d) = endpoint c := by
  have t : Tendsto (fun i => comp (endpoint c) (b i)) atTop (𝓝 (comp (endpoint c) (endpoint d))) :=
    cont_comp.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds d.tends)
  exact tendsto_nhds_unique t (by rw [show (fun i => comp (endpoint c) (b i)) = a from funext e];exact c.tends)

theorem commute_idem {x y : Point} (h : Idem x) (g : Idem y) :
    comp x y = comp y x := by
  rcases (idempotents _).mp h with rfl|⟨k,rfl⟩
  · rw [comp_top,top_comp]
  rcases (idempotents _).mp g with rfl|⟨l,rfl⟩
  · rw [comp_top,top_comp]
  rw [edge_comp,edge_comp,min_comm]

variable (f)

theorem late_idem : Idem (endpoint (late_cone f u)) :=
  (late_cone f u).limit_factor (late_cone f u) ((late_cone f u).factor u (tends_late f U))

include u in
theorem late_unique {V : Ultrafilter ℕ} (v : (V : Filter ℕ) ≤ atTop) : late f U = late f V := by
  have p := (late_cone f u).factor v (tends_late f V)
  have q := (late_cone f v).factor u (tends_late f U)
  have a := (late_cone f u).limit_factor (late_cone f v) p
  have b := (late_cone f v).limit_factor (late_cone f u) q
  have e := a.symm.trans ((commute_idem (late_idem f u) (late_idem f v)).trans b)
  funext i
  rw [←p i,e]
  exact (late_cone f v).factor v (tends_late f V) i

noncomputable def infinity := late f (Ultrafilter.exists_le (atTop : Filter ℕ)).choose

theorem infinity_cone : Cone f (infinity f) :=
  late_cone f (Ultrafilter.exists_le (atTop : Filter ℕ)).choose_spec

theorem infinity_tends (s : ℕ) :
    Tendsto (fun n => forward f s (n-s)) atTop (𝓝 (infinity f s)) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro V v
  rw [infinity,late_unique f (Ultrafilter.exists_le (atTop : Filter ℕ)).choose_spec v]
  exact tends_late f V s

theorem all_forward (s : ℕ) : Tendsto (forward f s) atTop (𝓝 (infinity f s)) := by
  have t := (infinity_tends f s).comp (tendsto_add_atTop_nat s)
  simpa only [Function.comp_def,Nat.add_sub_cancel] using t

noncomputable def cutoff := endpoint (infinity_cone f)

theorem cutoff_idem : Idem (cutoff f) :=
  late_idem f (Ultrafilter.exists_le (atTop : Filter ℕ)).choose_spec

theorem cutoff_at (n : ℕ) :
    (cutoff f).val n = 2^n ↔ ∀ᶠ i in atTop, (f i).val n = 2^n := by
  have t := tends_iff_reads.mp (infinity_cone f).tends n
  constructor
  · intro p
    filter_upwards [t] with i e
    have a : (infinity f i).val n = 2^n := e.trans p
    rw [←infinity_cone f i,comp_at_top] at a
    exact a.2
  · intro p
    obtain ⟨m,b⟩ := eventually_atTop.mp p
    obtain ⟨i,e,l⟩ := (t.and (eventually_ge_atTop m)).exists
    obtain ⟨j,g⟩ := (tends_iff_reads.mp (all_forward f i) n).exists
    exact e.symm.trans (g.symm.trans (forward_early (fun r h => b r (l.trans h))))

theorem full_iff : cutoff f = top ↔ Tendsto f atTop (𝓝 top) := by
  rw [tends_iff_reads]
  exact ⟨fun h n => (cutoff_at _ _).mp (by rw [h];rfl),
    fun h => ext _ _ (fun n => (cutoff_at _ _).mpr (h n))⟩

theorem bounded_iff : Bounded f ↔ Regular (infinity f 0) := by
  refine ⟨fun b => ?_,fun r => regular_limit_iff.mp ⟨_,r,all_forward f 0⟩⟩
  rw [tendsto_nhds_unique (all_forward f 0) (towards b 0)]
  exact leg_regular b 0

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Cone.converges
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.late_unique
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.all_forward
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.cutoff_at
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.full_iff
