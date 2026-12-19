import LogicUnity.CrossRepo.RealizeDirectResidual

/-!
# Invariance under cofinal sampling

Grouping consecutive transitions by any strictly increasing sequence
of stages preserves the algebraic limit, both operations, the critical
order, all its cuts and the map to the compact model.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit
namespace Series

structure Sampling (C B : Series) where
  r : ℕ → ℕ
  inc : StrictMono r
  block : ∀ i, B.f i = forward C.f (r i) (r (i+1) - r i)

namespace Sampling

variable {C B : Series} (S : C.Sampling B)

theorem length (i j : ℕ) : S.r i + (S.r (i+j) - S.r i) = S.r (i+j) :=
  Nat.add_sub_of_le (S.inc.monotone (Nat.le_add_right _ _))

theorem block_run (i j : ℕ) :
    forward B.f i j = forward C.f (S.r i) (S.r (i+j) - S.r i) := by
  induction j with
  | zero => rw [add_zero,Nat.sub_self,forward,forward]
  | succ j ih =>
    have a := S.inc.monotone (Nat.le_add_right i j)
    have b : S.r (i+j) < S.r (i+j+1) := S.inc (Nat.lt_succ_self (i+j))
    rw [forward,ih,S.block,←Nat.add_assoc,show S.r (i+j+1) - S.r i =
      S.r (i+j)-S.r i + (S.r (i+j+1)-S.r (i+j)) by omega,forward_split,S.length]

theorem compact (i : ℕ) : infinity B.f i = infinity C.f (S.r i) := by
  have t : Tendsto (fun j => S.r (i+j) - S.r i) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (S.r i + n)] with j b
    have a : i+j ≤ S.r (i+j) := S.inc.id_le _
    omega
  exact tendsto_nhds_unique (all_forward B.f i)
    (((all_forward C.f (S.r i)).comp t).congr' (Eventually.of_forall fun j => (S.block_run i j).symm))

theorem cone : Compatible (Bonds B.f) (fun i => C.put (S.r i)) := by
  intro i x
  change C.put _ (app (B.f i) x) = _
  rw [S.block]
  have t := C.consistent.advance (S.r i) (S.r (i+1)-S.r i) x
  rwa [S.length i 1] at t

theorem iso_exists : ∃! G : B.Space → C.Space,
    Preserves B.applyAt C.applyAt G ∧ ∀ i x, G (B.put i x) = C.put (S.r i) x :=
  B.colimit C.applyAt _ S.cone (fun _ _ _ => (C.apply_put _ _ _).symm)

noncomputable def send := S.iso_exists.choose

theorem send_put (i : ℕ) (x : Point) : S.send (B.put i x) = C.put (S.r i) x :=
  S.iso_exists.choose_spec.1.2 _ _

theorem sends_app : Preserves B.applyAt C.applyAt S.send := S.iso_exists.choose_spec.1.1

theorem sends_comp : Preserves B.product C.product S.send := by
  intro p q
  obtain ⟨i,x,y,rfl,rfl⟩ := B.together p q
  rw [product_put,send_put,send_put,send_put,product_put]

theorem sends_unit : S.send B.unit = C.unit := by rw [unit,send_put,put_top]

theorem bijective : Function.Bijective S.send := by
  constructor
  · intro p q e
    obtain ⟨i,x,y,rfl,rfl⟩ := B.together p q
    rw [send_put,send_put] at e
    exact congrArg _ (C.put_inj _ e)
  · intro p
    obtain ⟨i,x,rfl⟩ := C.covered p
    obtain ⟨y,t,_⟩ := C.consistent.push C.consistent (show i ≤ S.r i from S.inc.id_le i) x
    exact ⟨_,(S.send_put _ _).trans t⟩

theorem sends_completion (p : B.Space) : C.completion (S.send p) = B.completion p := by
  obtain ⟨i,x,rfl⟩ := B.covered p
  rw [send_put,completion_put,completion_put,S.compact]

include S in
theorem same_range : Set.range C.completion = Set.range B.completion := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := S.bijective.2 p
    exact ⟨_,(S.sends_completion q).symm⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,S.sends_completion p⟩

theorem levels_exists : ∃! G : B.Levels → C.Levels,
    StrictMono G ∧ ∀ i x, G (B.atLevel i x) = C.atLevel (S.r i) x := by
  refine order_colimit B.steps (fun i => C.atLevel (S.r i)) ?_ (fun _ => leg_mono _ _)
  intro i x
  apply C.label_inj
  rw [label_at,label_at]
  change C.put _ (edge (image (B.reg i) x)) = _
  rw [←edge_image]
  exact S.cone i _

noncomputable def levels := S.levels_exists.choose

theorem level_put (i x : ℕ) : S.levels (B.atLevel i x) = C.atLevel (S.r i) x :=
  S.levels_exists.choose_spec.1.2 _ _

theorem onto : Function.Surjective S.levels := by
  intro p
  obtain ⟨i,x,rfl⟩ := full _ p
  obtain ⟨y,t,_⟩ := (compatible C.steps).push (compatible _) (show i ≤ S.r i from S.inc.id_le i) x
  exact ⟨_,(S.level_put _ _).trans t⟩

noncomputable def orderIso : B.Levels ≃o C.Levels :=
  StrictMono.orderIsoOfSurjective S.levels S.levels_exists.choose_spec.1.1 S.onto

theorem sends_label (k : B.Levels) :
    S.send (B.label k) = C.label (S.levels k) := by
  obtain ⟨i,k,rfl⟩ := full _ k
  change S.send (B.label (B.atLevel i k)) = C.label (S.levels (B.atLevel i k))
  rw [label_at,level_put,label_at,send_put]

theorem sends_cut (k : B.Levels) (p : B.Space) :
    S.send (B.cut k p) = C.cut (S.levels k) (S.send p) := by
  rw [cut,sends_app,sends_label,cut]

theorem sampled_kernel (D : B.Diagonal) (p q : C.Space) :
    C.completion p = C.completion q ↔
    C.cut (S.levels D.firstInfinite) p = C.cut (S.levels D.firstInfinite) q := by
  obtain ⟨p,rfl⟩ := S.bijective.2 p
  obtain ⟨q,rfl⟩ := S.bijective.2 q
  rw [sends_completion,sends_completion,←sends_cut,←sends_cut,S.bijective.1.eq_iff,D.kernel]

end Sampling

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Sampling.block_run
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Sampling.compact
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Sampling.bijective
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Sampling.sends_completion
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Sampling.orderIso
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Sampling.sends_cut
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Sampling.sampled_kernel
