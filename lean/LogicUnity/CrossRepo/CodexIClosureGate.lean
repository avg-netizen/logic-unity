import LogicUnity.CrossRepo.CodexSignedILastPrefixLimit

/-!
# What motion of the first gate costs

At a positive stage, with a last cut pinning the stage and no contact,
motion into the first gate's own double branch stretches every positive
vertex simultaneously. Replaying the stage at that same gate puts the
stretched vertices *strictly before* the gate. This iteration works without
a class-I assumption. It costs unbounded widths on pairs of positive
cores in each final interval before the first gate.
-/

namespace LogicUnity.CrossRepo.CodexIClosureGate

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreCofinalLift ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom ImageCoreSignedRestart
open GeminiClosureIPosCoreLastCut RoadClosureIHead Filter
open CodexSignedILastFirstGate CodexSignedILastMotion
open CodexSignedILastBases CodexSignedILastReplay CodexSignedILastBlowup
open CodexSignedILastGentle CodexSignedILastKey CodexSignedILastLock
open CodexSignedILastRooted CodexSignedILastRank CodexSignedILastPrefixWidth
open ImageCoreOrdinal

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b d p x y : Ω} {n : ℕ} {F : Finset Ω} {f : Ω → Ω}
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "O" => botI reg
local notation "S" => stageOneI reg
local notation "T" => stepUp reg S
local notation "K" => leastCoreI reg

variable (k : Gate reg a p)
include k

/-- In the image square, the cut must double the first vertex.
Otherwise both marked adjacent pairs stay adjacent, forcing the
middle of the square to be exactly two steps past its head. -/
theorem root (cp : Copy O F f) (u : Width reg 1 p (f p))
    (ia : a ∈ F) (all : ∀ i ≤ 4, run reg p i ∈ F) :
    p ≤ f a ∧ Width reg 1 (f a) (f p) := by
  have ip : p ∈ F := all 0 (by decide)
  have i1 := all 1 (by decide)
  have i2 := all 2 (by decide)
  have i3 := all 3 (by decide)
  have i4 := all 4 (by decide)
  have t : Fact [f p,f (run reg p 1),f (run reg p 2),f (run reg p 3),f (run reg p 4)] 2 :=
    (cp.2.2 _ _ (by simp [ip,i1,i2,i3,i4])).mp (k.square reg)
  have v : Fact [f a,f p,f (run reg p 1)] 1 :=
    (cp.2.2 _ _ (by simp [ia,ip,i1])).mp (k.mark.at_succ (run_cov reg p 0))
  have af : a ≤ f a := le_of_not_gt fun q =>
    (k.mark.lt.trans u.lt).not_ge (k.cut.cut v (by simp) ⟨_,by simp,q⟩ _ (by simp)).le
  suffices w : Width reg 1 (f a) (f p) from ⟨k.below reg u.lt.le af w,w⟩
  by_contra no
  have short {r s : Ω} (row : Fact [f a,r,s] 1) (deny : ¬Width reg 1 (f a) r) : r ⋖ s :=
    ⟨(triple_shape row).2,fun _ l j =>
      deny ⟨_,(le_of_not_gt ((run_cov reg r 0).2 l)).trans_lt j,row⟩⟩
  have upper := k.mark.trans (show Pin p (run reg p 2) from
    ⟨_,pivot_triple (k.square reg) (by simp) rfl⟩)
  have v' : Fact [f a,f (run reg p 2),f (run reg p 3)] 1 :=
    (cp.2.2 _ _ (by simp [ia,i2,i3])).mp (upper.at_succ (run_cov reg p 2))
  have h : Pin (f p) (f (run reg p 2)) := ⟨_,pivot_triple t (by simp) rfl⟩
  have e := CodexSignedILastRigid.rigid reg t (short v no)
    (short v' (fun w => no (w.tree_step ((pin_iff_width reg).mp h) (triple_shape v).1)))
  exact (CodexSignedILastClamp.raise reg k u t).gap.ne e.1.symm

/-- Replay the moved stage at the original gate. The two extra
successors in the replay support keep every stretched interval open. -/
theorem spread (move : CodexSignedILastMotion.Moves reg p) (dp : d < p)
    (F : Finset Ω) (lim : ∀ x ∈ F, x < S) :
    ∃ r, a < r ∧ d < r ∧ r < p ∧ PosCoreI r ∧
      ∃ g, PosCopy O F g ∧ (∀ x ∈ F, g x < p) ∧
        ∀ x ∈ F, a < x → PosCoreI x →
          PosCoreI (g x) ∧ Width reg 1 r (g x) ∧
          (run reg x 2 ∈ F → run reg (g x) 2 < g (run reg x 2)) := by
  let G : Finset Ω := runs reg F 4 ∪ (runs reg {p} 4 ∪ {a,S,T,run reg S 2})
  have ia : a ∈ G := by simp [G]
  have iS : S ∈ G := by simp [G]
  have iT : T ∈ G := by simp [G]
  have i2 : run reg S 2 ∈ G := by simp [G]
  have all (i) (l : i ≤ 4) : run reg p i ∈ G :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (runs_mem reg (by simp) l))
  have inc : runs reg F 4 ⊆ G := Finset.subset_union_left
  have sub : F ⊆ G := (subset_runs reg F 4).trans inc
  obtain ⟨f,cp,_,u⟩ := move G
  obtain ⟨af,e⟩ := root reg k cp u ia all
  have w := k.edge.map (posCopy_of_copy cp) (all 0 (by decide)) (by
    rintro (_|_|_|i) l
    exacts [iS,iT,i2,by omega])
  let J := runs reg (F.image f) 2
  have mem (x) (i : x ∈ F) (n) (l : n ≤ 2) : run reg (f x) n ∈ J :=
    runs_mem reg (Finset.mem_image_of_mem _ i) l
  have im (x) (i : x ∈ F) : f x ∈ J := mem _ i 0 (by decide)
  obtain ⟨r,l,rp,rc,g,z,v,m,n,_⟩ :=
    replay reg (max_lt k.mark.lt dp) k.pc (u.trans w) J (CodexSignedILastBlowup.room reg k.stage cp lim iS inc)
  obtain ⟨ar,dr⟩ := max_lt_iff.mp l
  refine ⟨r,ar,dr,rp,rc,g ∘ f,posCopy_comp le_rfl
    (posCopy_of_copy (copy_mono_subset cp sub)) im z,fun _ i => v _ (im _ i),?_⟩
  intro x i ax t
  have pin := (pins reg k.cut k.no k.link k.stage ax.le (lim _ i)).mpr t
  have h : Pin (f x) (f S) :=
    ⟨f T,(cp.2.2 _ _ (by simp [sub i,iS,iT])).mp (pin.at_succ (cov_step reg _))⟩
  have entry := (u.trans w).tree_step ((pin_iff_width reg).mp h)
    (af.trans_lt (cp.1 _ ia _ (sub i) ax))
  refine ⟨m _ (im _ i) h,n _ (im _ i) entry,?_⟩
  intro j
  have l := stretch reg k.cut k.no k.link k.stage cp (e.trans w) ia iS iT ax (lim _ i) t (sub i) (sub j)
  exact (run_le_of_map reg (a:=f x) (n:=2) (f:=g) (r:=g (f x))
    (fun i' h => z.1 _ (mem _ i _ h.le) _ (mem _ i _ h) (run_cov reg _ _).1) le_rfl).trans_lt
    (z.1 _ (mem _ i _ le_rfl) _ (im _ j) l)

/-- In any final interval before the first gate, motion requires
arbitrarily large widths with *both* endpoints positive. -/
theorem pairs (move : CodexSignedILastMotion.Moves reg p) (dp : d < p) (n : ℕ) :
    ∃ x y, a < x ∧ d < x ∧ x < p ∧ PosCoreI x ∧ y < p ∧ PosCoreI y ∧ Width reg (n+1) x y := by
  induction n with
  | zero =>
    have i : p ∈ ({p} : Finset Ω) := Finset.mem_singleton_self _
    obtain ⟨r,ar,dr,rp,rc,f,_,l,h⟩ := spread reg k move dp {p}
      (fun _ j => (Finset.mem_singleton.mp j).trans_lt k.edge.lt)
    have w := h _ i k.mark.lt k.pc
    exact ⟨r,f p,ar,dr,rp,rc,l _ i,w.1,w.2.1⟩
  | succ n ih =>
    obtain ⟨x,y,ax,_,xp,c,yp,t,w⟩ := ih
    let G := insert x (runs reg {y} (n+2))
    have ix : x ∈ G := Finset.mem_insert_self ..
    have j (i) (e : i ≤ n+2) : run reg y i ∈ G :=
      Finset.mem_insert_of_mem (runs_mem reg (by simp) e)
    have iy : y ∈ G := j 0 (by omega)
    have b (z) (m : z ∈ G) : z < S := by
      rcases Finset.mem_insert.mp m with u|u
      · exact u.trans_lt (xp.trans k.edge.lt)
      obtain ⟨v,l,i,_,rfl⟩ := mem_runs.mp u
      obtain rfl := Finset.mem_singleton.mp l
      exact run_below reg (yp.trans k.edge.lt) (fun _ => posCoreI_not_covBy reg k.stage) _
    obtain ⟨r,ar,dr,_,_,f,q,l,h⟩ := spread reg k move dp G b
    have z := h _ ix ax c
    have z' := h _ iy (ax.trans w.lt) t
    exact ⟨_,_,ar.trans z.2.1.lt,dr.trans z.2.1.lt,l _ ix,z.1,l _ iy,z'.1,
      CodexSignedILastWiden.raised reg q ix j (z'.2.2 (j 2 (by omega))) w⟩

theorem fixed (dp : d < p) (h : Pairs reg d p n) (v : SignedLimit b S U) :
    ∀ᶠ f in U.toFilter, f p = p := by
  by_contra t
  have mild (y) := CodexSignedILastPrefixWidth.suffix reg k dp h (x:=y)
  obtain ⟨x,y,_,dx,xp,c,yp,u,w⟩ :=
    pairs reg k (CodexSignedILastPrefixLimit.moves reg k mild v t) dp (n+1)
  exact h _ dx xp c _ yp u w

/-- Only a finite bound on widths of pairs of positive cores in
one interval below p is needed. -/
theorem through (dp : d < p) (h : Pairs reg d p n) :
    Covers (stepUp reg p) S := by
  by_contra n
  obtain ⟨F,_,lim,deny⟩ := (k.cut.denied_iff reg k.mark.lt.le).mp n
  let G := insert p (insert (stepUp reg p) F)
  obtain ⟨H,t,i⟩ := hull reg k.cut (F:=G) (by
    intro y j
    rcases Finset.mem_insert.mp j with e|j
    · exact k.mark.lt.le.trans_eq e.symm
    rcases Finset.mem_insert.mp j with e|j
    exacts [(k.mark.lt.trans (cov_step reg p).1).le.trans_eq e.symm,lim _ j])
  have sub : F ⊆ H := ((Finset.subset_insert ..).trans (Finset.subset_insert ..)).trans i
  obtain ⟨U,m⟩ := signedLimit_iff.mp (k.cut.covers reg)
  have fp : ∀ᶠ f in U.toFilter, f p = p :=
    fixed reg k dp h m
  obtain ⟨f,⟨c,l⟩,fp⟩ := ((m H).and fp).exists
  obtain ⟨g,r,o⟩ := CodexSignedILastFixed.splice reg k t (i (by simp [G]))
    (i (by simp [G])) (copy_param c (botI_le reg _)) l fp
  exact deny _ (copy_mono_subset r sub) (fun _ j => o _ (sub j))

theorem single (one : Single reg) (dp : d < p) (h : Pairs reg d p n) : S = K := by
  apply (CodexSignedILastFinalGate.few reg k.stage k.cut k.no k.link
    (p:=p) ⟨k.edge,fun _ t => (one _ _ t k.edge).le⟩ ?_).mpr (through reg k dp h)
  intro t
  obtain ⟨q,_,e,w⟩ := t {a} (by simpa using k.mark.lt)
  exact k.first _ (e _ (Finset.mem_singleton_self _)).le (w 1)

theorem through_zeta (c : PosCoreI d) (dp : d < p)
    (low : index p k.pc < index d c + zetaZero.{u}) : Covers (stepUp reg p) S := by
  obtain ⟨n,h⟩ := CodexSignedILastPrefixWidth.bounded reg k c low
  exact through reg k dp (n:=n) (fun _ l r t _ j _ => h _ l r t _ j)

theorem single_zeta (one : Single reg) (c : PosCoreI d) (dp : d < p)
    (low : index p k.pc < index d c + zetaZero.{u}) : S = K := by
  obtain ⟨n,h⟩ := CodexSignedILastPrefixWidth.bounded reg k c low
  exact single reg k one dp (n:=n) (fun _ l r t _ j _ => h _ l r t _ j)

#print axioms root
#print axioms spread
#print axioms pairs
#print axioms fixed
#print axioms through
#print axioms single
#print axioms through_zeta
#print axioms single_zeta

end LogicUnity.CrossRepo.CodexIClosureGate
