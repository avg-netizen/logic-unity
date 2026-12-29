import LogicUnity.CrossRepo.CodexSignedILastSuccStage
import LogicUnity.CrossRepo.CodexSignedILastCount
import LogicUnity.CrossRepo.CodexSignedIFailure
import LogicUnity.CrossRepo.ImageCoreCrossingHeight
import LogicUnity.CrossRepo.GeminiClosureIPosStages

/-!
# Signed closure at cofinal cuts and the height of relative loss spectra
-/

namespace LogicUnity.CrossRepo.CodexIClosureMatrix

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

open ImageCoreCofinalLift
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
open GeminiClosureIPosCoreLastCut
open CodexSignedILastRank
open Ordinal ImageCoreOrdinal
open scoped Ordinal

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω}
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => stageJump reg

/-- Reflect at a cut whose loss fixes only the initial segment below d. -/
theorem predecessor (U : UnitLoss reg d t) (C : Cut t) (da : d ≤ a)
    (h : Fact [a,b,z] 1) (at' : a < t) (tz : t < z) (pa : p < a) :
    ∃ r, p < r ∧ r < a ∧ Fact [r,a,t] 1 := by
  have bt := C h (by simp) ⟨_,by simp,at'⟩ b (by simp)
  have w : Fact [a,b,t] 1 :=
    Cut.descend reg (xs:=[a,b]) C le_rfl tz.le (by simp [at',bt]) h
  obtain ⟨A,k,i,j⟩ := U.guard reg
  let F := insert p (insert a (insert b A))
  have sa : A ⊆ F := fun _ m => by simp [F,m]
  have low (x) (l : x ∈ F) : x < z := by
    simp only [F,Finset.mem_insert] at l
    rcases l with rfl|rfl|rfl|l
    exacts [pa.trans (at'.trans tz),at'.trans tz,bt.trans tz,(k _ l).trans_lt tz]
  obtain ⟨ab,bz⟩ := triple_shape h
  obtain ⟨f,Q,e,_⟩ := (triple_iff ab bz).mp h _ (by simp [F]) low
  have r := (Q.2.1 _ (by simp [F]) pa).symm.trans_lt (Q.1 _ (by simp [F]) _ (by simp [F]) pa)
  have m := (Q.1 _ (by simp [F]) _ (by simp [F]) ab).trans_eq e
  have u := j f (posCopy_mono_param da (posCopy_mono_subset Q sa))
  have s := Q.2.2 [a,b,t] 1 (by simp [F,i]) w
  simp only [List.map_cons,List.map_nil,e] at s
  exact ⟨_,r,m,Cut.descend reg (xs:=[f a,a]) C le_rfl u (by simp [m.trans at',at']) s⟩

/-- Count predecessors in any class closed under taking pin ancestors. -/
theorem sequence {P : Ω → Prop} (downP : Down P) (α : Ordinal.{u}) (f : Set.Iio α → Ω)
    (m : StrictMono f) (u : ∀ i, Cut (f i) ∧ UnitLoss reg d (f i))
    {a p : Subtype P} (h : Fact [a.val,b,z] 1) (w : Wide reg a.val b)
    (v : ∀ i, a.val < f i ∧ f i < z) (da : d < a.val) (pa : p < a) :
    position p + ω ^ (zetaZero.{u} + α) ≤ position a := by
  induction α using Ordinal.limitRecOn generalizing a b z p with
  | zero =>
    rw [add_zero]
    exact CodexSignedILastCount.count reg downP (Wide.depth_zetaZero reg w) pa
  | add_one α ih =>
    let top : Set.Iio (α+1) := ⟨α,Order.lt_succ α⟩
    let I : Set.Iio α → Set.Iio (α+1) := fun i => ⟨i.1,(show i.val < α from i.2).trans (Order.lt_succ α)⟩
    have j : StrictMono I := fun _ _ l => l
    rw [← add_assoc]
    refine accumulate_opow pa ?_
    intro x xa
    obtain ⟨r,e,i,t⟩ := predecessor reg (u top).2 (u top).1 da.le h (v top).1 (v top).2
      (max_lt da (show x.val < a.val from xa))
    have bt := (u top).1 h (by simp) ⟨_,by simp,(v top).1⟩ b (by simp)
    have wide := Wide.some reg t (w.le.trans bt.le)
    let R : Subtype P := ⟨r,downP (show Pin r a.val from ⟨_,t⟩) a.property⟩
    exact ⟨R,i,ih (a:=R) (p:=x) (f ∘ I) (m.comp j) (fun o => u (I o)) t wide
      (fun o => ⟨i.trans (v (I o)).1,m (show I o < top from o.2)⟩) (max_lt_iff.mp e).1 (max_lt_iff.mp e).2⟩
  | limit α l ih =>
    have W := (Ordinal.isNormal_add_right (position p)).comp
      ((Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω)).comp
        (Ordinal.isNormal_add_right zetaZero))
    apply (W.le_iff_forall_le l).mpr
    intro β k
    let I : Set.Iio β → Set.Iio α := fun i => ⟨i.1,(show i.val < β from i.2).trans k⟩
    have j : StrictMono I := fun _ _ s => s
    exact ih β k (f ∘ I) (m.comp j) (fun o => u (I o)) h w (fun o => v (I o)) da pa

def Span (d a z : Ω) := {t | a < t ∧ t < z ∧ Cut t ∧ UnitLoss reg d t}

noncomputable def spanType (d a z : Ω) : Ordinal.{u} :=
  Ordinal.type ((· < ·) : Span reg d a z → Span reg d a z → Prop)

theorem head {P : Ω → Prop} (downP : Down P) {a p : Subtype P}
    (h : Fact [a.val,b,z] 1) (w : Wide reg a.val b) (da : d < a.val) (pa : p < a) :
    position p + ω ^ (zetaZero.{u} + spanType reg d a.val z) ≤ position a := by
  let r := ((· < ·) : Span reg d a.val z → Span reg d a.val z → Prop)
  let f : Set.Iio (spanType reg d a.val z) → Ω := fun t => (Ordinal.enum r t).1
  exact sequence reg downP _ f (fun _ _ l => Ordinal.enum_lt_enum.mpr l)
    (fun i => (Ordinal.enum r i).2.2.2) h w
    (fun i => ⟨(Ordinal.enum r i).2.1,(Ordinal.enum r i).2.2.1⟩) da pa

theorem ancestors (h : Fact [a,b,z] 1) (w : Wide reg a b) (da : d < a) (t : Pin r a) :
    ω ^ (zetaZero.{u} + spanType reg d a z) ≤ depth a :=
  le_add_self.trans (head reg (down a) (p:=⟨r,.inr t⟩) (a:=⟨a,.inl rfl⟩) h w da t.lt)

theorem extracted (esc : EscapeAt S p) : ∃ v, Fact [p,v,S] 1 ∧ Wide reg p v := by
  obtain ⟨xs,l,x,s⟩ := escape_iff_single.mp esc
  have len := s.len
  have n := s.suitable.2
  let v := xs[l]'(by omega)
  have i : xs[l]? = some v := List.getElem?_eq_getElem (by omega)
  exact ⟨v,recurring_pivot s.often s.head i,CodexSignedIFailure.wideHead reg s.often s.head i⟩

/-- Up to and including the jump, every escape yields a positive head
of width at least one after each cut preceding the escaping head. -/
theorem early (c : CutLimit S) (ps : p < S) (esc : EscapeAt S p) (pj : p ≤ J)
    (ca : Cut a) (ap : a ≤ p) :
    ∃ q, a < q ∧ q ≤ p ∧ PosCoreI q ∧ ∃ y, Width reg 1 q y := by
  obtain ⟨v,_,w⟩ := extracted reg esc
  have sp : ¬Sparse p := fun u => sparse_cap u reg _ (w 1)
  have ap' := ap.lt_of_ne (fun e => sp (e ▸ (Cut.first ca).sparse))
  by_cases hp : PosCoreI p
  · exact ⟨p,ap',le_rfl,hp,v,w 1⟩
  have cp := GeminiClosureIPosStages.Iio_countable_of_le_stageOneI reg ps.le
  obtain ⟨_,_,_,all,_⟩ :=
    (escapeAt_head_dichotomy reg c ps esc).resolve_left (fun k => hp k.1)
  have m : ∀ t, t < S → PosCoreI t → t < p := by
    intro t ts pc
    by_contra! u
    exact (all t ts pc).not_ge (GeminiClosureIPosStages.posNext_le_of_posCoreI reg pc cp u)
  have ct (r) (rp : r ≤ p) : (Set.Iio r).Countable :=
    cp.mono (show Set.Iio r ⊆ Set.Iio p from fun _ i => lt_of_lt_of_le i rp)
  have lift (r) (rp : r < p) : posNext (stepUp reg r) < S := by
    have k := cov_step reg r
    have u : stepUp reg r < p := (le_of_not_gt (k.2 rp)).lt_of_ne
      (fun e => (w 0).pin.no_prev r (e ▸ k))
    exact posNext_lt_of_lt_stageJump reg (u.trans_le pj)
  have first := CodexSignedILastSuccStage.afterCut reg ca (ct _ ap)
  let M := {t : Ω | t < S ∧ PosCoreI t}
  have upper : ∀ t ∈ M, t ≤ p := fun _ i => (m _ i.1 i.2).le
  obtain ⟨t,pc,ub,min⟩ := GeminiClosureIPosStages.exists_sup_posCoreI M
    ⟨_,lift _ ap',first⟩ (fun _ i => i.2) ⟨p,upper⟩
  have tp := m t ((min p upper).trans_lt ps) pc
  have step (r) (rp : r ≤ p) : r < posNext (stepUp reg r) :=
    (cov_step reg r).1.trans_le (posNext_spec reg (CodexSignedILastSuccStage.counted reg (ct _ rp))).1
  have at' := (step _ ap).trans_le (ub _ ⟨lift _ ap',first⟩)
  by_contra! no
  have new : PosCoreI (posNext (stepUp reg t)) := by
    have st := cov_step reg t
    refine CodexSignedILastSuccPositive.positive reg
      (CodexSignedILastSuccStage.counted reg (ct _ tp.le))
      ⟨ca,sparse_covBy st,at'.trans st.1,?_⟩
    intro q aq qd r y z _ tr
    rcases aq.eq_or_lt with e|s
    · exact (Cut.first ca).sparse.triple_covBy (show Fact [a,y,z] 1 by rwa [e])
    have qt := le_of_not_gt fun u => st.2 u qd
    have qpc := core_of_reach (r.trim qt st.1.le) pc
    refine ⟨(triple_shape tr).2,?_⟩
    intro b yb bz
    have rise := le_of_not_gt ((cov_step reg y).2 yb)
    exact no _ s (qt.trans tp.le) qpc y ⟨z,rise.trans_lt bz,tr⟩
  exact (step _ tp.le).not_ge (ub _ ⟨lift _ tp,new⟩)

/-- A wide escaping head pays the ζ₀ depth bound before counting
any of the unit losses. Every reflected predecessor is itself wide. -/
theorem late (esc : EscapeAt S p) :
    O < p ∧ ∀ d < p, ω ^ (zetaZero.{u} + spanType reg d p S) ≤ depth p := by
  obtain ⟨v,h,w⟩ := extracted reg esc
  obtain ⟨x,px,_,e⟩ := (w 1).incoming ∅ (by simp)
  exact ⟨(botI_le reg x).trans_lt px,fun _ dp => ancestors reg h w dp e.pin⟩

/-- Losses fixing the jump occur at cuts cofinally in the stage. -/
theorem cofinal (c : CutLimit S) (js : J < S) (qs : q < S) :
    ∃ t, q < t ∧ t < S ∧ Cut t ∧ UnitLoss reg J t := by
  obtain ⟨a,as',i,ca⟩ := c {J,q} (by simp [js,qs])
  have ja := i _ (Finset.mem_insert_self ..)
  have qa : q < a := i _ (by simp)
  have count := GeminiClosureIPosStages.Iio_countable_of_le_stageOneI reg js.le
  have eq := posNext_stageJump_eq_of_posCoreI reg (c.positive reg (signed_stage_cofinal reg))
  obtain ⟨t,at',ti,l⟩ := loss_cofinal reg count (as'.trans_eq eq.symm)
  have u : UnitLoss reg a t := by
    intro v
    apply l
    intro F k
    obtain ⟨f,m,b⟩ := v F k
    exact ⟨f,posCopy_mono_param ja.le m,b⟩
  exact ⟨t,qa.trans_le at',ti.trans_eq eq,Cut.unit_after reg ca u at',l⟩

/-- Each late head has cofinally many wide predecessors. Their terminal
points can simultaneously be required to exceed any fixed lower roof. -/
theorem reflects (c : CutLimit S) (esc : EscapeAt S p) (jp : J < p)
    (xp : x < p) (qs : q < S) :
    ∃ r t, x < r ∧ J < r ∧ r < p ∧ q < t ∧ t < S ∧ Cut t ∧ UnitLoss reg J t ∧
      Fact [r,p,t] 1 ∧ Wide reg r p := by
  obtain ⟨v,h,w⟩ := extracted reg esc
  obtain ⟨pv,vs⟩ := triple_shape h
  obtain ⟨t,k,ts,ct,u⟩ := cofinal reg c (jp.trans (pv.trans vs)) (max_lt vs qs)
  obtain ⟨vt,qt⟩ := max_lt_iff.mp k
  obtain ⟨r,e,rp,f⟩ := predecessor reg u ct jp.le h (pv.trans vt) ts (max_lt xp jp)
  exact ⟨r,t,(max_lt_iff.mp e).1,(max_lt_iff.mp e).2,rp,qt,ts,ct,u,f,
    Wide.some reg f (w.le.trans vt.le)⟩

/-- Signed closure under the low width and high depth exclusions. -/
theorem closed (c : CutLimit S)
    (isol : ∀ p < J, PosCoreI p → ∀ y, ¬Width reg 1 p y)
    (small : ∀ p < S, J < p → (∀ x < p, ∃ r, x < r ∧ J < r ∧ Wide reg r p) →
      ∃ d < p, depth p < ω ^ (zetaZero.{u} + spanType reg d p S)) :
    S = K := by
  apply (c.signed_stage reg).mpr
  intro p ps esc
  rcases le_or_gt p J with pj|jp
  · obtain ⟨q,_,qp,pc,y,w⟩ := early reg c ps esc pj (cut_of_stopped (stopped_botI reg)) (botI_le reg _)
    exact isol q (posCoreI_lt_stageJump reg (qp.trans_lt ps) pc) pc y w
  obtain ⟨_,h⟩ := late reg esc
  obtain ⟨d,dp,l⟩ := small p ps jp (by
    intro x xp
    obtain ⟨r,_,xr,jr,_,_,_,_,_,_,w⟩ := reflects reg c esc jp xp ps
    exact ⟨r,xr,jr,w⟩)
  exact l.not_ge (h _ dp)

#print axioms ancestors
#print axioms early
#print axioms late
#print axioms reflects
#print axioms closed

end LogicUnity.CrossRepo.CodexIClosureMatrix
