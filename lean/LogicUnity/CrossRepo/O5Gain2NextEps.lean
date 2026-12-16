import LogicUnity.CrossRepo.O4Gain2OpAction
import LogicUnity.CrossRepo.O5Gain2Level2

/-! Retain the kf leaf before exhausting the K′ redex. A single Lx then
allows arbitrarily many strict next-epsilon steps on the preceding reading. -/
namespace LogicUnity.CrossRepo.O5Gain2NextEps
open Ordinal Relation LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA3 (Zone)
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Roots)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0)
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot Lx P1 KP_lim)
open LogicUnity.CrossRepo.Gain2KPrimeLower (child)
open LogicUnity.CrossRepo.Gain2KPrimeRetained
open LogicUnity.CrossRepo.Gain2KPrimeProduct
open LogicUnity.CrossRepo.O3Gain2KidsAction
open LogicUnity.CrossRepo.O3Gain2Bound
open LogicUnity.CrossRepo.O4Gain2OpAction
private abbrev O := Ordinal.{0}

/-- Stop *before* taking the limit of the outer forest leaf. -/
theorem expose_kf (n : ℕ) : Red (iterLx (n+1)) (.unit (iterLx n) (.node .kf .nil)) := by
  intro c hf ho
  rw [iterLx_succ]
  let p := iterLx n
  let cf := c.unit p
  let cb := cf.mark .kf
  let cc := cb.copy .nil
  have own : cc.own = some 0 := by simp [cc,cb,cf,ZCtx.copy,ZCtx.mark,ZCtx.unit,hf]
  have fs : cc.fs = [⟨none,p⟩] := by simp [cc,cb,cf,ZCtx.copy,ZCtx.mark,ZCtx.unit,hf,ho]
  have s1 : Step0 (cc.plug P1) (cc.plug (.unit .nil (.req 0 .nil .nil))) := by
    apply (cc.unit .nil).mv
    have h := Term.Move.mark0 (gs := cc.fs) (F := ⟨cc.own,.nil⟩) (own := cc.own) (l := .nil)
    simpa [ZCtx.unit,own,Gain2KPrimePath.M,Term.X,Term.lift] using h
  have s2 : Step0 (cc.plug (.unit .nil (.req 0 .nil .nil)))
      (cc.plug (.unit .nil (.node .nil p))) := by
    apply (cc.unit .nil).mv
    have d : 0 < (cc.unit .nil).fs.length := by simp [ZCtx.unit,fs]
    simpa [ZCtx.unit,fs,p,iterLx_lift,Term.X] using
      (Term.Move.reqLeaf (own := cc.own) (i := (.nil : Forest)) d)
  have s3 : Step0 (cc.plug (.unit .nil (.node .nil .nil))) (cc.plug (.unit .nil .nil)) :=
    cc.lm 0 (.unitLeaf .nil .nil)
  have s4 : Step0 (cc.plug (.unit .nil .nil)) (cc.plug (.req 0 .nil .nil)) := by
    apply cc.mv
    simpa [own,Term.X] using (Term.Move.unit0 (fs := cc.fs) (own := cc.own) (i := .nil))
  have s5 : Step0 (cc.plug (.req 0 .nil .nil)) (cc.plug (.node .nil p)) := by
    apply cc.mv
    have d : 0 < cc.fs.length := by simp [fs]
    simpa [fs,p,iterLx_lift,Term.X] using
      (Term.Move.reqLeaf (own := cc.own) (i := (.nil : Items)) d)
  have s6 : Step0 (cb.plug (.copy .nil (.node .nil .nil))) (cb.plug (.copy .nil .nil)) :=
    cb.lm 0 (.copyLeaf .nil .nil)
  have s7 : Step0 (cb.plug (.copy .nil .nil)) (cb.plug (.node .nil p)) := by
    apply cb.mv
    simpa [cb,cf,ZCtx.mark,ZCtx.unit,ho,p,iterLx_lift,Term.X] using
      (Term.Move.copy (gs := c.fs) (F := ⟨c.own,p⟩) (own := cb.own) (b := .nil))
  have s8 : Step0 (cf.plug (.mark .kf (.node .nil .nil))) (cf.plug (.mark .kf .nil)) :=
    cf.lm 0 (.markLeaf .kf .nil)
  have s9 : Step0 (cf.plug (.mark .kf .nil)) (cf.plug (.node .kf p)) := by
    apply cf.mv
    simpa [cf,ZCtx.unit,ho,p,iterLx_lift,Term.X] using
      (Term.Move.mark0 (gs := c.fs) (F := ⟨c.own,p⟩) (own := cf.own) (l := .kf))
  exact (ReflTransGen.single s1).tail s2 |>.trans (red_node_iter n rfl (cc.unit .nil) .nil)
    |>.tail s3 |>.tail s4 |>.tail s5 |>.trans (red_node_iter n rfl cc .nil)
    |>.tail s6 |>.tail s7 |>.trans (red_node_iter n rfl cb .nil)
    |>.tail s8 |>.tail s9 |>.trans (red_node_iter n rfl cf .kf)

/-- Structural properties needed of the retained item, also true after kf. -/
structure Retained (p : Items) : Prop where
  lift : ∀ a d, p.lift a d = p
  erase : ∀ {z : Zone} (hz : z.under = .items) (c : ZCtx z) (i : Term z),
    ReflTransGen Step0 (c.plug (nodeItem hz i p)) (c.plug (nodeItem hz i .nil))

theorem retained_Lx (n : ℕ) : Retained (iterLx n) := ⟨iterLx_lift n,red_node_iter n⟩

theorem Retained.kf_leaf {p : Items} (h : Retained p) (c : ZCtx .items) (ho : c.own = none) :
    ReflTransGen Step0 (c.plug (.unit p .kf)) (c.plug (.unit p (.node .nil .nil))) := by
  let cf := c.unit p
  let cb := cf.mark .nil
  have a : Step0 (cf.plug .kf) (cf.plug (.mark .nil (.copy .nil (.node .nil p)))) := by
    apply cf.mv
    simpa [cf,ZCtx.unit,ho,h.lift,Term.X] using
      (Term.Move.kf (gs := c.fs) (F := ⟨c.own,p⟩) (own := cf.own))
  have b : Step0 (cb.plug (.copy .nil (.node .nil .nil))) (cb.plug (.copy .nil .nil)) :=
    cb.lm 0 (.copyLeaf .nil .nil)
  have d : Step0 (cb.plug (.copy .nil .nil)) (cb.plug (.node .nil p)) := by
    apply cb.mv
    simpa [cb,cf,ZCtx.mark,ZCtx.unit,ho,h.lift,Term.X] using
      (Term.Move.copy (gs := c.fs) (F := ⟨c.own,p⟩) (own := cb.own) (b := .nil))
  have e : Step0 (cf.plug (.mark .nil (.node .nil .nil))) (cf.plug (.mark .nil .nil)) :=
    cf.lm 0 (.markLeaf .nil .nil)
  have f : Step0 (cf.plug (.mark .nil .nil)) (cf.plug (.node .nil p)) := by
    apply cf.mv
    simpa [cf,ZCtx.unit,ho,h.lift,Term.X] using
      (Term.Move.mark0 (gs := c.fs) (F := ⟨c.own,p⟩) (own := cf.own) (l := .nil))
  exact (ReflTransGen.single a).trans (h.erase rfl (cb.copy .nil) .nil) |>.tail b |>.tail d
    |>.trans (h.erase rfl cb .nil) |>.tail e |>.tail f |>.trans (h.erase rfl cf .nil)

theorem Retained.kf {p : Items} (h : Retained p) : Retained (.unit p .kf) := by
  refine ⟨fun a d => by simp [Term.lift,h.lift],?_⟩
  intro z hz c i
  let ci := c.nodeI hz i
  have a : Step0 (ci.plug (.unit p (.node .nil .nil))) (ci.plug (.unit p .nil)) :=
    ci.lm 0 (.unitLeaf p .nil)
  have b : Step0 (ci.plug (.unit p .nil)) (ci.plug (.node p p)) := ci.mv .unit0
  exact (h.kf_leaf ci rfl).tail a |>.tail b |>.trans (h.erase rfl ci p)
    |>.tail (c.nodeLeaf0 hz i p) |>.trans (h.erase hz c i)

theorem read_kf_rep {p : Items} {x : O} (h : Retained p) (r : Read p x) (k : ℕ) :
    Read (Term.rep (fun i => .unit i .kf) k p) (nextEps^[k] x) := by
  induction k generalizing p x with
  | zero => exact r
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih h.kf (.red (fun c _ ho => h.kf_leaf c ho) r.unitLeaf)

noncomputable def jump (x : O) := ⨆ k : ℕ, nextEps^[k] x

theorem eps_strict (x : O) : StrictMono (fun k : ℕ => nextEps^[k] x) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (nextEps_spec _).1.1

theorem iter_lt_jump (x : O) (k : ℕ) : nextEps^[k] x < jump x :=
  (eps_strict x (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup _ (k+1))

theorem read_jump {n : ℕ} {x : O} (h : Read (iterLx n) x) : Read (iterLx (n+1)) (jump x) := by
  refine .red (expose_kf n) (.sup (fun k => nextEps^[2^k] x) ?_ fun k =>
    .red (fun c _ _ => .single (c.lm k (.unitLeaf (iterLx n) .kf)))
      (read_kf_rep (retained_Lx n) h (2^k)))
  exact Ordinal.iSup_le fun k => (eps_strict x (Nat.lt_two_pow_self (n := k))).le.trans
    (Ordinal.le_iSup (fun j => nextEps^[2^j] x) k)

theorem read_blocks (n j : ℕ) : Read (iterLx (n+1+j)) (jump^[j] N) := by
  induction j with
  | zero => exact read_N n
  | succ j ih => rw [Function.iterate_succ_apply']; exact read_jump ih

theorem read_iter (n k : ℕ) : Read (iterLx (n+2)) (nextEps^[k] N) :=
  (read_jump (read_N n)).weaken (iter_lt_jump _ _).le

theorem child_of_read {n : ℕ} {x : O} (h : Read (iterLx n) x) : x ≤ r (child n) := by
  have g : Good (slot .nil (iterLx n)) := child_good n
  have b := empty_box (g.down (peel g).to_reflTransGen).1
  refine (right_le_opow _ one_lt_omega0).trans ((right_le_opow _ one_lt_omega0).trans ?_)
  have a := mul_le_mul_left b ((ω:O) ^ (ω ^ x))
  rw [one_mul] at a
  exact a.trans (h.sound g)

theorem child_blocks (n j : ℕ) : jump^[j] N ≤ r (child (n+1+j)) :=
  child_of_read (read_blocks n j)

theorem child_next (n k : ℕ) : nextEps^[k] N < r (child (n+2)) :=
  (iter_lt_jump N k).trans_le (child_of_read (read_jump (read_N n)))

theorem power_lt_next : N ^ (ω ^ ω) < nextEps N :=
  power_lt_eps (nextEps_spec N).1.2 (nextEps_spec N).1.1

theorem power_lt_child (n : ℕ) : N ^ (ω ^ ω) < r (child (n+2)) :=
  power_lt_next.trans (child_next n 1)

theorem parent_blocks : (⨆ j : ℕ, jump^[j] N) ≤ r KPRoot := by
  refine Ordinal.iSup_le fun j => ?_
  have d : Step0 KPRoot (child (2^j)) := .lim j KP_lim
  have e : 2^j = (2^j-(j+1))+1+j := by have := Nat.lt_two_pow_self (n := j); omega
  rw [e] at d
  exact (child_blocks _ j).trans (parent_good.1.down (.single d)).2

theorem next_lt_parent (k : ℕ) : nextEps^[k] N < r KPRoot :=
  (iter_lt_jump _ _).trans_le ((Ordinal.le_iSup (fun j => jump^[j] N) 1).trans parent_blocks)

theorem calibration :
    (⨆ n, LevelReachOps.Λ n 0) < N ∧ N < N ^ (ω ^ ω) ∧ N ^ (ω ^ ω) < nextEps N ∧
    nextEps N < jump N ∧ jump N < (⨆ j : ℕ, jump^[j] N) ∧
    (⨆ j : ℕ, jump^[j] N) ≤ r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 :=
  ⟨O5Gain2Level2.sup_Λ_lt_N,(cut N_eps).2.mpr le_rfl,power_lt_next,iter_lt_jump N 1,
   (iter_lt_jump (jump N) 0).trans_le (Ordinal.le_iSup (fun j => jump^[j] N) 2),
   parent_blocks,parent_good.2⟩

#print axioms eps_strict
#print axioms iter_lt_jump
#print axioms read_jump
#print axioms read_blocks
#print axioms read_iter
#print axioms child_of_read
#print axioms child_blocks
#print axioms child_next
#print axioms power_lt_next
#print axioms power_lt_child
#print axioms parent_blocks
#print axioms next_lt_parent
#print axioms calibration
#print axioms expose_kf
#print axioms retained_Lx
#print axioms Retained.kf_leaf
#print axioms Retained.kf
#print axioms read_kf_rep
end LogicUnity.CrossRepo.O5Gain2NextEps
