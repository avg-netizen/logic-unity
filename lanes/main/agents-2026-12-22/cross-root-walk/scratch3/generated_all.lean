section FromIncAll

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {up uq : Expr}
variable {U : Pat} {w : Expr}
local notation "εF" => (fun a : O => ε_ a)

theorem all_namedR {p q : Src} {P : Pat} (e : SegE (Option Src))
    (k : describe (epsStep 5) P = some w) :
    ∃ c, Trial.Hits (nameHeadR epsStep 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)
        (rootA w p q e)) c ∧
      denotesC epsStep (rootA w p q e,c)
        (headVal εF 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)) ∧
      headVal εF 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e) < height εF := by
  have g := epsilon_jump
  have ok := idxOf_ok (p:=p) (q:=q) k
  obtain ⟨cp,_,_⟩ := form_data g p.term
  obtain ⟨cq,_,_⟩ := form_data g q.term
  have dp : Digs (Printable 0) (ansSum (idxOf p q w) e) :=
    (digs_of_printable _ ok.print).add (incCnf_digs Lw_print e).mulOne
  have dc : Digs (Clean εF) (ansSum (idxOf p q w) e) :=
    (digs_of_clean _ ok.clean).add (incCnf_digs (fun i => (Lw_data i).1) e).mulOne
  have dn : Digs (fun x => lastStage x ≤ rootA w p q e) (ansSum (idxOf p q w) e) :=
    (digs_of_stage _ (ok.stage.trans (le_max_left _ _))).add
      (digs_of_stage (deltaCnf e)
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  obtain ⟨c,h,_,d,lt⟩ := nameHead_hitsR (n:=rootA w p q e) g (form_printable (Src.legal p)) cp
    (form_printable (Src.legal q)) cq (dp.print (ans_none ok.print e)) dc.clean
    (ans_spec ok.sorted e).1 (proper_gen ok.sorted e)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    dn.stage (Nat.zero_le _)
  exact ⟨c,h,d,lt⟩

def tryAR (P : Pat) (n : ℕ) (p q : Src) (e : SegE (Option Src)) : Option CutAddr :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      ((nameHeadR epsStep 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)
        (rootA w p q e)).run n).map fun c => (rootA w p q e,c)
  else none

def bodyAR (P : Pat) (n c : ℕ) : Option CutAddr :=
  tryAR P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (SegE.ofNat wdec c.unpair.2.unpair.2 c.unpair.2.unpair.2)

theorem tryA_soundR {p q : Src} {n : ℕ} {e : SegE (Option Src)} {P : Pat} {i : CutAddr} {x : O}
    (tg : Target P x) (h : tryAR P n p q e = some i) : denotesC epsStep i x := by
  unfold tryAR at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c',hit,dn,_⟩ := all_namedR (p:=p) (q:=q) e hw
  obtain rfl := trial_value hit hc
  have rP := all_rank e lp lq hw
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

end FromIncAll
