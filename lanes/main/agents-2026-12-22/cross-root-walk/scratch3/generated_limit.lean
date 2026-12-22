section FromIncSum

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {E Y : Pat} {x y : O} {i n fuel : ℕ} {log : List Line}
variable {f : NONote} {s : Cnf} {u v : Expr} {v₁ : Letters}

theorem smallWR (hE : factorRows <+: E) (k : pickR f fuel = some Y)
    (q : Written E T F i v₁ (cnfVal F s)) (d : cnfSorted F ((none,f)::s)) (pos : 0 < f.repr) :
    Written E T F i (Y :: v₁.1,v₁.2) (cnfVal F ((none,f)::s)) := by
  obtain ⟨b,d0⟩ := pickR_sound k
  have m := cnfVal_lt_opow_succ F (α:=optExp F none f) d le_rfl
  rw [opow_add_one,cnfVal_cons] at m
  rw [cnfVal_cons]
  refine ⟨.cons ⟨b,.pre hE d0⟩ q.cost m,.inr ?_,q.past.small (small_lt_core f)⟩
  apply le_trans _ le_self_add
  have h1 : (1:O) ≤ f.repr := Order.one_le_iff_pos.mpr pos
  change (ω:O) ≤ (ω:O)^f.repr
  simpa using opow_le_opow_right omega0_pos h1

def writeSmallR (T : ℕ → Pat) : Cnf → Trial Letters
  | [] => ret ([],[])
  | (none,f)::s => (smallTrialR f).thenDo fun Y =>
      (writeSmallR T s).thenDo fun t => ret (Y :: t.1,t.2)
  | (some u,f)::s => (writeExprR T u).thenDo fun a =>
      (smallTrialR f).thenDo fun Y =>
        (writeSmallR T s).thenDo fun t => ret (putLetter a Y t)

theorem writeSmall_specR (g : Jumps T F) (n i : ℕ) : ∀ s : Cnf, lastSum s ≤ n → PrintSum i s →
    CleanSum F s → cnfSorted F s →
    ∃ r, Hits (writeSmallR T s) r ∧ Written (ceilingRows T n) T F i r (cnfVal F s)
  | [], _, _, _, _ => ⟨_,ret_hits _,Written.nil⟩
  | (none,f)::s, a, b, c, d => by
    obtain ⟨k,Y,r⟩ := pickR_total f
    have h : Hits (smallTrialR f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := writeSmall_specR g n i s a b.2 c (cnfSorted_tail d)
    rw [writeSmallR]
    exact ⟨_,h.next (g₂.next (ret_hits _)),
      smallWR (List.prefix_append _ _) r h₂ d b.1⟩
  | (some u,f)::s, a, b, c, d => by
    rw [lastSum,max_le_iff] at a
    obtain ⟨U,g₁,h₁⟩ := (write_spec_auxR g n (u.wt+1)).1 i u (by omega) a.1 b.1 c.1
    obtain ⟨k,Y,r⟩ := pickR_total f
    have h : Hits (smallTrialR f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := writeSmall_specR g n i s a.2 b.2 c.2 (cnfSorted_tail d)
    rw [writeSmallR]
    exact ⟨_,g₁.next (h.next (g₂.next (ret_hits _))),moreR h₁ r h₂ d⟩

end FromIncSum

section FromIncSame

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {U : Pat} {i : ℕ} {u v : Expr} {s : Cnf} {f : NONote}

theorem snoc_namedR (g : Jumps T F) {P : Pat} (k : describe (T 5) P = some (.move 0 u v s))
    (pos : 0 < f.repr) :
    ∃ c, Hits (nameHeadR T 0 u v (s ++ [(none,f)]) (lastStage (.move 0 u v s))) c ∧
      acceptsC T (lastStage (.move 0 u v s),c) = true ∧
      denotesC T (lastStage (.move 0 u v s),c) (headVal F 0 u v (s ++ [(none,f)])) ∧
      headVal F 0 u v (s ++ [(none,f)]) < height F := by
  obtain ⟨_,_,cl,_⟩ := describe_in g k
  obtain ⟨pr,cu,cv,cs,ss⟩ := cl
  obtain ⟨_,pu,pv,ps⟩ := described_printable g k
  have a : lastStage (.move 0 u v s) ≤ lastStage (.move 0 u v s) := le_rfl
  conv at a => lhs; rw [lastStage]
  simp only [max_le_iff] at a
  exact nameHead_hitsR g pu cu pv cv (printSum_snoc pos s ps) (cleanSum_snoc f s cs)
    ⟨allWF_snoc f s ss.1,chain_snoc g f s ps ss.2⟩ (proper_snoc g f pr) a.2.1 a.2.2.1
    (by rw [lastSum_snoc]; exact a.2.2.2) a.1

def trySR (P : Pat) (n : ℕ) (p q : Src) (e : SegE Unit) : Option CutAddr :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      (headZero w).bind fun h =>
        if cmpExpr h.1 (form p.term) = .eq ∧ cmpExpr h.2.1 (form q.term) = .eq then
          ((nameHeadR epsStep 0 h.1 h.2.1 (h.2.2 ++ [(none,wDigit e.ht)]) (lastStage w)).run n).map
            fun c => (lastStage w,c)
        else none
  else none

def bodySR (P : Pat) (n c : ℕ) : Option CutAddr :=
  trySR P n (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1)
    (SegE.ofNat (fun _ => ()) c.unpair.2.unpair.2 c.unpair.2.unpair.2)

theorem tryS_soundR {p q : Src} {n : ℕ} {e : SegE Unit} {P : Pat} {i : CutAddr} {x : O}
    (tg : Target P x) (h : trySR P n p q e = some i) : denotesC epsStep i x := by
  have g := epsilon_jump
  unfold trySR at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hd,hh,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := headZero_some hh
  by_cases d : cmpExpr hd.1 (form p.term) = .eq ∧ cmpExpr hd.2.1 (form q.term) = .eq
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨eu,ev⟩ := same_vals hw d.1 d.2
  obtain ⟨c',hit,_,dn,_⟩ := snoc_namedR g hw (wDigit_pos e.ht)
  obtain rfl := trial_value hit hc
  have rP := same_rank e lp lq hw eu ev
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

end FromIncSame
