section FromAmounts

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {u₁ : Result} {v₁ : Letters}

theorem letterQ (p : Recorded E T F i u₁ x) (k : pickQ f fuel=some Y) :
    Here E (product u₁.1 Y) ((ω:O)^(x+f.repr)) := by
  obtain ⟨b,d⟩ := pickQ_sound k
  rw [opow_add,p.eps]
  exact ⟨p.block.mul b,p.readyAt.trans (ready_factor p.block p.front (.pre p.factor d))⟩

theorem moreQ (p : Recorded E T F i u₁ (u.val F)) (k : pickQ f fuel=some Y)
    (q : Written E T F i v₁ (cnfVal F s)) (d : cnfSorted F ((some u,f)::s)) :
    Written E T F i (putLetter u₁ Y v₁) (cnfVal F ((some u,f)::s)) := by
  have m := cnfVal_lt_opow_succ F (α:=optExp F (some u) f) d le_rfl
  rw [opow_add_one,cnfVal_cons] at m
  rw [cnfVal_cons]
  refine ⟨.cons (letterQ p k) q.cost m,.inr ?_,p.past.digit q.past p.eps f⟩
  apply le_trans _ le_self_add
  unfold optExp
  exact p.large.trans (p.eps.symm.trans_le (opow_le_opow_right omega0_pos le_self_add))

end FromAmounts

section FromAllMixed

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}
variable {ij kl : ℕ × ℕ}

def smallTrialQ (f : NONote) : Trial Pat := ⟨pickQ f,fun l h=>pickQ_mono l h⟩

mutual
  def writeExprQ (T : ℕ → Pat) : Expr → Trial Result
    | .seed => ret (factorRows,[])
    | .move i u v s => (writeExprQ T u).thenDo fun a=>
        (writeExprQ T v).thenDo fun b=>
          (writeSumQ T s).thenDo (recordR T i a b)
  def writeSumQ (T : ℕ → Pat) : Cnf → Trial Letters
    | [] => ret ([],[])
    | (none,_)::_ => Trial.fail _
    | (some u,f)::s => (writeExprQ T u).thenDo fun a=>
        (smallTrialQ f).thenDo fun Y=>
          (writeSumQ T s).thenDo fun t=>ret (putLetter a Y t)
end

theorem write_spec_auxQ (g : Jumps T F) (n m : ℕ) :
    (∀ i (u : Expr), u.wt<m → lastStage u≤n → Printable i u → Clean F u →
      ∃ r, Hits (writeExprQ T u) r ∧ Recorded (ceilingRows T n) T F i r (u.val F)) ∧
    (∀ i (s : Cnf), cnfWt s<m → lastSum s≤n → PrintableSum i s → CleanSum F s →
      cnfSorted F s → ∃ r, Hits (writeSumQ T s) r ∧
        Written (ceilingRows T n) T F i r (cnfVal F s)) := by
  induction m with
  | zero => exact ⟨fun _ _ l=>(Nat.not_lt_zero _ l).elim,fun _ _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro i u l a b c
      cases u with
      | seed =>
        rw [writeExprQ]
        exact ⟨_,ret_hits _,recorded_seed g i n⟩
      | move j u v s =>
        rw [Expr.wt] at l
        simp only [lastStage,max_le_iff] at a
        obtain ⟨d,o,e,f⟩ := b
        obtain ⟨r,w,y,t,z⟩ := c
        obtain ⟨A,h₁,g₁⟩ := p j u (by omega) a.2.1 o w
        obtain ⟨B,h₂,g₂⟩ := p j v (by omega) a.2.2.1 e y
        obtain ⟨C,h₃,g₃⟩ := q j s (by omega) a.2.2.2 f t z
        obtain ⟨Y,R,F₁⟩ := record_hitsR g g₁ g₂ g₃ r a.1 d
        rw [writeExprQ]
        exact ⟨Y,h₁.next (h₂.next (h₃.next R)),F₁⟩
    intro i s l a b c d
    rcases s with _|⟨⟨_|u,f⟩,s⟩
    · rw [writeSumQ];exact ⟨_,ret_hits _,Written.nil⟩
    · contradiction
    rw [cnfWt] at l
    rw [lastSum,max_le_iff] at a
    obtain ⟨U,g₁,h₁⟩ := p i u (by omega) a.1 b.1 c.1
    obtain ⟨k,Y,r⟩ := pickQ_total f
    have h : Hits (smallTrialQ f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := q i s (by omega) a.2 b.2 c.2 (cnfSorted_tail d)
    rw [writeSumQ]
    exact ⟨_,g₁.next (h.next (g₂.next (ret_hits _))),moreQ h₁ r h₂ d⟩

theorem write_specQ (g : Jumps T F) (p : Printable i u) (d : Clean F u) :
    ∃ r, Hits (writeExprQ T u) r ∧ Recorded (ceilingRows T (lastStage u)) T F i r (u.val F) :=
  (write_spec_auxQ g (lastStage u) (u.wt+1)).1 i u (by omega) le_rfl p d

end FromAllMixed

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

theorem smallWQ (hE : factorRows <+: E) (k : pickQ f fuel = some Y)
    (q : Written E T F i v₁ (cnfVal F s)) (d : cnfSorted F ((none,f)::s)) (pos : 0 < f.repr) :
    Written E T F i (Y :: v₁.1,v₁.2) (cnfVal F ((none,f)::s)) := by
  obtain ⟨b,d0⟩ := pickQ_sound k
  have m := cnfVal_lt_opow_succ F (α:=optExp F none f) d le_rfl
  rw [opow_add_one,cnfVal_cons] at m
  rw [cnfVal_cons]
  refine ⟨.cons ⟨b,.pre hE d0⟩ q.cost m,.inr ?_,q.past.small (small_lt_core f)⟩
  apply le_trans _ le_self_add
  have h1 : (1:O) ≤ f.repr := Order.one_le_iff_pos.mpr pos
  change (ω:O) ≤ (ω:O)^f.repr
  simpa using opow_le_opow_right omega0_pos h1

def writeSmallQ (T : ℕ → Pat) : Cnf → Trial Letters
  | [] => ret ([],[])
  | (none,f)::s => (smallTrialQ f).thenDo fun Y =>
      (writeSmallQ T s).thenDo fun t => ret (Y :: t.1,t.2)
  | (some u,f)::s => (writeExprQ T u).thenDo fun a =>
      (smallTrialQ f).thenDo fun Y =>
        (writeSmallQ T s).thenDo fun t => ret (putLetter a Y t)

theorem writeSmall_specQ (g : Jumps T F) (n i : ℕ) : ∀ s : Cnf, lastSum s ≤ n → PrintSum i s →
    CleanSum F s → cnfSorted F s →
    ∃ r, Hits (writeSmallQ T s) r ∧ Written (ceilingRows T n) T F i r (cnfVal F s)
  | [], _, _, _, _ => ⟨_,ret_hits _,Written.nil⟩
  | (none,f)::s, a, b, c, d => by
    obtain ⟨k,Y,r⟩ := pickQ_total f
    have h : Hits (smallTrialQ f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := writeSmall_specQ g n i s a b.2 c (cnfSorted_tail d)
    rw [writeSmallQ]
    exact ⟨_,h.next (g₂.next (ret_hits _)),
      smallWQ (List.prefix_append _ _) r h₂ d b.1⟩
  | (some u,f)::s, a, b, c, d => by
    rw [lastSum,max_le_iff] at a
    obtain ⟨U,g₁,h₁⟩ := (write_spec_auxQ g n (u.wt+1)).1 i u (by omega) a.1 b.1 c.1
    obtain ⟨k,Y,r⟩ := pickQ_total f
    have h : Hits (smallTrialQ f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := writeSmall_specQ g n i s a.2 b.2 c.2 (cnfSorted_tail d)
    rw [writeSmallQ]
    exact ⟨_,g₁.next (h.next (g₂.next (ret_hits _))),moreQ h₁ r h₂ d⟩

end FromIncSum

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

theorem all_namedQ {p q : Src} {P : Pat} (e : SegE (Option Src))
    (k : describe (epsStep 5) P = some w) :
    ∃ c, Trial.Hits (nameHeadQ epsStep 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)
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
  obtain ⟨c,h,_,d,lt⟩ := nameHead_hitsQ (n:=rootA w p q e) g (form_printable (Src.legal p)) cp
    (form_printable (Src.legal q)) cq (dp.print (ans_none ok.print e)) dc.clean
    (ans_spec ok.sorted e).1 (proper_gen ok.sorted e)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    dn.stage (Nat.zero_le _)
  exact ⟨c,h,d,lt⟩

def tryAQ (P : Pat) (n : ℕ) (p q : Src) (e : SegE (Option Src)) : Option CutAddr :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P))) then
    (describe (epsStep 5) (stem ++ baseOf P)).bind fun w =>
      ((nameHeadQ epsStep 0 (form p.term) (form q.term) (ansSum (idxOf p q w) e)
        (rootA w p q e)).run n).map fun c => (rootA w p q e,c)
  else none

theorem tryA_soundQ {p q : Src} {n : ℕ} {e : SegE (Option Src)} {P : Pat} {i : CutAddr} {x : O}
    (tg : Target P x) (h : tryAQ P n p q e = some i) : denotesC epsStep i x := by
  unfold tryAQ at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c',hit,dn,_⟩ := all_namedQ (p:=p) (q:=q) e hw
  obtain rfl := trial_value hit hc
  have rP := all_rank e lp lq hw
  rw [← eP] at rP
  rw [hasRankRaw_unique tg.2.1 rP]
  exact dn

end FromIncAll
