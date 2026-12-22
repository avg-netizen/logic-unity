import LogicUnity.CrossRepo.RoadCrossRootWalkAll

/-!
# CROSS-ROOT: small blocks in closed form

`pick f` (and its copy `pickR`) finds the block of rank `ω^f` with its initial node in place
in `factorRows` by a scan over small codes; the first code for `ω^3` is 221 592 999. For a
natural exponent the block is known in closed form: `omegaLetter h` has rank `ω^(h+1)` and
is in place (`omegaLetter_block`, `omega_factor`, sibling lanes).

* `natOf`, `pickQ`: the empty block for exponent 0, `omegaLetter h` for exponent `h+1`, the
  scan `pickR` otherwise. `pickQ_sound`, `pickQ_mono`, `pickQ_total`.
* The copies of the writer on `pickQ`: `writeExprQ`, `writeSumQ`, `write_specQ`,
  `writeSmallQ`, `writeSmall_specQ`, `nameHeadQ`, `nameHead_hitsQ`, `all_namedQ`, `tryAQ`,
  `tryA_soundQ`, `tryA_freeQ`; `transMixedQ` with `transMixedQ_sound`, `transMixedQ_total`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## The choice of a small block -/

section PickQ

variable {f : NONote} {fuel fuel' : ℕ} {X : Pat}

/-- The natural number denoted by a note, if it is one. -/
def natOf : ONote → Option ℕ
  | .zero => some 0
  | .oadd .zero n .zero => some n
  | _ => none

theorem natOf_repr : ∀ {o : ONote} {k : ℕ}, natOf o = some k → o.repr = (k : O)
  | .zero,k,h => by
    obtain rfl := Option.some.inj h
    simp [ONote.repr]
  | .oadd .zero n .zero,k,h => by
    obtain rfl := Option.some.inj h
    simp [ONote.repr]
  | .oadd .zero n (.oadd _ _ _),k,h => by cases h
  | .oadd (.oadd _ _ _) n a,k,h => by cases h

/-- The small block of exponent `f`: in closed form if `f` is a natural number. -/
def pickQ (f : NONote) (fuel : ℕ) : Option Pat :=
  match natOf f.1 with
  | some 0 => some []
  | some (h+1) => some (omegaLetter h)
  | none => pickR f fuel

theorem pickQ_sound (q : pickQ f fuel = some X) :
    Block X ((ω:O)^f.repr) ∧ InPlace factorRows (Calc.initial X) := by
  unfold pickQ at q
  cases e : natOf f.1 with
  | none =>
    rw [e] at q
    exact pickR_sound q
  | some k =>
    rw [e] at q
    have r : f.repr = (k : O) := natOf_repr e
    cases k with
    | zero =>
      obtain rfl := Option.some.inj q
      rw [r,Nat.cast_zero,opow_zero]
      exact ⟨Product.unit,pick_zero⟩
    | succ h =>
      obtain rfl := Option.some.inj q
      rw [r,Ordinal.opow_natCast]
      exact ⟨omegaLetter_block h,omega_factor (h+1)⟩

theorem pickQ_mono (l : fuel ≤ fuel') (h : pickQ f fuel = some X) : pickQ f fuel' = some X := by
  unfold pickQ at h ⊢
  cases e : natOf f.1 with
  | none =>
    rw [e] at h
    exact pickR_mono l h
  | some k =>
    rw [e] at h
    cases k <;> exact h

theorem pickQ_total (f : NONote) : ∃ fuel X, pickQ f fuel = some X := by
  cases e : natOf f.1 with
  | none =>
    obtain ⟨n,X,h⟩ := pickR_total f
    exact ⟨n,X,by rw [pickQ,e]; exact h⟩
  | some k =>
    cases k with
    | zero => exact ⟨0,[],by rw [pickQ,e]⟩
    | succ h => exact ⟨0,omegaLetter h,by rw [pickQ,e]⟩

end PickQ

/-! ## The copies -/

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

section HeadQ

variable {T : ℕ → Pat} {F : O → O} {X : Pat} {x : O} {i n : ℕ} {u v : Expr} {s : Cnf}
open Mixed.Normal

def nameHeadQ (T : ℕ → Pat) (i : ℕ) (u v : Expr) (s : Cnf) (n : ℕ) : Trial (List Step) :=
  (writeExprQ T u).thenDo fun a =>
    (writeExprQ T v).thenDo fun b =>
      (writeSmallQ T s).thenDo fun t =>
        (recordR T i a b t).thenDo fun out => atRootR T n out.1

theorem nameHead_hitsQ (g : Jumps T F) (pu : Printable i u) (cu : Clean F u)
    (pv : Printable i v) (cv : Clean F v) (ps : PrintSum i s) (cs : CleanSum F s)
    (ss : cnfSorted F s) (pr : Proper F i u v s) (lu : lastStage u ≤ n)
    (lv : lastStage v ≤ n) (ls : lastSum s ≤ n) (l : i ≤ n) :
    ∃ c, Hits (nameHeadQ T i u v s n) c ∧ acceptsC T (n,c) = true ∧
      denotesC T (n,c) (headVal F i u v s) ∧ headVal F i u v s < height F := by
  obtain ⟨A,h₁,g₁⟩ := (write_spec_auxQ g n (u.wt+1)).1 i u (by omega) lu pu cu
  obtain ⟨B,h₂,g₂⟩ := (write_spec_auxQ g n (v.wt+1)).1 i v (by omega) lv pv cv
  obtain ⟨C,h₃,g₃⟩ := writeSmall_specQ g n i s ls ps cs ss
  obtain ⟨out,R,F₁⟩ := record_hitsR g g₁ g₂ g₃ pr l (le_refl i)
  obtain ⟨ms,q,z⟩ := atRootR_hits g F₁.here
  obtain ⟨a,_,y,e,m,f⟩ := nameCut_sound g z
  rw [hasRankRaw_unique e F₁.block.rank] at m f
  exact ⟨ms,h₁.next (h₂.next (h₃.next (R.next q))),a,m,f⟩

end HeadQ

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

section TailQ

open Mixed.Normal
variable {T : ℕ → Pat} {F : O → O} {P : Pat} {fuel n : ℕ} {u : Expr} {i : CutAddr}

/-- The clause attempt with no promise on the input. -/
theorem tryA_freeQ {p q : Src} {e : SegE (Option Src)} (h : tryAQ P n p q e = some i) :
    ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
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
  exact ⟨_,rP,dn⟩

/-- The Mixed translator on the closed-form small blocks. -/
def transMixedQ (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (Mixed.Normal.describe (T 5) P).bind fun u =>
    ((writeExprQ T u).run fuel).bind fun r =>
      (nameFor T fuel (lastStage u) (stem ++ r.1)).map fun ms => (lastStage u,ms)

theorem transMixedQ_sound (g : Jumps T F) (k : transMixedQ T fuel P = some i) :
    acceptsC T i = true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesC T i x ∧ x < height F := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
  obtain ⟨v,rp,d,_⟩ := Mixed.Normal.describe_in g r
  obtain ⟨out',hit,rc⟩ := write_specQ g (described_printable g r) d
  obtain rfl : out' = out := hit.unique ⟨fuel,w⟩
  obtain ⟨acc,_,x,rx,dx,lt⟩ := nameCut_sound g (nameFor_sound hn)
  rw [hasRankRaw_unique rx rc.block.rank] at dx lt
  exact ⟨acc,v,_,rp,dx,lt⟩

theorem transMixedQ_mono {fuel' : ℕ} (l : fuel ≤ fuel') (k : transMixedQ T fuel P = some i) :
    transMixedQ T fuel' P = some i := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
  rw [transMixedQ,r,Option.bind_some,(writeExprQ T u).stays l w,Option.bind_some,
    nameFor_mono l hn]
  rfl

theorem transMixedQ_described (g : Jumps T F) (k : Mixed.Normal.describe (T 5) P = some u) :
    ∃ fuel ms, transMixedQ T fuel P = some (lastStage u,ms) ∧
      denotesC T (lastStage u,ms) (u.val F) := by
  obtain ⟨_,_,d,_⟩ := Mixed.Normal.describe_in g k
  obtain ⟨out,⟨f1,w⟩,rc⟩ := write_specQ g (described_printable g k) d
  obtain ⟨c,_,z⟩ := atRoot_hits g rc.here
  obtain ⟨f2,ms,hn,hc⟩ := nameFor_complete g z
  refine ⟨max f1 f2,ms,?_,?_⟩
  · rw [transMixedQ,k,Option.bind_some,(writeExprQ T u).stays (le_max_left f1 f2) w,
      Option.bind_some,nameFor_mono (le_max_right f1 f2) hn]
    rfl
  · obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g hc
    rwa [hasRankRaw_unique rx rc.block.rank] at dx

theorem transMixedQ_total (g : Jumps T F) {p : Mixed} (v : p.legal) :
    ∃ fuel ms, transMixedQ T fuel (p.tape T) = some (lastStage (form p),ms) ∧
      denotesC T (lastStage (form p),ms) (p.rank F) := by
  obtain ⟨k,ms,c,d⟩ := transMixedQ_described g (describe_out g v)
  rw [(form_data g p).2.2] at d
  exact ⟨k,ms,c,d⟩

theorem transMixedQ_domain (g : Jumps T F) :
    (∃ fuel i, transMixedQ T fuel P = some i) ↔
      (Mixed.Normal.describe (T 5) P).isSome = true := by
  constructor
  · rintro ⟨_,_,k⟩
    obtain ⟨u,r,_⟩ := Option.bind_eq_some_iff.mp k
    exact Option.isSome_iff_exists.mpr ⟨u,r⟩
  intro k
  obtain ⟨u,r⟩ := Option.isSome_iff_exists.mp k
  obtain ⟨n,ms,c,_⟩ := transMixedQ_described g r
  exact ⟨n,_,c⟩

end TailQ

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickQ_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickQ_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.write_specQ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.writeSmall_specQ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameHead_hitsQ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.all_namedQ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.tryA_soundQ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.tryA_freeQ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedQ_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedQ_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedQ_domain
