import LogicUnity.CrossRepo.RoadCrossRootSymFine
import LogicUnity.CrossRepo.RoadCrossRootWalkSmall
import LogicUnity.CrossRepo.RoadCrossRootIncEps

/-!
# CROSS-ROOT: the runnable compiler on fine descriptions, with a small increment

* `writeF`, `writeF_spec`: the writer for fine descriptions (small digits at every depth).
* `writeF_spare`: the block it returns keeps the upgraded base step in place.
* `fixed_val`: every description value is a fixed point of the base function.
* `tailName`, `tailName_hits`: from a description `w` and a sum `s` of digits below the seed,
  a name for `F (w + s)`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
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
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
variable {T : ℕ → Pat} {F : O → O} {E : Pat} {i j n : ℕ} {u v w : Expr} {s : Cnf}
variable {r₁ r₂ : Result} {r₃ : Letters}

mutual
  def writeF (T : ℕ → Pat) : Expr → Trial Result
    | .seed => ret (factorRows,[])
    | .move i u v s => (writeF T u).thenDo fun a =>
        (writeF T v).thenDo fun b => (writeFS T s).thenDo (recordR T i a b)
  def writeFS (T : ℕ → Pat) : Cnf → Trial Letters
    | [] => ret ([],[])
    | (none,f)::s => (smallTrialQ f).thenDo fun Y =>
        (writeFS T s).thenDo fun t => ret (Y :: t.1,t.2)
    | (some u,f)::s => (writeF T u).thenDo fun a =>
        (smallTrialQ f).thenDo fun Y =>
          (writeFS T s).thenDo fun t => ret (putLetter a Y t)
end

theorem writeF_aux (g : Jumps T F) (n m : ℕ) :
    (∀ i (u : Expr), u.wt<m → lastStage u≤n → Fine i u → Clean F u →
      ∃ r, Hits (writeF T u) r ∧ Recorded (ceilingRows T n) T F i r (u.val F)) ∧
    (∀ i (s : Cnf), cnfWt s<m → lastSum s≤n → FineSum i s → CleanSum F s →
      cnfSorted F s → ∃ r, Hits (writeFS T s) r ∧
        Written (ceilingRows T n) T F i r (cnfVal F s)) := by
  induction m with
  | zero => exact ⟨fun _ _ l=>(Nat.not_lt_zero _ l).elim,fun _ _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro i u l a b c
      cases u with
      | seed =>
        rw [writeF]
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
        rw [writeF]
        exact ⟨Y,h₁.next (h₂.next (h₃.next R)),F₁⟩
    intro i s l a b c d
    rcases s with _|⟨⟨_|u,f⟩,s⟩
    · rw [writeFS];exact ⟨_,ret_hits _,Written.nil⟩
    · rw [cnfWt] at l
      obtain ⟨k,Y,r⟩ := pickQ_total f
      have h : Hits (smallTrialQ f) Y := ⟨k,r⟩
      obtain ⟨S,g₂,h₂⟩ := q i s (by omega) a b.2 c (cnfSorted_tail d)
      rw [writeFS]
      exact ⟨_,h.next (g₂.next (ret_hits _)),smallWQ (List.prefix_append _ _) r h₂ d b.1⟩
    rw [cnfWt] at l
    rw [lastSum,max_le_iff] at a
    obtain ⟨U,g₁,h₁⟩ := p i u (by omega) a.1 b.1 c.1
    obtain ⟨k,Y,r⟩ := pickQ_total f
    have h : Hits (smallTrialQ f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := q i s (by omega) a.2 b.2 c.2 (cnfSorted_tail d)
    rw [writeFS]
    exact ⟨_,g₁.next (h.next (g₂.next (ret_hits _))),moreQ h₁ r h₂ d⟩

theorem writeF_spec (g : Jumps T F) (p : Fine i u) (d : Clean F u) :
    ∃ r, Hits (writeF T u) r ∧ Recorded (ceilingRows T (lastStage u)) T F i r (u.val F) :=
  (writeF_aux g (lastStage u) (u.wt+1)).1 i u (by omega) le_rfl p d

/-! ## The upgraded base step stays free -/

theorem upgrade_large (T : ℕ → Pat) (j : ℕ) : upgrade T j <+: lifted T 1 j := by
  rw [show lifted T 1 = largeRows (lifted T 0) from lifted_succ T 0]
  exact (upgrade_move T j).trans (by unfold largeRows capStep; exact List.prefix_append _ _)

theorem upgrade_stage (T : ℕ → Pat) (V W : Pat) (j : ℕ) : ∀ i : ℕ,
    upgrade T j <+: inscribe (atBlock V) W (lifted T i) j
  | 0 => feedback_cap_prefix T V W j
  | i+1 => ((upgrade_large T j).trans (lifted_prefix (Nat.succ_le_succ (Nat.zero_le i)) j)).trans
      (step_inscribe _ _ _ _)

/-- `record_hitsR` with the spare inscribed step that `run_moveR` returns. -/
theorem record_spareR (g : Jumps T F) (u₁ : Recorded (ceilingRows T n) T F i r₁ (u.val F))
    (v₁ : Recorded (ceilingRows T n) T F i r₂ (v.val F))
    (s₁ : Written (ceilingRows T n) T F i r₃ (cnfVal F s))
    (p : Proper F i u v s) (l : i ≤ n) :
    ∃ out, Hits (recordR T i r₁ r₂ r₃) out ∧
      Spare (ceilingRows T n) (writeAtPair (lifted T i) r₁.1 r₂.1) out.1 (headVal F i u v s) := by
  have h : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  have t := head_data g i u v s
  have m := ((u₁.past.earlier t.1).merge (v₁.past.earlier p.coeff)).merge
    (s₁.past.earlier p.last)
  obtain ⟨U,z,k,o,c,d,a⟩ := choose_specR h g u₁.here v₁.here (root_spare g l)
    (u.val_ge_coreBound g) t.1 m
  have b := u₁.past.bounds g v₁.past s₁.past c a (v.val_pos g)
  have q := support g i
  obtain ⟨Y,r,y⟩ := run_moveR h q u₁.here v₁.here o s₁.cost b s₁.sz
    (strong.trans_le (v.val_ge_coreBound g)) p.coeff d
  exact ⟨(Y,_),k.next (r.next (ret_hits _)),y⟩

theorem writeF_spare (g : Jumps T F) (pw : Fine 0 w) (cl : Clean F w) :
    ∃ r, Hits (writeF T w) r ∧
      Spare (ceilingRows T (lastStage w)) (upgrade T) r.1 (w.val F) := by
  cases w with
  | seed =>
    refine ⟨(factorRows,[]),by rw [writeF]; exact ret_hits _,
      (root_spare (T:=T) (F:=F) g (le_refl 0)).shorten ?_⟩
    exact upgrade_large T _
  | move i u v s =>
    obtain ⟨pr,cu,cv,cs,ss⟩ := cl
    obtain ⟨_,pu,pv,ps⟩ := pw
    have a : lastStage (.move i u v s) ≤ lastStage (.move i u v s) := le_rfl
    conv at a => lhs; rw [lastStage]
    simp only [max_le_iff] at a
    obtain ⟨A,h₁,g₁⟩ := (writeF_aux g (lastStage (.move i u v s)) (u.wt+1)).1 i u
      (by omega) a.2.1 pu cu
    obtain ⟨B,h₂,g₂⟩ := (writeF_aux g (lastStage (.move i u v s)) (v.wt+1)).1 i v
      (by omega) a.2.2.1 pv cv
    obtain ⟨C,h₃,g₃⟩ := (writeF_aux g (lastStage (.move i u v s)) (cnfWt s+1)).2 i s
      (by omega) a.2.2.2 ps cs ss
    obtain ⟨out,R,y⟩ := record_spareR g g₁ g₂ g₃ pr a.1
    refine ⟨out,?_,y.shorten (upgrade_stage T _ _ _ i)⟩
    rw [writeF]
    exact h₁.next (h₂.next (h₃.next R))

/-! ## The values are fixed points of the base function -/

theorem fixed_val (g : Jumps T F) : ∀ w : Expr, (F coreBound = coreBound) → F (w.val F) = w.val F
  | .seed, h => h
  | .move i u v s, _ => by
    have j := support g i
    have fx : stage F i (headVal F i u v s) = headVal F i u v s :=
      base_fix_of_sec (u.val F) j.normal (j.eps.pos 0) (v.val_pos g) (head_data g i u v s).2
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · exact fx
    · exact (stage_large_mem g pos ⟨_,fx⟩).1

/-! ## Sums of digits below the seed -/

/-- Only digits below the seed occur. -/
def AllNone (s : Cnf) : Prop := ∀ o e, (o,e) ∈ s → o = none

theorem AllNone.nil : AllNone [] := fun _ _ h => absurd h List.not_mem_nil

theorem AllNone.add {a b : Cnf} (h : AllNone a) (k : AllNone b) : AllNone (cnfAdd a b) :=
  fun o e m => (mem_add m).elim (h o e) (k o e)

theorem AllNone.tail {d : Option Expr × NONote} (h : AllNone (d::s)) : AllNone s :=
  fun o e m => h o e (List.mem_cons_of_mem _ m)

theorem allNone_small (g : Jumps T F) (h : AllNone s) (ss : cnfSorted F s) :
    cnfVal F s < coreBound := by
  rcases s with _|⟨⟨o,f⟩,t⟩
  · exact (Expr.val_pos g .seed)
  · obtain rfl := h o f List.mem_cons_self
    exact none_small ss

def writeAmt : Cnf → Trial (List Pat)
  | [] => ret []
  | (none,f)::s => (smallTrialQ f).thenDo fun Y => (writeAmt s).thenDo fun t => ret (Y::t)
  | (some _,_)::_ => Trial.fail _

theorem writeAmt_spec (hE : factorRows <+: E) : ∀ s : Cnf, AllNone s → cnfSorted F s →
    ∃ xs, Hits (writeAmt s) xs ∧ Amount E xs (cnfVal F s)
  | [], _, _ => ⟨[],by rw [writeAmt]; exact ret_hits _,.nil⟩
  | (some _,f)::_, h, _ => by cases h _ f List.mem_cons_self
  | (none,f)::s, h, d => by
    obtain ⟨k,Y,r⟩ := pickQ_total f
    have hit : Hits (smallTrialQ f) Y := ⟨k,r⟩
    obtain ⟨xs,hx,am⟩ := writeAmt_spec hE s h.tail (cnfSorted_tail d)
    obtain ⟨b,d0⟩ := pickQ_sound r
    have m := cnfVal_lt_opow_succ F (α:=optExp F none f) d le_rfl
    rw [opow_add_one,cnfVal_cons] at m
    refine ⟨Y::xs,by rw [writeAmt]; exact hit.next (hx.next (ret_hits _)),?_⟩
    rw [cnfVal_cons]
    exact .cons ⟨b,.pre hE d0⟩ am m

/-- Write the block of `w`, run the base step by the amount `s`, and name the result. -/
def tailName (T : ℕ → Pat) (w : Expr) (s : Cnf) : Trial (List Step) :=
  (writeF T w).thenDo fun r => (writeAmt s).thenDo fun xs =>
    (spendR T r.1 xs).thenDo fun Y => atRootR T (lastStage w) Y

/-- **A name for `F (w + s)`.** -/
theorem tailName_hits (g : Jumps T F) (fc : F coreBound = coreBound) (pw : Fine 0 w)
    (cl : Clean F w) (hs : AllNone s) (ss : cnfSorted F s) :
    ∃ c, Hits (tailName T w s) c ∧
      denotesC T (lastStage w,c) (F (w.val F + cnfVal F s)) := by
  obtain ⟨r,hr,sp⟩ := writeF_spare g pw cl
  have fx := fixed_val g w fc
  obtain ⟨xs,hx,am⟩ := writeAmt_spec (E:=ceilingRows T (lastStage w)) (List.prefix_append _ _) s hs ss
  have hB : Block (ceilingRows T (lastStage w)) (ceilingAt (stage F (lastStage w))) :=
    ceiling_block (support g _)
  obtain ⟨Y,hY,sy⟩ := spend_totalR hB g.advances g.eps (α:=w.val F) (by rw [fx]; exact sp) am
    (fun t lt _ => (allNone_small g hs ss).trans_le
      ((w.val_ge_coreBound g).trans (by rw [fx] at lt; exact lt.le)))
  obtain ⟨ms,q,z⟩ := atRootR_hits g (sy.here g.toSegment)
  obtain ⟨_,_,y,e,m,_⟩ := nameCut_sound g z
  rw [hasRankRaw_unique e sy.block.rank] at m
  exact ⟨ms,hr.next (hx.next (hY.next q)),m⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
