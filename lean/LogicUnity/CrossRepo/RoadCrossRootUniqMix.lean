import LogicUnity.CrossRepo.RoadCrossRootUniqExpo
/-!
# No literal Mixed tape is shorter than the plain tape of its form

A word is compiled to a sum with the lean script. The compiled expression has the same normal form, the plain
tape `blkW` of it has at most as many rows as the literal tape, and `tidy` does not make plain tapes longer.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open PointerCover.Stack.Script (eval)
open PointerCover.Stack.Mixed (toExpr)
local notation "Scr" => PointerCover.Stack.Script

/-! ## Weighted letters -/

/-- The weight of a script: a letter `p` counts `φ p`, a letter in an exponent counts one. -/
def wV (φ : ℕ → ℕ) : Scr → ℕ
  | .nil => 0
  | .say p => φ p
  | .seq s t => wV φ s+wV φ t
  | .loop s a => wV φ s+wt a

/-- The letters outside exponents are below `i`. -/
def ScrLow (i : ℕ) : Scr → Prop
  | .nil => True
  | .say p => p < i
  | .seq s t => ScrLow i s ∧ ScrLow i t
  | .loop s _ => ScrLow i s

def LowW : ℕ → List ℕ → Prop
  | _, [] => True
  | i, p :: t => p < i ∧ LowW (i+1) t

theorem split_wV {φ : ℕ → ℕ} {i : ℕ} (h1 : φ i = 1) : ∀ s : Scr,
    wV φ (restL i s)+wt (cutL i s) ≤ wV φ s
  | .nil => le_rfl
  | .say p => by
    by_cases h : p = i
    · subst h; simp [cutL,restL,wt,wV,h1]
    · simp [cutL,restL,h,wt,wV]
  | .seq s t => by
    have := split_wV h1 s
    have := split_wV h1 t
    simp only [cutL,restL,wt,wV]; omega
  | .loop s a => by
    have := split_wV h1 s
    simp only [cutL,restL]
    split_ifs <;> simp only [wt,wV] <;> omega

theorem leanP_wV {φ : ℕ → ℕ} {i : ℕ} (h1 : φ i = 1) : ∀ t x : Scr, wV φ (leanP i x t) ≤ wV φ x+wV φ t
  | .nil, x => le_rfl
  | .say p, x => by
    by_cases h : p = i
    · subst h; simp [leanP,wt,wV,h1]
    · simp [leanP,h,wV]
  | .seq s t, x => by
    have a := leanP_wV h1 s x
    have b := leanP_wV h1 t (leanP i x s)
    simp only [leanP,wV]; omega
  | .loop s a, x => by
    have h := split_wV h1 s
    have b := leanP_wV h1 s x
    simp only [leanP]
    split_ifs <;> simp only [wt,wV] <;> omega

theorem leanR_wV {φ : ℕ → ℕ} : ∀ (w : List ℕ) (i : ℕ), (∀ j, i ≤ j → φ j = 1) →
    wV φ (leanR i w) ≤ (w.map φ).sum
  | [], _, _ => le_rfl
  | p :: t, i, h => by
    have a := leanP_wV (h i le_rfl) (leanR (i+1) t) (.say p)
    have b := leanR_wV t (i+1) fun j l => h j (by omega)
    rw [leanR,List.map_cons,List.sum_cons]
    simp only [wV] at a; omega

theorem restL_low {i : ℕ} : ∀ s : Scr, ScrLow (i+1) s → ScrLow i (restL i s)
  | .nil, _ => trivial
  | .say p, h => by
    have h : p < i+1 := h
    by_cases e : p = i
    · simp [restL,e,ScrLow]
    · simp only [restL,e,if_false,ScrLow]; omega
  | .seq s t, h => ⟨restL_low s h.1,restL_low t h.2⟩
  | .loop s _, h => by
    simp only [restL]
    split_ifs <;> exact restL_low s h

theorem leanP_low {i : ℕ} : ∀ t x : Scr, ScrLow i x → ScrLow (i+1) t → ScrLow i (leanP i x t)
  | .nil, _, hx, _ => hx
  | .say p, x, hx, h => by
    change p < i+1 at h
    by_cases e : p = i
    · simp only [leanP,e,if_true,ScrLow]; exact hx
    · simp only [leanP,e,if_false,ScrLow]; exact ⟨hx,by omega⟩
  | .seq s t, x, hx, h => leanP_low t _ (leanP_low s x hx h.1) h.2
  | .loop s _, x, hx, h => by
    simp only [leanP]
    split_ifs
    · exact ⟨hx,restL_low s h⟩
    · exact ⟨hx,restL_low s h⟩
    · exact leanP_low s x hx h

theorem leanR_low : ∀ (w : List ℕ) (i : ℕ), LowW i w → ScrLow i (leanR i w)
  | [], _, _ => trivial
  | p :: t, i, h => leanP_low _ _ h.1 (leanR_low t (i+1) h.2)

theorem lowW_of {w : List ℕ} : ∀ {i : ℕ}, (∀ j (h : j < w.length), w[j] < i+j) → LowW i w := by
  induction w with
  | nil => exact fun _ => trivial
  | cons p t ih =>
    intro i h
    refine ⟨h 0 (by simp),ih fun j hj => ?_⟩
    have := h (j+1) (by simpa using hj)
    simp only [List.getElem_cons_succ] at this
    omega

theorem lowW_word {d : ℕ} {w : List ℕ} (h : RawPointerWords.Allowed (BOPath.Above.Words.lower d w)) : LowW d w := by
  refine lowW_of fun j hj => ?_
  have := h j (by simpa [BOPath.Above.Words.lower] using hj)
  simp only [BOPath.Above.Words.lower,List.getElem_map,BOPath.Above.Words.low] at this
  by_cases hd : w[j] < d
  · omega
  · rw [if_neg hd] at this
    rcases this with h0|⟨_,h1⟩
    · exact absurd h0 (Nat.succ_ne_zero _)
    · exact (by omega : ∀ x y z : ℕ, x-y+3 < z+3 → ¬ x < y → x < y+z) _ _ _ h1 hd

/-! ## Plain tapes -/

/-- The rows of the letters of a sum in a step of `m` rows. -/
def cB (m : ℕ) : Cnf → ℕ
  | [] => 0
  | (none,e)::t => m+nN e.1+cB m t
  | (some w,e)::t => m+(blkW w).length+nN e.1+cB m t

theorem plainS_len {T : ℕ → Pat} {m : ℕ} (h : ∀ j, (T j).length = m) : ∀ (c : Cnf) (U : Pat),
    (blkWS T U c).length = U.length+cB m c
  | [], U => by rw [blkWS,cB]; rfl
  | (none,e)::t, U => by
    rw [blkWS,plainS_len h t,cB,List.length_append,Product.placed,List.length_append,relabel_len,nN_cut,h]
    omega
  | (some w,e)::t, U => by
    rw [blkWS,plainS_len h t,cB,List.length_append,Product.placed,List.length_append,relabel_len,product,
      List.length_append,Above.lift_len,nN_cut,h]
    omega

theorem blkW_len (i : ℕ) (u v : Expr) (s : Cnf) : (blkW (.move i u v s)).length =
    (blkW u).length+stL i (blkW u).length (blkW v).length+cB (stL i (blkW u).length (blkW v).length) s := by
  rw [blkW,plainS_len (fun j => stp_count i (blkW u) (blkW v) j),List.length_append,stp_count]

def dB (m : ℕ) (d : Option Expr × NONote) : ℕ := m+(d.1.map fun w => (blkW w).length).getD 0+nN d.2.1

theorem cB_cons (m : ℕ) : ∀ (d : Option Expr × NONote) (t : Cnf), cB m (d::t) = dB m d+cB m t
  | (none,_),_ => by rw [cB]; rfl
  | (some _,_),_ => by rw [cB]; rfl

theorem cB_add (m : ℕ) (c d : Cnf) : cB m (cnfAdd c d) ≤ cB m c+cB m d := add_cost (cB_cons m) (by rw [cB]) c d

theorem cB_mul (m : ℕ) (c : Cnf) (f : NONote) : cB m (cnfMulPow c f) ≤ cB m c+nN f.1 := by
  rcases c with _|⟨⟨o,e⟩,t⟩
  · rw [cnfMulPow]; exact Nat.le_add_right _ _
  · rw [cnfMulPow]
    split
    · have := nN_add e.1 f.1
      rw [cB_cons,cB_cons,show cB m [] = 0 by rw [cB],dB,dB]
      change m+(o.map _).getD 0+nN (e.1+f.1)+0 ≤ m+(o.map _).getD 0+nN e.1+_+_
      omega
    · exact Nat.le_add_right _ _

theorem script_cost (m d : ℕ) (kids : Fin d → Expr) : ∀ s : Scr, ScrLow d s →
    cB m (scriptToCnf d kids s) ≤ wV (fun p => if h : p < d then m+(blkW (kids ⟨p,h⟩)).length else 1) s
  | .nil, _ => by rw [scriptToCnf,cB]; exact Nat.zero_le _
  | .say p, h => by
    have h : p < d := h
    rw [scriptToCnf,dif_pos h,cB,cB,wV,dif_pos h]
    change _+0+0 ≤ _; omega
  | .seq s t, h => (cB_add _ _ _).trans (Nat.add_le_add (script_cost m d kids s h.1) (script_cost m d kids t h.2))
  | .loop s a, h => (cB_mul _ _ _).trans (Nat.add_le_add (script_cost m d kids s h) (nN_cnf a))

theorem cB_mono {m k : ℕ} (l : m ≤ k) : ∀ c : Cnf, cB m c ≤ cB k c
  | [] => by rw [cB,cB]
  | (none,e)::t => by have := cB_mono l t; rw [cB,cB]; omega
  | (some w,e)::t => by have := cB_mono l t; rw [cB,cB]; omega

theorem blkW_five : ∀ w : Expr, 5 ≤ (blkW w).length := fun w => (cE_five w).trans (cE_blk w)

theorem lead_len (m : ℕ) (s : Cnf) : (blkW (leading s)).length ≤ cB m s+5 := by
  rcases s with _|⟨⟨_|w,e⟩,t⟩
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_left _ _
  · change (blkW w).length ≤ _; rw [cB]; omega

theorem collapse_len (i : ℕ) (a b : Expr) (s : Cnf) :
    (blkW (Mixed.Normal.collapse i a b s)).length ≤ (blkW (.move i a b s)).length := by
  have := lead_len (stL i (blkW a).length (blkW b).length) s
  have := blkW_five a
  have e := blkW_len i a b s
  have k : (blkW a).length+(blkW b).length+6 ≤ stL i (blkW a).length (blkW b).length := by rw [stL]; omega
  unfold Mixed.Normal.collapse
  dsimp only
  split_ifs <;> omega

mutual
/-- **The normal form has no longer plain tape.** -/
theorem tidy_len : ∀ w : Expr, (blkW (tidy w)).length ≤ (blkW w).length
  | .seed => by rw [tidy]
  | .move i a b s => by
    have ha := tidy_len a
    have hb := tidy_len b
    have k : stL i (blkW (tidy a)).length (blkW (tidy b)).length ≤ stL i (blkW a).length (blkW b).length := by
      rw [stL,stL]; omega
    have hs := (tidySum_len (stL i (blkW (tidy a)).length (blkW (tidy b)).length) s).trans (cB_mono k s)
    rw [tidy]
    refine (collapse_len _ _ _ _).trans ?_
    rw [blkW_len,blkW_len]; omega
theorem tidySum_len (m : ℕ) : ∀ c : Cnf, cB m (tidySum c) ≤ cB m c
  | [] => by rw [tidySum]
  | (none,e)::t => by have := tidySum_len m t; rw [tidySum,cB,cB]; omega
  | (some w,e)::t => by
    have := tidySum_len m t
    have := tidy_len w
    rw [tidySum,cB,cB]; omega
end

/-! ## Mixed diagrams -/

/-- The compiled expression, with the lean script. -/
def leanE (n : ℕ) : Mixed → Expr
  | .seed => .seed
  | .raise t => leanE (n+1) t
  | .move p q d kids w => .move n (leanE n p) (leanE n q) (scriptToCnf d (fun i => leanE n (kids i)) (leanR d w))

theorem leanE_spec : ∀ (p : Mixed) (n : ℕ), (leanE n p).WF εF ∧ (leanE n p).val εF = (p.toExpr n).val εF
  | .seed, _ => ⟨trivial,rfl⟩
  | .raise t, n => leanE_spec t (n+1)
  | .move p q d kids w, n => by
    obtain ⟨wp,vp⟩ := leanE_spec p n
    obtain ⟨wq,vq⟩ := leanE_spec q n
    have hk := fun i => leanE_spec (kids i) n
    have ht := fun i => (Mixed.toExpr_spec epsilon_jump (kids i) n).1
    obtain ⟨a,b⟩ := scriptToCnf_spec epsilon_jump d (fun i => leanE n (kids i)) (fun i => (hk i).1) (leanR d w)
    obtain ⟨_,c⟩ := scriptToCnf_spec epsilon_jump d (fun i => (kids i).toExpr n) ht (PointerCover.Stack.Script.read d w)
    refine ⟨⟨wp,wq,a.1,a.2⟩,?_⟩
    have e : cnfVal εF (scriptToCnf d (fun i => leanE n (kids i)) (leanR d w)) =
        cnfVal εF (scriptToCnf d (fun i => (kids i).toExpr n) (PointerCover.Stack.Script.read d w)) := by
      rw [b,c,leanR_eval]
      simp only [(hk _).2]
    rw [leanE,Mixed.toExpr,Expr.val,Expr.val,vp,vq,e]

theorem leanE_tidy (p : Mixed) (n : ℕ) : tidy (leanE n p) = tidy (p.toExpr n) := by
  obtain ⟨a,b⟩ := leanE_spec p n
  have c := (Mixed.toExpr_spec epsilon_jump p n).1
  obtain ⟨x,_,y⟩ := tidy_spec epsilon_jump a
  obtain ⟨z,_,w⟩ := tidy_spec epsilon_jump c
  exact unique epsilon_jump x z (y.trans (b.trans w.symm))

theorem leanE_len : ∀ (p : Mixed) (n : ℕ), p.legal → (blkW (leanE n p)).length ≤ (p.rows (lifted epsStep n)).length
  | .seed, _, _ => by rw [leanE,blkW,Mixed.rows]
  | .raise t, n, h => by
    rw [leanE,Mixed.rows,← lifted_succ]; exact leanE_len t (n+1) h
  | .move p q d kids w, n, h => by
    have hp := leanE_len p n h.1
    have hq := leanE_len q n h.2.1
    have hk := fun i => leanE_len (kids i) n (h.2.2.1 i)
    set m := stL n (blkW (leanE n p)).length (blkW (leanE n q)).length
    set M := stL n (p.rows (lifted epsStep n)).length (q.rows (lifted epsStep n)).length
    have mM : m ≤ M := by simp only [m,M,stL]; omega
    have hs := (script_cost m d (fun i => leanE n (kids i)) _ (leanR_low w d (lowW_word h.2.2.2))).trans
      (leanR_wV w d fun j l => dif_neg (by omega))
    rw [leanE,blkW_len]
    have rows : (Mixed.rows (lifted epsStep n) (.move p q d kids w)).length =
        (p.rows (lifted epsStep n)).length+M+(w.map fun p' => if h : p' < d then
          M+((kids ⟨p',h⟩).rows (lifted epsStep n)).length else 1).sum := by
      have c := stp_count n (p.rows (lifted epsStep n)) (q.rows (lifted epsStep n))
      unfold stp at c
      simp only [Mixed.rows,Diagram.following,Diagram.baseStep,indexed,PointerCover.Stack.build,
        List.length_append,PointerCover.Stack.body_len,PointerCover.Stack.width]
      rw [c]
      refine congrArg _ (congrArg List.sum (List.map_congr_left fun x _ => ?_))
      unfold PointerCover.Stack.cost
      split_ifs with hx
      · unfold Product.placed
        rw [List.length_append,relabel_len,c,Diagram.fill,dif_pos hx]
      · rfl
    rw [rows]
    refine Nat.add_le_add (Nat.add_le_add hp mM) (hs.trans ?_)
    refine List.sum_le_sum fun x _ => ?_
    split_ifs with hx
    · exact Nat.add_le_add mM (hk ⟨x,hx⟩)
    · exact le_rfl

/-- **No literal Mixed tape is shorter than the plain tape of its form.** -/
theorem mixed_len (p : Mixed) (h : p.legal) : (blkW (Mixed.Normal.form p)).length ≤ (p.rows epsStep).length := by
  rw [Mixed.Normal.form,← leanE_tidy]
  exact (tidy_len _).trans (leanE_len p 0 h)

/-- **A tape that `describe` reads is not shorter than the cost of its description.** -/
theorem describe_short {U : Pat} {w : Expr} (h : describe (epsStep 5) (stem++U) = some w) :
    cD (pureD w) ≤ U.length := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨l,t⟩ := Mixed.Parse.decoded epsilon_jump.toSegment hp
  have e : p.rows epsStep = U := List.append_cancel_left t
  have a := (cE_blk (Mixed.Normal.form p)).trans (mixed_len p l)
  rw [e] at a
  rw [pureD,cD,if_pos rfl,cP]
  exact a

/-- **No literal leaf is shorter than its cost.** -/
theorem leaf_short {n : ℕ} {U : Pat} {D : Desc} (h : leafG n U = some D) : cD D ≤ U.length := by
  rcases leaf_split h with h|h
  · obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
    exact describe_short hw
  · exact h
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
