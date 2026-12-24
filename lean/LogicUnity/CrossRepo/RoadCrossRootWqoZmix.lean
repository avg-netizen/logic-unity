import LogicUnity.CrossRepo.RoadCrossRootWqoZnote

/-!
# CROSS-ROOT: the diagram of a tape without waste

`aE`, `aC`: an expression as a point and a sum as a term, literally. `rT i t`: a shape read at stage `i`.

* `script_read`: a script whose sum costs as much as its letters is `Cl` and is read as this sum.
* **`mix_read`**: if the plain tape of the compiled expression of a legal `Mixed` diagram is as long as the diagram, then the shape is read as this expression.
* `Can`: the shapes on which the reading is monotone. That `p.shape` is one of them is the second part of `mix_read`.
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
open PointerCover.Stack (Script Four)
open PointerCover.Stack.Script (eval)
open PointerCover.Stack.Mixed (toExpr)
open Wide (Tm noteO place add)
local notation "Scr" => PointerCover.Stack.Script
namespace Sc
variable {s t a : Scr} {e r x y : Tm} {d m n i : ℕ}

mutual
def aE : Expr → Wide.At
  | .seed => .sd
  | .move i u v s => .mv i (aE u) (aE v) (aC s)
def aC : Cnf → Tm
  | [] => .z
  | (none,e)::t => .pw (noteO e.1) (aC t)
  | (some u,e)::t => if e = 0 then .at (aE u) (aC t) else .pw (.at (aE u) (noteO e.1)) (aC t)
end
theorem aC_app : ∀ c d : Cnf, aC (c++d) = (aC c).app (aC d)
  | [], d => by rw [aC]; rfl
  | (none,e)::t, d => by rw [List.cons_append,aC,aC,Tm.app,aC_app t d]
  | (some u,e)::t, d => by rw [List.cons_append,aC,aC,aC_app t d]; split_ifs <;> rfl

theorem onto_app (hm : 0 < m) (o : Option Expr) (e : NONote) (ys : Cnf) : ∀ xs, cB m (cnfAddOnto o e ys xs) = cB m xs+cB m ys → cnfAddOnto o e ys xs = xs++ys
  | [], _ => by rw [cnfAddOnto]; rfl
  | (o1,e1)::t, h => by
    have le := onto_cost (cB_cons m) (by rw [cB]) o e ys t
    rw [cnfAddOnto] at h ⊢
    split at h
    · rw [cB_cons m (o1,e1) t,dB] at h; omega
    · next q =>
      rw [cB_cons,cB_cons] at h
      have := onto_app hm o e ys t (by omega)
      rw [this]; rfl
theorem cadd_app (hm : 0 < m) (c d : Cnf) (h : cB m (cnfAdd c d) = cB m c+cB m d) : cnfAdd c d = c++d := by
  rcases d with _|⟨⟨o,e⟩,t⟩
  · rw [cnfAdd,List.append_nil]
  · exact onto_app hm o e _ c h

theorem note_zero_iff (e : NONote) : noteO e.1 = .z ↔ e = 0 := by
  constructor
  · intro h
    have := (Wide.noteO_spec e.2).2
    rw [h,Wide.vz] at this
    exact note_inj this.symm
  · rintro rfl; rfl
/-- One digit times a power, without waste. -/
theorem digit_mul (o : Option Expr) (e f : NONote) (pf : (0:NONote) < f) (h : nN (e+f).1 = nN e.1+nN f.1) :
    aC [(o,e+f)] = .pw ((ex (aC [(o,e)])).app (noteO f.1)) .z := by
  have ne : e+f ≠ 0 := fun k => by
    have := congrArg NONote.repr k
    rw [NONote.repr_add] at this
    have pf : (0:NONote).repr < f.repr := pf
    exact absurd (this ▸ (pf.trans_le le_add_self)) (lt_irrefl _)
  have q := note_app e f h
  cases o with
  | none => rw [aC,aC,aC,q]; rfl
  | some u =>
    rw [aC,aC,if_neg ne,aC,q]
    split_ifs with z
    · subst z; rfl
    · rfl

/-- The letter `p` below `d` is a point, the others are one. -/
def env (d : ℕ) (kids : Fin d → Expr) (p : ℕ) : Tm := if h : p < d then .at (aE (kids ⟨p,h⟩)) .z else oneT
theorem env_len (d : ℕ) (kids : Fin d → Expr) (p : ℕ) : tl (env d kids p) = 1 := by unfold env; split_ifs <;> rfl
theorem script_read (hm : 0 < m) (d : ℕ) (kids : Fin d → Expr) : ∀ s : Scr, ScrLow d s → AL s →
    cB m (scriptToCnf d kids s) = wV (fun p => if h : p < d then m+(blkW (kids ⟨p,h⟩)).length else 1) s →
    Cl s ∧ rS (env d kids) s = aC (scriptToCnf d kids s)
  | .nil, _, _, _ => ⟨trivial,by rw [scriptToCnf,aC]; rfl⟩
  | .say p, h, _, _ => by
    have h : p < d := h
    refine ⟨trivial,?_⟩
    rw [rS,env,dif_pos h,scriptToCnf,dif_pos h,aC,if_pos rfl,aC]
  | .seq s t, h, al, e => by
    have a := script_cost m d kids s h.1
    have b := script_cost m d kids t h.2
    have c := cB_add m (scriptToCnf d kids s) (scriptToCnf d kids t)
    rw [scriptToCnf,wV] at e
    obtain ⟨c1,r1⟩ := script_read hm d kids s h.1 al.1 (by omega)
    obtain ⟨c2,r2⟩ := script_read hm d kids t h.2 al.2 (by omega)
    exact ⟨⟨c1,c2⟩,by rw [rS,r1,r2,scriptToCnf,cadd_app hm _ _ (by omega),aC_app]⟩
  | .loop s a, h, al, e => by
    cases l : Script.live s with
    | false =>
      have z : scriptToCnf d kids (.loop s a) = [] := by
        have := (scriptToCnf_dead s l)
        rw [scriptToCnf,this]; rfl
      exact ⟨cl_dead (s:=.loop s a) l,by rw [z,rS_dead _ (s:=.loop s a) l,aC]⟩
    | true =>
      have hs := script_cost m d kids s h
      have ha := nN_cnf a
      have c := cB_mul m (scriptToCnf d kids s) (PointerCover.Stack.cnf a)
      rw [scriptToCnf,wV] at e
      obtain ⟨c1,r1⟩ := script_read hm d kids s h al.2.1 (by omega)
      obtain ⟨c2,r2⟩ := cnf_read a al.2.2 (by omega)
      have le := cnt_len (env_len d kids) s
      have lp := (live_cnt s).mp l
      have pf : (0:NONote) < PointerCover.Stack.cnf a := size_pos al.1
      rw [rS,if_pos l,r1,r2,scriptToCnf]
      rw [r1] at le
      rcases q : scriptToCnf d kids s with _|⟨⟨o,u⟩,t⟩
      · rw [q,aC,tl] at le; omega
      · have w := nN_add u.1 (PointerCover.Stack.cnf a).1
        rw [q] at e hs
        rw [cnfMulPow,if_pos pf,cB_cons,dB,cB] at e
        rw [cB_cons,dB] at hs
        change _+_+nN (u.1+(PointerCover.Stack.cnf a).1)+0 = _ at e
        have t0 : cB m t = 0 := by simp only at e hs; omega
        have tn : t = [] := by
          rcases t with _|⟨x,t⟩
          · rfl
          · rw [cB_cons,dB] at t0; omega
        subst tn
        have n1 : cnt s = 1 := by
          rw [← le,q]
          rcases o with _|o <;> rw [aC]
          · rw [aC]; rfl
          · rw [aC]; split_ifs <;> rfl
        refine ⟨fun _ => ⟨n1,al.1,c1,c2⟩,?_⟩
        rw [cnfMulPow,if_pos pf]
        exact (digit_mul o u _ pf (by change nN (u.1+(PointerCover.Stack.cnf a).1) = _; simp only at e hs; omega)).symm
where
  scriptToCnf_dead : ∀ s : Scr, Script.live s = false → scriptToCnf d kids s = []
    | .nil, _ => rfl
    | .say _, h => by cases h
    | .seq s t, h => by
      obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp h
      rw [scriptToCnf,scriptToCnf_dead s h1,scriptToCnf_dead t h2]; rfl
    | .loop s a, h => by rw [scriptToCnf,scriptToCnf_dead s h]; rfl

/-! ## Shapes -/

/-- The epsilon number at the head. -/
def hd : Tm → Wide.At
  | .at a _ => a
  | _ => .sd
/-- A shape at stage `i`. -/
def rT : ℕ → Four → Tm
  | _, .atom p => if p = 0 then .z else if p = 1 then oneT else .at .sd .z
  | i, .branch k x y c => if k = 0 then (rT i x).app (rT i y) else if k = 1 then .pw ((ex (rT i x)).app (rT i y)) .z else
      if k = 2 then .at (.mv i (hd (rT i x)) (hd (rT i y)) (rT i c)) .z else rT (i+1) c
/-- Shapes read as points. -/
def IsP (x : Four) : Prop := ∀ i, ∃ a, rT i x = .at a .z
def Can : Four → Prop
  | .atom _ => True
  | .branch k x y c => if k = 0 then Can x ∧ Can y ∧ c = .atom 0 else if k = 1 then Can x ∧ Can y ∧ c = .atom 0 ∧ (∀ i, tl (rT i x) = 1) else
      if k = 2 then Can x ∧ Can y ∧ Can c ∧ IsP x ∧ IsP y else Can c ∧ IsP c ∧ x = .atom 0 ∧ y = .atom 0

theorem rT_expand (i : ℕ) (a : Four) : ∀ (s : Scr) (m : ℕ → PointerCover.Stack.Leaf Four),
    rT i (Four.plug (PointerCover.Stack.expand a m s)) = rS (fun p => rT i (Four.plug (.atom (m p)))) s
  | .nil, _ => rfl
  | .say _, _ => rfl
  | .seq s t, m => by
    rw [PointerCover.Stack.expand,rS,← rT_expand i a s m,← rT_expand i a t m]; rfl
  | .loop s t, m => by
    rw [PointerCover.Stack.expand,rS,← rT_expand i a s m]
    split_ifs
    · have := rT_expand i a t (fun _ => (1,a))
      rw [show (fun _ : ℕ => oneT) = fun p => rT i (Four.plug (.atom ((fun _ => ((1:Fin 3),a)) p))) from rfl,← this]; rfl
    · rfl
theorem can_expand (a : Four) {P : ℕ → Prop} : ∀ (s : Scr) (m : ℕ → PointerCover.Stack.Leaf Four), Cl s → Ltr P s →
    (∀ p, P p → Can (Four.plug (.atom (m p)))) → (∀ p i, tl (rT i (Four.plug (.atom (m p)))) = 1) → Can (Four.plug (PointerCover.Stack.expand a m s))
  | .nil, _, _, _, _, _ => trivial
  | .say p, _, _, h, k, _ => k p h
  | .seq s t, m, c, h, k, l => ⟨can_expand a s m c.1 h.1 k l,can_expand a t m c.2 h.2 k l,rfl⟩
  | .loop s t, m, c, h, k, l => by
    rw [PointerCover.Stack.expand]
    split_ifs with q
    · obtain ⟨n,_,cs,ct⟩ := c q
      refine ⟨can_expand a s m cs h k l,can_expand a t (P:=fun _ => True) _ ct (ltr_true t) (fun _ _ => trivial) (fun _ _ => rfl),rfl,fun i => ?_⟩
      rw [rT_expand,cnt_len (fun p => l p i),n]
    · trivial
where
  ltr_true : ∀ s : Scr, Ltr (fun _ => True) s
    | .nil => trivial
    | .say _ => trivial
    | .seq s t => ⟨ltr_true s,ltr_true t⟩
    | .loop s _ => ltr_true s
theorem shape_pt : ∀ p : Mixed, IsP p.shape
  | .seed, _ => ⟨_,rfl⟩
  | .raise t, i => shape_pt t (i+1)
  | .move _ _ _ _ _, _ => ⟨_,rfl⟩

theorem sum_eq {α : Type} {f g : α → ℕ} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum = (l.map g).sum → ∀ x ∈ l, f x = g x
  | [], _, _, _, h => by cases h
  | a::l, h, e, x, m => by
    simp only [List.map_cons,List.sum_cons] at e
    have h1 := h a List.mem_cons_self
    have h2 : (l.map f).sum ≤ (l.map g).sum := List.sum_le_sum fun y k => h y (List.mem_cons_of_mem _ k)
    rcases List.mem_cons.mp m with rfl|m
    · omega
    · exact sum_eq (fun y k => h y (List.mem_cons_of_mem _ k)) (by omega) x m

/-- **A diagram without waste is read as its compiled expression.** -/
theorem mix_read : ∀ (p : Mixed) (n : ℕ), p.legal → (blkW (leanE n p)).length = (p.rows (lifted epsStep n)).length →
    rT n p.shape = .at (aE (leanE n p)) .z ∧ Can p.shape
  | .seed, _, _, _ => ⟨by rw [leanE,aE]; rfl,trivial⟩
  | .raise t, n, h, e => by
    rw [leanE,Mixed.rows,← lifted_succ] at e
    obtain ⟨a,b⟩ := mix_read t (n+1) h e
    exact ⟨a,b,shape_pt t,rfl,rfl⟩
  | .move p q d kids w, n, h, e => by
    have hp := leanE_len p n h.1
    have hq := leanE_len q n h.2.1
    have hk := fun i => leanE_len (kids i) n (h.2.2.1 i)
    set m := stL n (blkW (leanE n p)).length (blkW (leanE n q)).length with hm
    set M := stL n (p.rows (lifted epsStep n)).length (q.rows (lifted epsStep n)).length with hM
    have mM : m ≤ M := by simp only [m,M,stL]; omega
    have m0 : 0 < m := by simp only [m,stL]; omega
    have low := lowW_word h.2.2.2
    have h1 := script_cost m d (fun i => leanE n (kids i)) _ (leanR_low w d low)
    have h2 := leanR_wV (φ:=fun p' => if h : p' < d then m+(blkW (leanE n (kids ⟨p',h⟩))).length else 1) w d fun j l => dif_neg (by omega)
    rw [leanE,blkW_len] at e
    simp only [← hm] at e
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
    rw [rows] at e
    have pw : ∀ x ∈ w, (if h : x < d then m+(blkW (leanE n (kids ⟨x,h⟩))).length else 1) ≤
        if h : x < d then M+((kids ⟨x,h⟩).rows (lifted epsStep n)).length else 1 := by
      intro x _
      split_ifs with hx
      · exact Nat.add_le_add mM (hk ⟨x,hx⟩)
      · exact le_rfl
    have h3 := List.sum_le_sum pw
    have ep : (blkW (leanE n p)).length = (p.rows (lifted epsStep n)).length := by omega
    have eq : (blkW (leanE n q)).length = (q.rows (lifted epsStep n)).length := by
      have : m = M := by omega
      simp only [m,M,stL] at this; omega
    obtain ⟨cl,rd⟩ := script_read m0 d (fun i => leanE n (kids i)) _ (leanR_low w d low) (al_leanR w d) (by omega)
    have ek := sum_eq pw (by omega)
    obtain ⟨r1,c1⟩ := mix_read p n h.1 ep
    obtain ⟨r2,c2⟩ := mix_read q n h.2.1 eq
    have kd : ∀ i : Fin d, i.1 ∈ w → rT n (kids i).shape = .at (aE (leanE n (kids i))) .z ∧ Can (kids i).shape := by
      intro i hi
      refine mix_read (kids i) n (h.2.2.1 i) ?_
      have t := ek i.1 hi
      rw [dif_pos i.2,dif_pos i.2] at t
      have t : m+(blkW (leanE n (kids i))).length = M+((kids i).rows (lifted epsStep n)).length := t
      have := hk i
      omega
    have rl := read_lean w d cl
    have lt := ltr_read low
    have sy : ∀ x, ∀ hx : x < d, Four.plug (.atom (PointerCover.Stack.symbols d (Diagram.fill (.atom 0) (fun i => (kids i).shape)) x)) = (kids ⟨x,hx⟩).shape := by
      intro x hx
      unfold PointerCover.Stack.symbols Diagram.fill
      rw [if_pos hx,dif_pos hx]; rfl
    refine ⟨?_,c1,c2,?_,shape_pt p,shape_pt q⟩
    · rw [leanE,aE]
      change Tm.at (.mv n (hd (rT n p.shape)) (hd (rT n q.shape)) (rT n (Four.plug (PointerCover.Stack.expand _ _ _)))) .z = _
      rw [r1,r2,rT_expand,← rd,← rS_pr (leanR d w),← rl,rS_pr,rS_congr (σ:=env d fun i => leanE n (kids i)) (fun x hx => ?_) lt]
      · rfl
      · rw [sy x hx.1,(kd ⟨x,hx.1⟩ hx.2).1,env,dif_pos hx.1]
    · refine can_expand _ _ _ (cl_of_pr rl.symm cl) lt (fun x hx => ?_) (fun x i => ?_)
      · rw [sy x hx.1]; exact (kd ⟨x,hx.1⟩ hx.2).2
      · by_cases hx : x < d
        · obtain ⟨a,q⟩ := shape_pt (kids ⟨x,hx⟩) i
          rw [sy x hx,q]; rfl
        · unfold PointerCover.Stack.symbols
          rw [if_neg hx]; rfl
end Sc
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sc.mix_read
