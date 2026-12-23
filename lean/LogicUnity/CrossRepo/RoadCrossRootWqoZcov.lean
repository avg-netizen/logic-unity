import LogicUnity.CrossRepo.RoadCrossRootWqoZmix

/-!
# CROSS-ROOT: the covering of diagrams and the embedding of terms

* **`shape_ll`**: on shapes read without waste the covering of `Mixed` diagrams implies `Tm.ll`.
* **`leaf_read`**: a legal diagram whose rows are the plain tape of a good expression is read as this expression.
* `aE_eq`: the literal reading of a clean expression is its term.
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
open Wide (Tm noteO place add ll_z ll_pw ll_at hl_sd hl_ix hl_mv ll_refl ll_trans ll_atom ll_of_le z_le)
namespace Sc
variable {s t a : Four} {e r x y : Tm} {d m n i j : ℕ}

theorem z_ll (t : Tm) : Tm.ll .z t = true := ll_of_le _ (z_le t)
theorem app_ll : ∀ (s' : Tm) {s t t' : Tm}, Tm.ll s s' = true → Tm.ll t t' = true → Tm.ll (s.app t) (s'.app t') = true
  | .z, _, _, _, h, k => by obtain rfl := ll_z.mp h; exact k
  | .pw e u, _, _, _, h, k => by
    rw [Tm.app]
    rcases ll_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · exact ll_pw.mpr (.inl ⟨x,_,(Tm.app_assoc _ _ _).symm,h1,app_ll u h2 k⟩)
    · exact ll_pw.mpr (.inr ⟨e',_,rfl,h1,app_ll u h2 k⟩)
  | .at a u, _, _, _, h, k => by
    rw [Tm.app]
    obtain ⟨x,y,rfl,h1,h2⟩ := ll_at.mp h
    exact ll_at.mpr ⟨x,_,(Tm.app_assoc _ _ _).symm,h1,app_ll u h2 k⟩
theorem le_left (x y : Tm) : Tm.ll x (x.app y) = true := by
  have := app_ll x (ll_refl x) (z_ll y)
  rwa [Tm.app_z] at this
theorem le_right (x y : Tm) : Tm.ll y (x.app y) = true := app_ll x (z_ll x) (ll_refl y)
theorem le_pow (e : Tm) (r : Tm) : Tm.ll e (.pw e r) = true := ll_pw.mpr (.inl ⟨e,.z,Tm.app_z e,ll_refl e,z_ll r⟩)
theorem tl_zero (h : tl x = 0) : x = .z := by
  cases x with
  | z => rfl
  | pw _ _ => rw [tl] at h; omega
  | «at» _ _ => rw [tl] at h; omega
theorem one_form (h : tl x = 1) : (∃ e, x = .pw e .z) ∨ ∃ a, x = .at a .z := by
  cases x with
  | z => cases h
  | pw e r => rw [tl] at h; exact .inl ⟨e,by rw [tl_zero (x:=r) (by omega)]⟩
  | «at» a r => rw [tl] at h; exact .inr ⟨a,by rw [tl_zero (x:=r) (by omega)]⟩
theorem ex_le (h : tl x = 1) : Tm.ll (ex x) x = true := by
  rcases one_form h with ⟨e,rfl⟩|⟨a,rfl⟩
  · exact le_pow e _
  · exact ll_refl _
theorem ex_ll (h : tl x = 1) (h' : tl y = 1) (l : Tm.ll x y = true) : Tm.ll (ex x) (ex y) = true := by
  rcases one_form h' with ⟨e,rfl⟩|⟨a,rfl⟩
  · rcases ll_pw.mp l with ⟨u,v,q,h1,h2⟩|⟨e',t',rfl,h1,_⟩
    · obtain rfl := ll_z.mp h2
      rw [Tm.app_z] at q; subst q
      exact ll_trans _ (ex_le h) h1
    · exact h1
  · exact ll_trans _ (ex_le h) l
theorem one_le (h : tl x = 1) (y : Tm) : Tm.ll x (.pw ((ex x).app y) .z) = true := by
  rcases one_form h with ⟨e,rfl⟩|⟨a,rfl⟩
  · exact ll_pw.mpr (.inr ⟨e,.z,rfl,le_left e y,ll_refl _⟩)
  · exact ll_pw.mpr (.inl ⟨_,.z,Tm.app_z _,le_left (.at a .z) y,ll_refl _⟩)

theorem atom_zero (h : Four.Emb s (.atom 0)) (i : ℕ) : rT i s = .z := by cases h; rfl
/-- **The covering of diagrams implies the embedding of terms.** -/
theorem shape_ll (h : Four.Emb s t) : ∀ {i j : ℕ}, i ≤ j → Can s → Can t → Tm.ll (rT i s) (rT j t) = true := by
  induction h with
  | atom p => intro i j _ _ _; exact ll_refl _
  | @match3 k x y z a b c h1 h2 h3 i1 i2 i3 =>
    intro i j l cs ct
    rw [Can] at cs ct
    rw [rT,rT]
    split_ifs at cs ct ⊢
    · exact app_ll _ (i1 l cs.1 ct.1) (i2 l cs.2.1 ct.2.1)
    · exact ll_pw.mpr (.inr ⟨_,_,rfl,app_ll _ (ex_ll (cs.2.2.2 i) (ct.2.2.2 j) (i1 l cs.1 ct.1)) (i2 l cs.2.1 ct.2.1),ll_refl _⟩)
    · obtain ⟨cx,cy,cz,px,py⟩ := cs
      obtain ⟨ca,cb,cc,pa,pb⟩ := ct
      have r1 := i1 l cx ca
      have r2 := i2 l cy cb
      obtain ⟨u,hu⟩ := px i
      obtain ⟨v,hv⟩ := py i
      obtain ⟨u',hu'⟩ := pa j
      obtain ⟨v',hv'⟩ := pb j
      rw [hu,hu'] at r1
      rw [hv,hv'] at r2
      rw [hu,hv,hu',hv']
      exact ll_atom.mpr (hl_mv.mpr (.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,l,ll_atom.mp r1,ll_atom.mp r2,i3 l cz cc⟩)))))
    · exact i3 (Nat.succ_le_succ l) cs.1 ct.1
  | @one k x a b c h ih =>
    intro i j l cs ct
    rw [Can] at ct
    rw [rT]
    split_ifs at ct ⊢
    · exact ll_trans _ (ih l cs ct.1) (le_left _ _)
    · exact ll_trans _ (ih l cs ct.1) (one_le (ct.2.2.2 j) _)
    · obtain ⟨u,hu⟩ := ct.2.2.2.1 j
      have := ih l cs ct.1
      rw [hu] at this ⊢
      exact ll_atom.mpr (hl_mv.mpr (.inl (ll_atom.mp this)))
    · rw [ct.2.2.1] at h; rw [atom_zero h]; exact z_ll _
  | @two k x a b c h ih =>
    intro i j l cs ct
    rw [Can] at ct
    rw [rT]
    split_ifs at ct ⊢
    · exact ll_trans _ (ih l cs ct.2.1) (le_right _ _)
    · exact ll_trans _ (ih l cs ct.2.1) (ll_trans _ (le_right _ _) (le_pow _ _))
    · obtain ⟨u,hu⟩ := ct.2.2.2.2 j
      have := ih l cs ct.2.1
      rw [hu] at this ⊢
      exact ll_atom.mpr (hl_mv.mpr (.inr (.inl (ll_atom.mp this))))
    · rw [ct.2.2.2] at h; rw [atom_zero h]; exact z_ll _
  | @three k x a b c h ih =>
    intro i j l cs ct
    rw [Can] at ct
    rw [rT]
    split_ifs at ct ⊢
    · rw [ct.2.2] at h; rw [atom_zero h]; exact z_ll _
    · rw [ct.2.2.1] at h; rw [atom_zero h]; exact z_ll _
    · exact ll_atom.mpr (hl_mv.mpr (.inr (.inr (.inl (ih l cs ct.2.2.1)))))
    · exact ih (l.trans (Nat.le_succ j)) cs ct.1

/-! ## Without waste nothing is collapsed -/

theorem collapse_id (i : ℕ) (a b : Expr) (s : Cnf) (h : (blkW (Mixed.Normal.collapse i a b s)).length = (blkW (.move i a b s)).length) :
    Mixed.Normal.collapse i a b s = .move i a b s := by
  have := lead_len (stL i (blkW a).length (blkW b).length) s
  have := blkW_five a
  have e := blkW_len i a b s
  have k : (blkW a).length+(blkW b).length+6 ≤ stL i (blkW a).length (blkW b).length := by rw [stL]; omega
  unfold Mixed.Normal.collapse at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> first | omega | rfl
mutual
theorem tidy_id : ∀ w : Expr, (blkW (tidy w)).length = (blkW w).length → tidy w = w
  | .seed, _ => by rw [tidy]
  | .move i a b s, h => by
    have ha := tidy_len a
    have hb := tidy_len b
    have k : stL i (blkW (tidy a)).length (blkW (tidy b)).length ≤ stL i (blkW a).length (blkW b).length := by
      rw [stL,stL]; omega
    have h1 := tidySum_len (stL i (blkW (tidy a)).length (blkW (tidy b)).length) s
    have h2 := cB_mono k s
    have c := collapse_len i (tidy a) (tidy b) (tidySum s)
    rw [tidy] at h ⊢
    have q := h
    rw [blkW_len] at c q
    have ea : (blkW (tidy a)).length = (blkW a).length := by omega
    have eb : (blkW (tidy b)).length = (blkW b).length := by
      have : stL i (blkW (tidy a)).length (blkW (tidy b)).length = stL i (blkW a).length (blkW b).length := by omega
      rw [stL,stL] at this; omega
    have ta := tidy_id a ea
    have tb := tidy_id b eb
    have ts := tidySum_id _ s (show cB (stL i (blkW (tidy a)).length (blkW (tidy b)).length) (tidySum s) = _ by omega)
    rw [ta,tb,ts] at h ⊢
    exact collapse_id i a b s h
theorem tidySum_id (m : ℕ) : ∀ c : Cnf, cB m (tidySum c) = cB m c → tidySum c = c
  | [], _ => by rw [tidySum]
  | (none,e)::t, h => by
    rw [tidySum,cB,cB] at h
    rw [tidySum,tidySum_id m t (by omega)]
  | (some w,e)::t, h => by
    have := tidySum_len m t
    have := tidy_len w
    rw [tidySum,cB,cB] at h
    rw [tidySum,tidySum_id m t (by omega),tidy_id w (by omega)]
end

/-! ## The literal reading of a clean expression -/

theorem sum_lt : ∀ {c : Cnf} {o : Option Expr} {e : NONote}, cnfSorted εF ((o,e)::c) → cnfVal εF c < (ω:O)^(optExp εF o e+1)
  | [], _, _, _ => by rw [cnfVal]; exact opow_pos _ omega0_pos
  | (o',e')::t, o, e, h => by
    have le := cnfSorted_head_le h
    have l := sum_lt (cnfSorted_tail h)
    have m : (ω:O)^(optExp εF o' e'+1) ≤ (ω:O)^(optExp εF o e+1) := opow_le_opow_right omega0_pos (by gcongr)
    rw [cnfVal_cons]
    exact ((isPrincipal_add_omega0_opow _) ((opow_lt_opow_iff_right one_lt_omega0).mpr (Order.lt_add_one_iff.mpr le_rfl)) l).trans_le m
theorem low_core : (ε_ 0:O) ≤ coreBound := by
  have e1 : (Wide.At.ix .z).val = ε_ (0:O) := by rw [Wide.At.val,Wide.Tm.val]
  have e2 : Wide.At.sd.val = coreBound := by rw [Wide.At.val]
  rw [← e1,← e2]; exact Wide.low_seed
mutual
theorem aE_eq : ∀ w : Expr, Clean εF w → aE w = Wide.ofEx w
  | .seed, _ => by rw [aE,Wide.ofEx]
  | .move i u v s, h => by
    obtain ⟨_,cu,cv,cs,ss⟩ := h
    rw [aE,Wide.ofEx,aE_eq u cu,aE_eq v cv,aC_eq s cs ss]
theorem aC_eq : ∀ c : Cnf, CleanSum εF c → cnfSorted εF c → aC c = Wide.ofCnf c
  | [], _, _ => by rw [aC,Wide.ofCnf]
  | (none,e)::t, h, s => by
    obtain ⟨a,b⟩ := Wide.ofCnf_spec t h
    obtain ⟨u,v⟩ := Wide.noteT_spec e
    have l := sum_lt s
    rw [aC,Wide.ofCnf,aC_eq t h (cnfSorted_tail s),place_eq u a (by rw [v,b]; exact l)]
    exact (cons_pl (noteO_pl e.2).1).symm
  | (some w,e)::t, h, s => by
    obtain ⟨a,b⟩ := Wide.ofCnf_spec t h.2
    obtain ⟨c,d⟩ := Wide.ofEx_spec w h.1
    obtain ⟨u,v⟩ := Wide.noteT_spec e
    have ne : (Wide.noteT e).val < ω^((Wide.ofEx w).val+1) := by
      rw [v,d]
      refine (note_lt e).trans_le ((low_core.trans (w.val_ge_coreBound epsilon_jump)).trans ?_)
      refine le_of_lt ?_
      exact (lt_add_one _).trans_le (right_le_opow _ one_lt_omega0)
    have q : add (.at (Wide.ofEx w) .z) (Wide.noteT e) = .at (Wide.ofEx w) (Wide.noteT e) := by
      change place (.at (Wide.ofEx w) .z) (Wide.noteT e) = _
      rw [place_eq (Wide.nf_atom c) u (by rw [Wide.vat]; exact ne)]; rfl
    have nq : (Tm.at (Wide.ofEx w) (Wide.noteT e)).Nf := ⟨c,u,ne⟩
    have l := sum_lt s
    rw [aC,Wide.ofCnf,aC_eq t h.2 (cnfSorted_tail s),aE_eq w h.1,q,place_eq nq a (by rw [b,Tm.val,v,d]; exact l)]
    split_ifs with z
    · subst z; rfl
    · have : Wide.noteT e ≠ .z := fun k => z ((note_zero_iff e).mp k)
      change _ = Wide.cons _ _
      unfold Wide.cons
      split
      · next k => exact absurd (Tm.at.inj k).2 this
      · rfl
end
/-- **A leaf without waste is read as its expression.** -/
theorem leaf_read {w : Expr} (h : GoodE w) {p : Mixed} (l : p.legal) (r : p.rows epsStep = blkW w) :
    rT 0 p.shape = .at (Wide.ofEx w) .z ∧ Can p.shape := by
  have lit := (Mixed.literal epsilon_jump p l).2
  rw [Mixed.tape,r] at lit
  have v := hasRankRaw_unique lit (blkW_block w).1.rank
  obtain ⟨c,_,q⟩ := form_data epsilon_jump p
  have f : Mixed.Normal.form p = w := unique epsilon_jump c h.clean (q.trans v)
  rw [Mixed.Normal.form,← leanE_tidy] at f
  have a := tidy_len (leanE 0 p)
  have b := leanE_len p 0 l
  change _ ≤ (p.rows epsStep).length at b
  rw [f] at a
  rw [r] at b
  have g := tidy_id (leanE 0 p) (by rw [f]; omega)
  rw [f] at g
  obtain ⟨u,k⟩ := mix_read p 0 l (by change _ = (p.rows epsStep).length; rw [r]; omega)
  exact ⟨by rw [u,← g,aE_eq w h.clean],k⟩
end Sc
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sc.shape_ll
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sc.leaf_read
