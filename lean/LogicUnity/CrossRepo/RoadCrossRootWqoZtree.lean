import LogicUnity.CrossRepo.RoadCrossRootWqoZcov

/-!
# CROSS-ROOT: one relation on the recursive class

* **`tree_hl`**: if the canonical tree of an expression embeds in that of another, then so do their points in `At.hl`.
* **`letter_ok`**: `LetterOk D E` for all attained `D`, `E`. **`covL_of_covP`**: `covP` implies `covL` on `OrdP`.
* **`covL_joins`**: `covL` contains `covP` and `covW` on `OrdP`, is a well-quasi-order, monotone for the rank, and both ways only for equal ranks.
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
variable {e r x y : Tm} {d m n i j : ℕ} {D E : Desc}

/-! ## Small letters -/

/-- A term of the reader. -/
def tmE : Compose.Tm → Tm
  | .z => .z
  | .pw e r => .pw (tmE e) (tmE r)
  | .ep f r => .at (.ix (noteO f.1)) (tmE r)
theorem tmE_val : ∀ A : Compose.Tm, (tmE A).val = A.val
  | .z => by rw [tmE,Tm.val]; rfl
  | .pw e r => by rw [tmE,Tm.val,tmE_val e,tmE_val r]; rfl
  | .ep f r => by rw [tmE,Tm.val,tmE_val r,Wide.At.val,(Wide.noteO_spec f.2).2]; rfl
theorem tmE_nf : ∀ {A : Compose.Tm}, A.Nf → (tmE A).Nf
  | .z, _ => trivial
  | .pw e r, h => ⟨tmE_nf h.1,tmE_nf h.2.1,by rw [tmE_val,tmE_val]; exact h.2.2.1,by rw [tmE_val]; exact h.2.2.2⟩
  | .ep f r, h => by
    have v := (Wide.noteO_spec f.2).2
    refine ⟨⟨(Wide.noteO_spec f.2).1,?_⟩,tmE_nf h.1,?_⟩
    · rw [v]; exact fun q => absurd (note_lt f) (not_lt.mpr (by
        change ε₀ ≤ f.repr
        have : f.repr = ε_ f.repr := q.symm
        rw [this]; exact epsilon_jump.normal.strictMono.monotone (zero_le (a:=f.repr))))
    · rw [tmE_val,Wide.At.val,v]; exact h.2

/-- `n` times the same power. -/
theorem rp_ll {e' r' : Tm} (h : Tm.ll e' e = true) (k : Tm.ll r' r = true) (pe : ∀ n, Wide.rp e (n+1) r = .pw e (Wide.rp e n r))
    (pe' : ∀ n, Wide.rp e' (n+1) r' = .pw e' (Wide.rp e' n r')) : ∀ {m n : ℕ}, m ≤ n → Tm.ll (Wide.rp e' m r') (Wide.rp e n r) = true
  | 0, 0, _ => k
  | 0, n+1, _ => by
    rw [pe]
    exact ll_pw.mpr (.inl ⟨.z,_,rfl,z_ll e,rp_ll h k pe pe' (Nat.zero_le n)⟩)
  | m+1, n+1, l => by
    rw [pe,pe']
    exact ll_pw.mpr (.inr ⟨_,_,rfl,h,rp_ll h k pe pe' (Nat.le_of_succ_le_succ l)⟩)
theorem rp_note {g : ONote} {n : ℕ+} {a : ONote} (h : (ONote.oadd g n a).NF) (k : ℕ) :
    Wide.rp (noteO g) (k+1) (noteO a) = .pw (noteO g) (Wide.rp (noteO g) k (noteO a)) := by
  obtain ⟨n1,v1⟩ := Wide.noteO_spec h.fst
  obtain ⟨n2,v2⟩ := Wide.noteO_spec h.snd
  obtain ⟨c,d⟩ := Wide.rp_spec n1 n2 k
  have lt : (noteO a).val < (ω:O)^(noteO g).val := by rw [v1,v2]; exact h.snd'.repr_lt
  rw [Wide.rp,place_eq n1 c ?_,cons_pl (noteO_pl h.fst).1]
  rw [d,opow_add_one]
  refine (add_lt_add_right lt _).trans_le ?_
  rw [← mul_add_one]
  exact mul_le_mul_right (by exact_mod_cast (natCast_lt_omega0 (k+1)).le) _
theorem oLe_ll : ∀ {b a : ONote}, b.NF → a.NF → oLe a b = true → Tm.ll (noteO a) (noteO b) = true
  | .zero, a, _, _, h => by
    cases a with
    | zero => exact ll_refl _
    | oadd _ _ _ => simp [oLe] at h
  | .oadd e n r, a, nb, na, h => by
    obtain ⟨k,hk⟩ : ∃ k, (n:ℕ) = k+1 := ⟨n-1,(Nat.succ_pred_eq_of_pos n.pos).symm⟩
    have top : noteO (.oadd e n r) = .pw (noteO e) (Wide.rp (noteO e) k (noteO r)) := by rw [noteO,hk,rp_note nb]
    have sub : ∀ k, Tm.ll (noteO r) (Wide.rp (noteO e) k (noteO r)) = true := fun k =>
      rp_ll (m:=0) (ll_refl _) (ll_refl _) (rp_note nb) (rp_note nb) (Nat.zero_le k)
    rw [oLe.eq_def] at h; dsimp only at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · rw [top]; exact ll_trans _ (oLe_ll nb.fst na h) (le_pow _ _)
      · rw [noteO]; exact ll_trans _ (oLe_ll nb.snd na h) (sub n)
    · cases a with
      | zero => exact z_ll _
      | oadd e' n' r' =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨h1,h2⟩,h3⟩ := h
        rw [noteO,noteO]
        exact rp_ll (oLe_ll nb.fst na.fst h1) (oLe_ll nb.snd na.snd h3) (rp_note nb) (rp_note na) h2
theorem tmLe_ll : ∀ {B A : Compose.Tm}, tmLe A B = true → Tm.ll (tmE A) (tmE B) = true
  | .z, A, h => by
    cases A with
    | z => exact ll_refl _
    | pw _ _ => simp [tmLe] at h
    | ep _ _ => simp [tmLe] at h
  | .pw e r, A, h => by
    rw [tmLe.eq_def] at h; dsimp only at h
    rw [tmE]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · exact ll_trans _ (tmLe_ll h) (le_pow _ _)
      · exact ll_pw.mpr (.inl ⟨.z,_,rfl,z_ll _,tmLe_ll h⟩)
    · cases A with
      | z => exact z_ll _
      | pw e' r' =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        exact ll_pw.mpr (.inr ⟨_,_,rfl,tmLe_ll h1,tmLe_ll h2⟩)
      | ep _ _ => cases h
  | .ep f r, A, h => by
    rw [tmLe.eq_def] at h; dsimp only at h
    rw [tmE]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact ll_at.mpr ⟨.z,_,rfl,Wide.hl_of_has _ (Wide.z_has _),tmLe_ll h⟩
    · cases A with
      | z => exact z_ll _
      | pw _ _ => cases h
      | ep f' r' =>
        obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
        exact ll_at.mpr ⟨.at (.ix (noteO f'.1)) .z,_,rfl,hl_ix.mpr (.inr ⟨_,rfl,oLe_ll f.2 f'.2 h1⟩),tmLe_ll h2⟩
theorem cut_term (e : NONote) (n : ℕ) : ∃ A, smTm n (cutW e.1) = some A ∧ tmE A = noteO e.1 := by
  obtain ⟨A,hA,v⟩ := smallG_tm (smallG_cutW e n)
  have r := Compose.Tm.expo_reads (fun h => Compose.Tm.pathLeaf_sound epsilon_jump n h) _ hA
  obtain ⟨a,b⟩ := Wide.noteO_spec e.2
  exact ⟨A,hA,Tm.inj _ _ (tmE_nf r.1) a (by rw [tmE_val,v,b]; rfl)⟩
theorem cut_ll {e f : NONote} (h : smLe (smTm m (cutW e.1)) (smTm n (cutW f.1)) = true) : Tm.ll (noteO e.1) (noteO f.1) = true := by
  obtain ⟨A,hA,a⟩ := cut_term e m
  obtain ⟨B,hB,b⟩ := cut_term f n
  rw [hA,hB] at h
  rw [← a,← b]
  exact tmLe_ll h

/-! ## Words -/

/-- A word with the step `s`, letters from `K`, read as a term. -/
inductive WR (K : Expr → Prop) (s : Sp) : Wd → Tm → Prop
  | one : WR K s (.one s) .z
  | sm (e : NONote) : WR K s (.sm s (cutW e.1) 0) (.pw (noteO e.1) .z)
  | put {u : Expr} (h : K u) : WR K s (.put s (treeE u)) (.at (aE u) .z)
  | ovr {u : Expr} (h : K u) (e : NONote) : WR K s (.ovr s (.put s (treeE u)) (cutW e.1) 0) (.pw (.at (aE u) (noteO e.1)) .z)
  | cat {a b : Wd} {x y : Tm} (h : WR K s a x) (k : WR K s b y) : WR K s (.cat a b) (x.app y)
/-- Digits from `K`. -/
def DK (K : Expr → Prop) (c : Cnf) : Prop := ∀ u e, (some u,e) ∈ c → K u
theorem let_WR {K : Expr → Prop} {s : Sp} : ∀ (o : Option Expr) (e : NONote), (∀ u, o = some u → K u) →
    WR K s (letW s (o.map treeE) e) (aC [(o,e)])
  | none, e, _ => by rw [aC,aC]; exact .sm e
  | some u, e, h => by
    rw [aC,aC,Option.map_some]
    unfold letW
    dsimp only
    split_ifs
    · exact .put (h u rfl)
    · exact .ovr (h u rfl) e
theorem aC_cons (d : Option Expr × NONote) (t : Cnf) : aC (d::t) = (aC [d]).app (aC t) := aC_app [d] t
theorem word_WR {K : Expr → Prop} {s : Sp} : ∀ (c : Cnf) {a : Wd} {x : Tm}, DK K c → WR K s a x → WR K s (wordW s a c) (x.app (aC c))
  | [], _, x, _, h => by rw [wordW,aC,Tm.app_z]; exact h
  | (none,e)::t, a, x, k, h => by
    rw [wordW,aC_cons,← Tm.app_assoc]
    exact word_WR t (fun u f m => k u f (List.mem_cons_of_mem _ m)) (h.cat (let_WR none e (fun _ q => by cases q)))
  | (some w,e)::t, a, x, k, h => by
    rw [wordW,aC_cons,← Tm.app_assoc]
    exact word_WR t (fun u f m => k u f (List.mem_cons_of_mem _ m))
      (h.cat (let_WR (some w) e (fun u q => by obtain rfl := Option.some.inj q; exact k w e List.mem_cons_self)))

/-- The statement for one expression on the right. -/
def Good' (v : Expr) : Prop := GoodE v ∧ Held v
def TOk (v : Expr) : Prop := ∀ u, Good' u → Tr.le (treeE u) (treeE v) = true → Wide.At.hl (.at (aE u) .z) (aE v) = true
/-- **Words.** -/
theorem word_ll {s s' : Sp} {w' : Wd} {y : Tm} (k : WR TOk s' w' y) : ∀ {w : Wd} {x : Tm}, WR Good' s w x → Wd.le w w' = true →
    Tm.ll x y = true ∧ Sp.le s s' = true := by
  induction k with
  | one =>
    intro w x h l
    cases h <;> simp only [Wd.le,Bool.false_eq_true] at l
    exact ⟨ll_refl _,l⟩
  | sm f =>
    intro w x h l
    cases h <;> simp only [Wd.le,Bool.false_eq_true,Bool.and_eq_true] at l
    · exact ⟨z_ll _,l⟩
    · exact ⟨ll_pw.mpr (.inr ⟨_,_,rfl,cut_ll l.2,ll_refl _⟩),l.1⟩
  | put hv =>
    intro w x h l
    cases h with
    | one => simp only [Wd.le] at l; exact ⟨z_ll _,l⟩
    | put hu => simp only [Wd.le,Bool.and_eq_true] at l; exact ⟨ll_atom.mpr (hv _ hu l.2),l.1⟩
    | sm _ => simp [Wd.le] at l
    | ovr _ _ => simp [Wd.le] at l
    | cat _ _ => simp [Wd.le] at l
  | @ovr v hv f =>
    have base : ∀ {w : Wd} {x : Tm}, WR Good' s w x → Wd.le w (.put s' (treeE v)) = true →
        Tm.ll x (.pw (.at (aE v) (noteO f.1)) .z) = true ∧ Sp.le s s' = true := by
      intro w x h l
      cases h with
      | one => simp only [Wd.le] at l; exact ⟨z_ll _,l⟩
      | put hu =>
        simp only [Wd.le,Bool.and_eq_true] at l
        exact ⟨ll_trans _ (ll_trans _ (ll_atom.mpr (hv _ hu l.2)) (le_left (.at (aE v) .z) (noteO f.1))) (le_pow _ _),l.1⟩
      | sm _ => simp [Wd.le] at l
      | ovr _ _ => simp [Wd.le] at l
      | cat _ _ => simp [Wd.le] at l
    intro w x h l
    rw [Wd.le.eq_def] at l; dsimp only at l
    rcases Bool.or_eq_true_iff.mp l with l|l
    · exact base h l
    · cases h with
      | @ovr u hu e =>
        obtain ⟨l1,l2⟩ := Bool.and_eq_true_iff.mp l
        simp only [Wd.le,Bool.and_eq_true] at l1
        exact ⟨ll_pw.mpr (.inr ⟨_,_,rfl,ll_at.mpr ⟨.at (aE u) .z,_,rfl,hv _ hu l1.2,cut_ll l2⟩,ll_refl _⟩),l1.1⟩
      | one => cases l
      | put _ => cases l
      | sm _ => cases l
      | cat _ _ => cases l
  | @cat a b x' y' _ _ i1 i2 =>
    intro w x h l
    rw [Wd.le.eq_def] at l; dsimp only at l
    rcases Bool.or_eq_true_iff.mp l with l|l
    · rcases Bool.or_eq_true_iff.mp l with l|l
      · exact ⟨ll_trans _ (i1 h l).1 (le_left _ _),(i1 h l).2⟩
      · exact ⟨ll_trans _ (i2 h l).1 (le_right _ _),(i2 h l).2⟩
    · cases h with
      | cat h1 h2 =>
        obtain ⟨l1,l2⟩ := Bool.and_eq_true_iff.mp l
        exact ⟨app_ll _ (i1 h1 l1).1 (i2 h2 l2).1,(i1 h1 l1).2⟩
      | one => cases l
      | put _ => cases l
      | sm _ => cases l
      | ovr _ _ => cases l
/-- A tree inside a word is inside its step or one of its letters. -/
theorem in_word {K : Expr → Prop} {t : Tr} {s : Sp} {w : Wd} {y : Tm} (k : WR K s w y) (h : Tr.inW t w = true) :
    Tr.inS t s = true ∨ ∃ u, K u ∧ Tr.le t (treeE u) = true ∧ Tm.ll (.at (aE u) .z) y = true := by
  induction k with
  | one => rw [Tr.inW] at h; exact .inl h
  | sm _ => rw [Tr.inW] at h; exact .inl h
  | put hu =>
    rw [Tr.inW] at h
    exact (Bool.or_eq_true_iff.mp h).imp_right fun h => ⟨_,hu,h,ll_refl _⟩
  | ovr hu e =>
    rw [Tr.inW,Tr.inW] at h
    exact (Bool.or_eq_true_iff.mp h).imp_right fun h => ⟨_,hu,h,ll_trans _ (le_left (.at _ .z) (noteO e.1)) (le_pow _ _)⟩
  | cat _ _ i1 i2 =>
    rw [Tr.inW] at h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact (i1 h).imp_right fun ⟨u,a,b,c⟩ => ⟨u,a,b,ll_trans _ c (le_left _ _)⟩
    · exact (i2 h).imp_right fun ⟨u,a,b,c⟩ => ⟨u,a,b,ll_trans _ c (le_right _ _)⟩

/-! ## Leaves -/

/-- An expression whose tree is no row. -/
def Flat : Expr → Prop
  | .seed => True
  | .move _ _ _ s => s = []
theorem tree_leaf (i : ℕ) (a b : Expr) : treeE (.move i a b []) = .leaf (blkW (.move i a b [])) 0 := by rw [treeE]; rfl
theorem flat_bas {u : Expr} (h : Good' u) (f : Flat u) : ∃ p : Mixed, rT 0 p.shape = .at (aE u) .z ∧ Can p.shape ∧
    (treeE u).bas = some (.mix p) ∧ ∀ s : Tr, Tr.le s (treeE u) = basLe s.bas (.mix p) := by
  cases u with
  | seed =>
    refine ⟨.seed,?_,trivial,by rw [treeE]; rfl,fun s => by rw [treeE,Tr.le]; rfl⟩
    rw [aE]; rfl
  | move i a b s =>
    obtain rfl : s = [] := f
    have pr := h.2.2 rfl
    obtain ⟨p,l,r⟩ := blkW_mixed _ pr
    have e : p.tape epsStep = stem ++ blkW (.move i a b []) := by rw [← r]; rfl
    have ds := describe_out epsilon_jump l
    rw [e] at ds
    unfold describe at ds
    obtain ⟨q,hq,_⟩ := Option.map_eq_some_iff.mp ds
    obtain ⟨lq,rq⟩ := Mixed.Parse.decoded epsilon_jump.toSegment hq
    obtain ⟨a1,a2⟩ := leaf_read h.1 lq (List.append_cancel_left rq)
    have lb : leafB 0 (blkW (.move i a b [])) = .mix q := by unfold leafB; rw [hq]
    refine ⟨q,by rw [a1,aE_eq _ h.1.clean],a2,?_,fun s => ?_⟩
    · rw [tree_leaf,Tr.bas,lb]
    · rw [tree_leaf,Tr.le,lb]
theorem tree_row (i : ℕ) (a b : Expr) {s : Cnf} (h : s ≠ []) : treeE (.move i a b s) = .row .opn (treeE a) (.ins i (treeE a) (treeE b))
    (wordW (.ins i (treeE a) (treeE b)) (.one (.ins i (treeE a) (treeE b))) s) := by
  rw [treeE,if_neg (by simpa using h)]
theorem good_digits : ∀ {c : Cnf}, Good c → HeldS c → DK Good' c := by
    intro c
    induction c with
    | nil => intro _ _ u e m; cases m
    | cons d t ih =>
      obtain ⟨o,f⟩ := d
      intro g k u e m
      rcases List.mem_cons.mp m with q|m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj q; exact ⟨g.head,k.1⟩
      · refine ih g.rest ?_ u e m
        cases o with
        | none => exact k
        | some w => exact k.2
theorem parts' {i : ℕ} {u v : Expr} {s : Cnf} (h : Good' (.move i u v s)) : Good' u ∧ Good' v ∧ DK Good' s := by
  obtain ⟨gu,gv,gs,_,_,_⟩ := h.1.parts
  refine ⟨⟨gu,h.2.1.1⟩,⟨gv,h.2.1.2.1⟩,?_⟩
  exact good_digits gs h.2.1.2.2

mutual
/-- The size of an expression. -/
def szE : Expr → ℕ
  | .seed => 0
  | .move _ u v s => szE u+szE v+szC s+1
def szC : Cnf → ℕ
  | [] => 0
  | (none,_)::t => szC t
  | (some u,_)::t => szE u+szC t
end
theorem sz_mem {u : Expr} {e : NONote} : ∀ {c : Cnf}, (some u,e) ∈ c → szE u ≤ szC c
  | (none,_)::t, m => by
    rw [szC]; exact sz_mem ((List.mem_cons.mp m).resolve_left fun q => by cases q)
  | (some w,_)::t, m => by
    rw [szC]
    rcases List.mem_cons.mp m with q|m
    · cases q; omega
    · have := sz_mem m; omega

/-- **The trees of expressions.** -/
theorem tree_hl : ∀ (n : ℕ) (v : Expr), szE v < n → Good' v → TOk v
  | n+1, v, l, gv, u, gu, h => by
    by_cases fv : Flat v
    · obtain ⟨q,rq,cq,_,lq⟩ := flat_bas gv fv
      rw [lq] at h
      by_cases fu : Flat u
      · obtain ⟨p,rp,cp,bp,_⟩ := flat_bas gu fu
        rw [bp] at h
        have t : Mixed.test p q = true := h
        have := shape_ll (Four.check_iff.mp t) (le_refl 0) cp cq
        rw [rp,rq] at this
        exact ll_atom.mp this
      · cases u with
        | seed => exact absurd trivial fu
        | move i a b s => rw [tree_row i a b fu] at h; cases h
    · cases v with
      | seed => exact absurd trivial fv
      | move i' a' b' s' =>
        obtain ⟨ga,gb,gs⟩ := parts' gv
        rw [szE] at l
        have oa := tree_hl n a' (by omega) ga
        have ob := tree_hl n b' (by omega) gb
        have os : DK TOk s' := fun w e m => tree_hl n w (by have := sz_mem m; omega) (gs w e m)
        have wr := word_WR (s:=.ins i' (treeE a') (treeE b')) s' os .one
        rw [Tm.app] at wr
        rw [tree_row i' a' b' fv,Tr.le.eq_def] at h
        dsimp only at h
        rw [aE]
        rcases Bool.or_eq_true_iff.mp h with h|h
        · rcases Bool.or_eq_true_iff.mp h with h|h
          · exact hl_mv.mpr (.inl (oa u gu h))
          · rcases in_word wr h with h|⟨w,ow,h,k⟩
            · rw [Tr.inS] at h
              rcases Bool.or_eq_true_iff.mp h with h|h
              · exact hl_mv.mpr (.inl (oa u gu h))
              · exact hl_mv.mpr (.inr (.inl (ob u gu h)))
            · exact hl_mv.mpr (.inr (.inr (.inl (ll_trans _ (ll_atom.mpr (ow u gu h)) k))))
        · by_cases fu : Flat u
          · obtain ⟨p,_,_,bp,_⟩ := flat_bas gu fu
            cases u with
            | seed => rw [treeE] at h; cases h
            | move i a b s =>
              obtain rfl : s = [] := fu
              rw [tree_leaf] at h; cases h
          · cases u with
            | seed => exact absurd trivial fu
            | move i a b s =>
              obtain ⟨ka,kb,ks⟩ := parts' gu
              rw [tree_row i a b fu] at h
              dsimp only at h
              obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
              have wu := word_WR (s:=.ins i (treeE a) (treeE b)) s ks .one
              rw [Tm.app] at wu
              obtain ⟨k1,k2⟩ := word_ll wr wu h2
              simp only [Sp.le,Bool.and_eq_true,decide_eq_true_eq] at k2
              rw [aE]
              exact hl_mv.mpr (.inr (.inr (.inr (.inr ⟨_,_,_,_,rfl,k2.1.1,oa a ka k2.1.2,ob b kb k2.2,k1⟩))))

/-! ## Descriptions -/

/-- No pointer of the kind `.ix`. -/
def NoIx (x : Tm) : Prop := ∀ c, x ≠ .at (.ix c) .z
theorem aE_ix : ∀ (u : Expr) (c : Tm), aE u ≠ .ix c
  | .seed, _ => by rw [aE]; exact fun h => by cases h
  | .move _ _ _ _, _ => by rw [aE]; exact fun h => by cases h
theorem aC_ix : ∀ c : Cnf, NoIx (aC c)
  | [], _ => by rw [aC]; exact fun h => by cases h
  | (none,_)::_, _ => by rw [aC]; exact fun h => by cases h
  | (some u,e)::t, c => by
    rw [aC]; split_ifs
    · exact fun h => aE_ix u c (Tm.at.inj h).1
    · exact fun h => by cases h
/-- A term that is no point: its epsilon number embeds where it does. -/
theorem ix_hl (h : ∀ a, x ≠ .at a .z) : ∀ a : Wide.At, Wide.At.hl x a = true → Wide.At.hl (.at (.ix x) .z) a = true
  | .sd, k => by
    rcases hl_sd.mp k with rfl|rfl|rfl
    · exact hl_sd.mpr (.inr (.inr rfl))
    · exact absurd rfl (h _)
    · exact absurd rfl (h _)
  | .ix c, k => by
    rcases hl_ix.mp k with k|⟨c',rfl,_⟩
    · exact hl_ix.mpr (.inr ⟨_,rfl,k⟩)
    · exact absurd rfl (h _)
  | .mv i p q c, k => by
    rcases hl_mv.mp k with k|k|k|⟨c',rfl,_⟩|⟨_,_,_,_,rfl,_⟩
    · exact hl_mv.mpr (.inl (ix_hl h p k))
    · exact hl_mv.mpr (.inr (.inl (ix_hl h q k)))
    · exact hl_mv.mpr (.inr (.inr (.inr (.inl ⟨_,rfl,k⟩))))
    · exact absurd rfl (h _)
    · exact absurd rfl (h _)
/-- `ε_x`: the point itself, or no point. -/
theorem mk_cases (h : NoIx x) : (∃ a, x = .at a .z ∧ Wide.mkI x = a) ∨ ((∀ a, x ≠ .at a .z) ∧ Wide.mkI x = .ix x) := by
  by_cases q : ∃ a, x = .at a .z
  · obtain ⟨a,rfl⟩ := q
    refine .inl ⟨a,rfl,?_⟩
    cases a with
    | sd => rfl
    | ix c => exact absurd rfl (h c)
    | mv _ _ _ _ => rfl
  · have q : ∀ a, x ≠ .at a .z := fun a e => q ⟨a,e⟩
    refine .inr ⟨q,?_⟩
    unfold Wide.mkI
    split
    · exact absurd rfl (q _)
    · exact absurd rfl (q _)
    · rfl
/-- **`x ↦ ε_x` is monotone for the embedding.** -/
theorem mk_hl (h : NoIx x) (k : NoIx y) (l : Tm.ll x y = true) : Wide.At.hl (.at (Wide.mkI x) .z) (Wide.mkI y) = true := by
  rcases mk_cases h with ⟨a,rfl,e⟩|⟨h1,e⟩ <;> rcases mk_cases k with ⟨b,rfl,f⟩|⟨k1,f⟩ <;> rw [e,f]
  · exact ll_atom.mp l
  · exact hl_ix.mpr (.inl l)
  · exact ix_hl h1 b (ll_atom.mp l)
  · exact hl_ix.mpr (.inr ⟨_,rfl,l⟩)
theorem ofD_aC (ok : D.Ok) : Wide.ofD D = Wide.mkI (aC D.sum) := by
  have g := sum_good ok
  rw [aC_eq _ g.clean g.sorted]
  cases D with
  | idx c => rfl
  | low f =>
    obtain ⟨a,b⟩ := Wide.ofCnf_spec _ g.clean
    obtain ⟨c,d⟩ := Wide.noteT_spec f
    rw [Wide.ofD,Tm.inj _ _ c a (by rw [d,b]; exact (noteC_val f.1 f.2).symm)]
theorem low_sum (f : NONote) : aC (Desc.sum (.low f)) = noteO f.1 := by
  have g := sum_good (D:=.low f) trivial
  rw [aC_eq _ g.clean g.sorted]
  obtain ⟨a,b⟩ := Wide.ofCnf_spec _ g.clean
  obtain ⟨c,d⟩ := Wide.noteT_spec f
  exact Tm.inj _ _ a c (b.trans ((noteC_val f.1 f.2).trans d.symm))
/-- The leaf of an epsilon number below the seed. -/
theorem low_bas {f : NONote} {U : Pat} (h : leafG 0 U = some (.low f)) : leafB 0 U = .tm (some (.ep f .z)) := by
  unfold leafG describe at h
  unfold leafB
  cases q : Mixed.Parse.decode (epsStep 5) (stem ++ U) with
  | some p => rw [q] at h; cases h
  | none =>
    rw [q] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp (show (Compose.Tm.expo
      (Compose.Tm.pathLeaf epsStep 0) (U.length+1) U).bind _ = some (Desc.low f) from h)
    have hA : smTm 0 U = some A := hA
    dsimp only
    rw [hA]
    split at h
    · cases h; rfl
    · cases h
theorem adv_bas : leafB 0 (Product.advance atomRows) = .tm (some (.ep 0 .z)) := low_bas (by have := adv_desc; rwa [Tr.desc] at this)
/-- A tree over an epsilon number below the seed does not embed in the tree of an expression. -/
def Low (t : Tr) : Prop := (∃ A, t.bas = some (.tm A)) ∨ ∃ U s w, t = .row .opn U s w ∧ ∃ A, U.bas = some (.tm A)
theorem low_not : ∀ (n : ℕ) (v : Expr), szE v < n → Good' v → ∀ t : Tr, Low t → Tr.le t (treeE v) = false
  | n+1, v, l, gv, t, ht => by
    rw [Bool.eq_false_iff]
    intro h
    by_cases fv : Flat v
    · obtain ⟨q,_,_,_,lq⟩ := flat_bas gv fv
      rw [lq] at h
      rcases ht with ⟨A,e⟩|⟨U,s,w,rfl,_⟩
      · rw [e] at h; cases h
      · cases h
    · cases v with
      | seed => exact absurd trivial fv
      | move i' a' b' s' =>
        obtain ⟨ga,gb,gs⟩ := parts' gv
        rw [szE] at l
        have oa := low_not n a' (by omega) ga
        have ob := low_not n b' (by omega) gb
        have wr := word_WR (s:=.ins i' (treeE a') (treeE b')) s' gs .one
        have os : ∀ w e, (some w,e) ∈ s' → ∀ t, Low t → Tr.le t (treeE w) = false :=
          fun w e m => low_not n w (by have := sz_mem m; omega) (gs w e m)
        have wo := word_WR (K:=fun w => ∀ t, Low t → Tr.le t (treeE w) = false) (s:=.ins i' (treeE a') (treeE b')) s' os .one
        rw [tree_row i' a' b' fv,Tr.le.eq_def] at h
        dsimp only at h
        rcases Bool.or_eq_true_iff.mp h with h|h
        · rcases Bool.or_eq_true_iff.mp h with h|h
          · rw [oa t ht] at h; cases h
          · rcases in_word wo h with h|⟨w,ow,h,_⟩
            · rw [Tr.inS,oa t ht,ob t ht] at h; cases h
            · rw [ow t ht] at h; cases h
        · rcases ht with ⟨A,e⟩|⟨U,s,w,rfl,hU⟩
          · cases t with
            | row _ _ _ _ => cases e
            | big _ _ _ _ _ => cases e
            | leaf _ _ => cases h
            | src _ => cases h
            | stub _ => cases h
          · dsimp only at h
            rw [oa U (.inl hU)] at h
            simp at h
/-- The tree of a description: a row over `ε_0`, or a leaf. -/
theorem treeW_cases (ok : D.Ok) (h : Att D) : (∃ w, treeW D = .row .opn (.leaf (Product.advance atomRows) 0) .eps w ∧ WR Good' .eps w (aC D.sum)) ∨
    ∃ f, D = .low f ∧ treeW D = .leaf (tapeW D) 0 ∧ leafB 0 (tapeW D) = .tm (some (.ep f .z)) := by
  have hs : HeldS D.sum := by
    cases D with
    | low f => exact noteC_good f
    | idx c => exact h
  have gs := sum_good ok
  have ds := treeW_desc ok h
  have leaf : treeW D = .leaf (tapeW D) 0 → (∀ c, D ≠ .idx c) → ∃ f, D = .low f ∧ treeW D = .leaf (tapeW D) 0 ∧ leafB 0 (tapeW D) = .tm (some (.ep f .z)) := by
    intro e n
    cases D with
    | idx c => exact absurd rfl (n c)
    | low f =>
      rw [e,Tr.desc] at ds
      exact ⟨f,rfl,e,low_bas ds⟩
  by_cases q : (D.sum.all fun d => d.1.isSome || decide (0 < d.2)) = true
  swap
  · refine .inr (leaf (by unfold treeW; rw [if_neg q]) ?_)
    rintro c rfl
    refine q ?_
    rw [List.all_eq_true]
    rintro ⟨o,f⟩ m
    cases o with
    | some w => rfl
    | none =>
      have : (0:NONote) < f := by
        change (0:NONote).repr < f.repr
        rw [zero_repr]; exact ok.2.1 f m
      simp [this]
  rcases e : D.sum with _|⟨⟨o,f⟩,t⟩
  · refine .inr (leaf (by unfold treeW; rw [if_pos q]; simp only [e]) ?_)
    rintro c rfl
    obtain ⟨w,f,t,e'⟩ := ok.2.2
    rw [Desc.sum,e'] at e; cases e
  · refine .inl ⟨wordW .eps (letW .eps (o.map treeE) f) t,by unfold treeW; rw [if_pos q]; simp only [e],?_⟩
    rw [e] at hs gs
    have k : DK Good' ((o,f)::t) := good_digits gs hs
    rw [aC_cons]
    exact word_WR t (fun u g m => k u g (List.mem_cons_of_mem _ m))
      (let_WR o f fun u q => by subst q; exact k u f List.mem_cons_self)
theorem WR.mono {K K' : Expr → Prop} (h : ∀ u, K u → K' u) {s : Sp} {w : Wd} {y : Tm} (k : WR K s w y) : WR K' s w y := by
  induction k with
  | one => exact .one
  | sm e => exact .sm e
  | put q => exact .put (h _ q)
  | ovr q e => exact .ovr (h _ q) e
  | cat _ _ a b => exact .cat a b
/-- **The comparison of the trees implies that of the sums.** -/
theorem treeW_ll (od : D.Ok) (oe : E.Ok) (hd : Att D) (he : Att E) (h : Tr.le (treeW D) (treeW E) = true) :
    Tm.ll (aC D.sum) (aC E.sum) = true := by
  have lowD : Low (treeW D) := by
    rcases treeW_cases od hd with ⟨w,e,_⟩|⟨f,_,e,b⟩
    · exact .inr ⟨_,_,_,e,_,by rw [Tr.bas,adv_bas]⟩
    · exact .inl ⟨_,by rw [e,Tr.bas,b]⟩
  rcases treeW_cases oe he with ⟨w',e',k'⟩|⟨g,rfl,e',b'⟩
  · rw [e',Tr.le.eq_def] at h
    dsimp only at h
    have noW : Tr.inW (treeW D) w' = false := by
      rw [Bool.eq_false_iff]
      intro h
      rcases in_word k' h with h|⟨u,gu,h,_⟩
      · rw [Tr.inS] at h; cases h
      · rw [low_not _ u (Nat.lt_succ_self _) gu _ lowD] at h; cases h
    rw [noW,Bool.or_false] at h
    rcases treeW_cases od hd with ⟨w,e,k⟩|⟨f,rfl,e,b⟩
    · rw [e] at h
      dsimp only at h
      rcases Bool.or_eq_true_iff.mp h with h|h
      · rw [Tr.le] at h; cases h
      · exact (word_ll (k'.mono fun u gu => tree_hl _ u (Nat.lt_succ_self _) gu) k (Bool.and_eq_true_iff.mp h).2).1
    · rw [e] at h
      dsimp only at h
      rw [Bool.or_false,Tr.le,Tr.bas,b,adv_bas] at h
      have h : tmLe (.ep f .z) (.ep 0 .z) = true := h
      rw [tmLe.eq_def] at h
      simp only [tmLe,Bool.false_or,Bool.and_true] at h
      have le := oLe_repr h
      have z : f = 0 := note_inj (le_antisymm le (by rw [zero_repr]; exact zero_le))
      subst z
      exact z_ll _
  · rw [e',Tr.le,b'] at h
    rcases treeW_cases od hd with ⟨w,e,k⟩|⟨f,rfl,e,b⟩
    · rw [e] at h; cases h
    · rw [e,Tr.bas,b] at h
      have h : tmLe (.ep f .z) (.ep g .z) = true := h
      rw [tmLe.eq_def] at h
      simp only [tmLe,Bool.false_or,Bool.and_true] at h
      rw [low_sum f,low_sum g]
      exact oLe_ll g.2 f.2 h
end Sc

/-- **The comparison of the trees implies that of the points, for all pairs of attained epsilon numbers.** -/
theorem letter_ok (D E : Ix) (a : Att D.d) (b : Att E.d) : LetterOk D E := by
  intro h
  rw [Sc.ofD_aC D.ok,Sc.ofD_aC E.ok]
  exact Sc.mk_hl (Sc.aC_ix _) (Sc.aC_ix _) (Sc.treeW_ll D.ok E.ok a b h)
/-- **`covP` implies `covL` on `OrdP`.** -/
theorem covL_of_covP {P Q : Pat} (p : OrdP P) (q : OrdP Q) (h : covP P Q p q = true) : Wide.covL P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = true :=
  covP_covL_iff.mpr letter_ok P Q p q h

/-- The relation `covL` between tapes of `OrdP`. -/
def covOne (P Q : Pat) (p : OrdP P) (q : OrdP Q) : Bool := Wide.covL P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q)
/-- **One relation on `OrdP`**: it contains `covP` and `covW`, is reflexive and transitive, a well-quasi-order, monotone for the rank, and holds both ways
only for equal ranks. -/
theorem covL_joins :
    (∀ P Q (p : OrdP P) (q : OrdP Q), covP P Q p q = true → covOne P Q p q = true) ∧
    (∀ P Q (p : OrdP P) (q : OrdP Q), Wide.covW P Q (Wide.ordP_ordW p) (Wide.ordP_ordW q) = true → covOne P Q p q = true) ∧
    (∀ P (p : OrdP P), covOne P P p p = true) ∧
    (∀ P Q R (p : OrdP P) (q : OrdP Q) (r : OrdP R), covOne P Q p q = true → covOne Q R q r = true → covOne P R p r = true) ∧
    (∀ (f : ℕ → Pat) (h : ∀ n, OrdP (f n)), ∃ i j, i < j ∧ covOne (f i) (f j) (h i) (h j) = true) ∧
    (∀ P Q (p : OrdP P) (q : OrdP Q) (v w : O), covOne P Q p q = true → HasRankRaw P v → HasRankRaw Q w → v ≤ w) ∧
    ∀ P Q (p : OrdP P) (q : OrdP Q) (v w : O), HasRankRaw P v → HasRankRaw Q w → ((covOne P Q p q = true ∧ covOne Q P q p = true) ↔ v = w) :=
  ⟨fun _ _ p q => covL_of_covP p q,fun _ _ _ _ => Wide.covL_of_covW,fun _ _ => Wide.covL_refl _,fun _ _ _ _ _ _ => Wide.covL_trans,
    fun f h => Wide.covL_wqo f fun n => Wide.ordP_ordW (h n),fun _ _ _ _ _ _ => Wide.covL_rank,fun _ _ _ _ _ _ => Wide.covL_equiv _ _⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.letter_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covL_joins
