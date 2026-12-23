import LogicUnity.CrossRepo.RoadCrossRootUniqMix
/-!
# An admitted source is found again from its form

The rank of an admitted move lies above the rank of its coefficient, so the normal form keeps the move, and
`sO` returns the source. Hence the image of a source is not shorter than the cost of its form.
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

/-- The coefficient of an admitted move has smaller rank than the move. -/
theorem coef_lt {p q : Src} (h : (Src.mv p q).lv4.isSome = true) :
    q.term.rank εF < (Src.mv p q).term.rank εF := by
  have g := epsilon_jump
  have v := g.normal
  have e := g.eps
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨n,k,hp,hq,rfl,cs⟩ := Src.lv4_mv hm
  obtain ⟨_,_,_,_,tw⟩ := Src.spec4 g _ _ hm
  obtain ⟨t0,_,_⟩ := tw p q n rfl hp
  obtain ⟨_,lop,hip,_,_⟩ := Src.spec4 g p n hp
  obtain ⟨_,_,hiq,_,tq⟩ := Src.spec4 g q k hq
  rcases cs with c|⟨c,kn,sm⟩|⟨c,kn,ns,ls⟩
  · rw [Src.ht4_led hp hq c] at t0
    exact (hiq.trans_le (zr_mono g (Nat.succ_le_succ c))).trans t0
  · subst kn
    cases q with
    | seed => cases sm
    | mv p2 q2 =>
      have ea : p.term.rank εF = p2.term.rank εF := (Mixed.exactEq_iff g _ _).mp sm
      obtain ⟨n2,_,hp2,_,e2,_⟩ := Src.lv4_mv hq
      obtain rfl : n = n2 := by omega
      obtain ⟨_,t2,_⟩ := tq p2 q2 n rfl hp2
      rw [← ea] at t2
      rw [Src.ht4_same hp hq c sm] at t0
      exact t2.trans t0
  · subst kn
    cases q with
    | seed => cases ls
    | mv p2 q2 =>
      have la : p2.term.rank εF < p.term.rank εF := (Mixed.exactLt_iff g _ _).mp ls
      obtain ⟨n2,_,hp2,_,e2,_⟩ := Src.lv4_mv hq
      obtain rfl : n = n2 := by omega
      obtain ⟨_,_,t3⟩ := tq p2 q2 n rfl hp2
      rw [Src.ht4_less hp hq c ns] at t0
      have sp1 := next_spec (level_normal v e (p.term.rank εF) 1) (Calc.zr εF (n+1))
      have spz := next_spec (level_normal v e (p.term.rank εF) (Calc.zr εF (n+1))) (Calc.zr εF (n+1))
      refine lt_trans ?_ t0
      rw [rB_succ]
      change _ < nextOf (level (p.term.rank εF) εF (Calc.zr εF (n+1))) (Calc.zr εF (n+1))
      refine (t3 _ la hip).trans_le (sp1.2 ⟨spz.1.1,?_⟩)
      have o1 : (1:O) ≤ Calc.zr εF (n+1) := strong.le.trans (zr_mono g (Nat.zero_le (n+1)))
      exact thin v e le_rfl o1 (zero_lt_one.trans_le o1) spz.1.2

theorem seed_lt_mv {p q : Src} (h : (Src.mv p q).lv4.isSome = true) :
    Mixed.seed.rank εF < (Src.mv p q).term.rank εF := by
  have g := epsilon_jump
  obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨n,k,_,_,rfl,_⟩ := Src.lv4_mv hm
  obtain ⟨_,lo,_⟩ := Src.spec4 g _ _ hm
  rw [seed_rank g]
  exact ((zr_lt g 0).trans_le (zr_mono g (by omega))).trans_le lo

/-- The form of a move without a word. -/
theorem form_move (p q : Src) : Mixed.Normal.form (Src.mv p q).term =
    Mixed.Normal.collapse 0 (Mixed.Normal.form p.term) (Mixed.Normal.form q.term) [] := rfl

/-- **An admitted move is its own form.** -/
theorem form_mv {p q : Src} (h : (Src.mv p q).lv4.isSome = true) : Mixed.Normal.form (Src.mv p q).term =
    .move 0 (Mixed.Normal.form p.term) (Mixed.Normal.form q.term) [] := by
  have g := epsilon_jump
  obtain ⟨_,wp,_⟩ := form_data g p.term
  obtain ⟨_,wq,vq⟩ := form_data g q.term
  obtain ⟨_,_,vm⟩ := form_data g (Src.mv p q).term
  have wm : (Expr.move 0 (Mixed.Normal.form p.term) (Mixed.Normal.form q.term) []).WF εF :=
    ⟨wp,wq,trivial,trivial⟩
  have a := coef_lt h
  have b := seed_lt_mv h
  rw [form_move] at vm ⊢
  unfold Mixed.Normal.collapse at vm ⊢
  dsimp only at vm ⊢
  split_ifs at vm ⊢ with c d
  · exact absurd (vq.symm.trans vm) a.ne
  · exact absurd (show Mixed.seed.rank εF = _ from vm) b.ne
  · rfl

/-- **The source is found again from its form.** -/
theorem sO_form : ∀ p : Src, p.lv4.isSome = true → sO (Mixed.Normal.form p.term) = some p
  | .seed, _ => by rw [show Mixed.Normal.form Src.seed.term = .seed from rfl,sO]
  | .mv p q, h => by
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨n,k,hp,hq,_⟩ := Src.lv4_mv hm
    have ip := sO_form p (by rw [hp]; rfl)
    have iq := sO_form q (by rw [hq]; rfl)
    rw [form_mv h,sO,if_pos ⟨rfl,rfl⟩,ip,iq,Option.bind_some,Option.bind_some,
      if_pos ⟨h,by rw [form_mv h]; exact eqE_refl _⟩]

/-- **No literal source is shorter than the cost of its form.** -/
theorem src_len (p : Src) (h : p.lv4.isSome = true) :
    cE (Mixed.Normal.form p.term) ≤ (Src.im4 epsStep p).length := cE_src _ (sO_form p h)

/-- **All literal leaves, sources and cuts are long.** -/
theorem longLits : LongLits where
  leaf := fun _ _ _ h => leaf_short h
  src := src_len
  cut := fun _ _ _ h => cut_short h

/-- Every tree has long leaves. -/
theorem Tr.long (t : Tr) : t.Long := Tr.long_of longLits t

/-- **The value is a shortest tape of the whole class of its rank**, without a hypothesis on literals. -/
theorem canonS_shortest {P P' Q : Pat} (h : canonS P = some Q) (h' : TreeIn P') {x : O} (hx : HasRankRaw P x)
    (hy : HasRankRaw P' x) : Q.length ≤ P'.length := canonS_all longLits h h' hx hy

/-- The rows of a description are the least number of rows of a tree with it. -/
theorem tapeS_shortest {D : Desc} (ok : D.Ok) (h : Att D) :
    TreeBase (tapeS D) ∧ Reads (tapeS D) D ∧ (tapeS D).length = cD D ∧
    ∀ t : Tr, t.desc = some D → cD D ≤ t.rows.length := by
  obtain ⟨a,b,_,l,m⟩ := tapeS_least ok h
  exact ⟨a,b,l,fun t ht => l ▸ m t t.long ht⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
