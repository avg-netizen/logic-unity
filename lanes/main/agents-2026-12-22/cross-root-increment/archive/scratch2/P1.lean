import LogicUnity.CrossRepo.RoadCrossRootIncWord

/-!
# CROSS-ROOT: words in the epsilon step and the interior pointer as program clauses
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
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

local notation "εF" => (fun a : O => ε_ a)

variable {T : ℕ → Pat} {F : O → O} {U V W X Y E : Pat} {i n : ℕ} {u v w : Expr} {s : Cnf}
variable {z : O} {r₁ r₂ : Result} {r₃ : Letters}

/-! ## The compiler's block keeps a spare step -/

/-- `record_hits` with the spare inscribed step that `run_move` returns. -/
theorem record_spare (g : Jumps T F) (u₁ : Recorded (ceilingRows T n) T F i r₁ (u.val F))
    (v₁ : Recorded (ceilingRows T n) T F i r₂ (v.val F))
    (s₁ : Written (ceilingRows T n) T F i r₃ (cnfVal F s))
    (p : Proper F i u v s) (l : i ≤ n) :
    ∃ out, Hits (record T i r₁ r₂ r₃) out ∧
      Spare (ceilingRows T n) (writeAtPair (lifted T i) r₁.1 r₂.1) out.1 (headVal F i u v s) := by
  have h : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  have t := head_data g i u v s
  have m := ((u₁.past.earlier t.1).merge (v₁.past.earlier p.coeff)).merge
    (s₁.past.earlier p.last)
  obtain ⟨U,z,k,o,c,d,a⟩ := choose_spec h g u₁.here v₁.here (root_spare g l)
    (u.val_ge_coreBound g) t.1 m
  have b := u₁.past.bounds g v₁.past s₁.past c a (v.val_pos g)
  have q := support g i
  obtain ⟨Y,r,y⟩ := run_move h q u₁.here v₁.here o s₁.cost b s₁.sz
    (strong.trans_le (v.val_ge_coreBound g)) p.coeff d
  exact ⟨(Y,_),k.next (r.next (ret_hits _)),y⟩

theorem step_inscribe (A : ℕ → ℕ → Pat) (W : Pat) (S : ℕ → Pat) (j : ℕ) :
    S j <+: inscribe A W S j := by
  unfold inscribe Product.attach
  exact List.prefix_append _ _

/-- The base step with its feedback row begins every inscribed step of every stage. -/
theorem feed_stage (T : ℕ → Pat) (V W : Pat) (j : ℕ) : ∀ i : ℕ,
    feed T j <+: inscribe (atBlock V) W (lifted T i) j
  | 0 => (feed_upgrade T j).trans (feedback_cap_prefix T V W j)
  | i+1 => by
    have a : feed T j <+: lifted T 1 j := by
      rw [show lifted T 1 = largeRows (lifted T 0) from lifted_succ T 0]
      exact ((feed_upgrade T j).trans (upgrade_move T j)).trans
        (by unfold largeRows capStep; exact List.prefix_append _ _)
    exact (a.trans (lifted_prefix (Nat.succ_le_succ (Nat.zero_le i)) j)).trans
      (step_inscribe _ _ _ _)

/-- **The block of a described tape, with the feedback row of the base step in place.** For
any tape that `describe` parses, Codex's `writeExpr` halts on a block of the same rank
containing the seed block, and the base step with its feedback row over that block is in
place in the root given by the stages of the description. -/
theorem written_fed (g : Jumps T F) {P : Pat} (k : describe (T 5) P = some w) :
    ∃ r, Hits (writeExpr T w) r ∧ Block r.1 (w.val F) ∧ (ω:O)^(w.val F) = w.val F ∧
      factorRows <+: r.1 ∧
      InPlace (ceilingRows T (lastStage w)) (r.1 ++ feed T (slot r.1)) := by
  obtain ⟨_,_,cl,_⟩ := describe_in g k
  have pw := described_printable g k
  cases w with
  | seed =>
    have sp := root_spare (T:=T) (F:=F) g (le_refl 0)
    refine ⟨(factorRows,[]),?_,sp.block,sp.eps,sp.factor,sp.free.trans (.pre ?_ (.refl _))⟩
    · rw [writeExpr]
      exact ret_hits _
    · refine (List.prefix_append_right_inj _).mpr ?_
      exact ((feed_upgrade T _).trans (upgrade_move T _)).trans
        (by unfold largeRows capStep; exact List.prefix_append _ _)
  | move i u v s =>
    obtain ⟨pr,cu,cv,cs,ss⟩ := cl
    obtain ⟨_,pu,pv,ps⟩ := pw
    have a : lastStage (.move i u v s) ≤ lastStage (.move i u v s) := le_rfl
    conv at a => lhs; rw [lastStage]
    simp only [max_le_iff] at a
    obtain ⟨A,h₁,g₁⟩ := (write_spec_aux g (lastStage (.move i u v s)) (u.wt+1)).1 i u
      (by omega) a.2.1 pu cu
    obtain ⟨B,h₂,g₂⟩ := (write_spec_aux g (lastStage (.move i u v s)) (v.wt+1)).1 i v
      (by omega) a.2.2.1 pv cv
    obtain ⟨C,h₃,g₃⟩ := (write_spec_aux g (lastStage (.move i u v s)) (cnfWt s+1)).2 i s
      (by omega) a.2.2.2 ps cs ss
    obtain ⟨out,R,y⟩ := record_spare g g₁ g₂ g₃ pr a.1
    refine ⟨out,?_,y.block,y.eps,y.factor,y.free.trans (.pre ?_ (.refl _))⟩
    · rw [writeExpr]
      exact h₁.next (h₂.next (h₃.next R))
    · exact (List.prefix_append_right_inj _).mpr (feed_stage T _ _ _ i)

/-! ## Naming an index step over such a block -/

/-- A tape with one more row in place in a root is named at that root, by Codex's search. -/
theorem atRoot_place (g : Jumps T F) {Z : Pat} {t : Row × ℕ}
    (d : InPlace (ceilingRows T n) (Z ++ [t])) :
    ∃ c, Hits (atRoot T n Z) c ∧ nameChild T (n,c) = some (stem ++ Z) := by
  have tb : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  obtain ⟨xs,w⟩ := reach_walk (d.reaches tb)
  have p : stem ++ Z <+: stem ++ (Z ++ [t]) :=
    (List.prefix_append_right_inj _).mpr (List.prefix_append ..)
  obtain ⟨c,k⟩ := located_at g (n:=n) w (k:=(stem ++ Z).length) (by simp; omega) (by simp)
  rw [← List.prefix_iff_eq_take.mp p] at k
  have b : nameChild T (n,c) = some (stem ++ Z) := k
  obtain ⟨m,ij,e⟩ := search_halts (p:=fun p : ℕ × ℕ =>
    decide (nameChild T (n,p.1) = some (stem ++ Z))) (i:=(c,0)) (by simp [b])
  exact ⟨ij.1,⟨m,by simp [atRoot,thenDo,e,ret]⟩,of_decide_eq_true (search_some e)⟩

/-- **The index step of the base step over a block with the feedback row in place is named.**
The letter is any block that is in place in the block together with one more row. -/
theorem fed_named (g : Jumps T F) (hY : Block Y z) (eY : (ω:O)^z = z) (fY : factorRows <+: Y)
    (d : InPlace (ceilingRows T n) (Y ++ feed T (slot Y))) {t : Row × ℕ}
    (dX : InPlace Y (X ++ [t])) :
    ∃ c, Hits (atRoot T n (Y ++ Product.placed T X (slot Y))) c ∧
      nameChild T (n,c) = some (stem ++ (Y ++ Product.placed T X (slot Y))) := by
  have lY : 0 < Y.length := List.IsPrefix.length_le (front_of_factor fY)
  have d2 := d.trans (fed_inplace g hY eY lY dX)
  rw [place_at,layer_snoc,← place_at] at d2
  exact atRoot_place g d2

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
