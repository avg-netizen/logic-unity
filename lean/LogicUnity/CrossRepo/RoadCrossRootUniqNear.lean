import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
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
open Compose (Tm)

theorem emit_len (T : ℕ → Pat) (c : ℕ) (hT : ∀ j, (T j).length = c) : ∀ (ds : Digits) (U : Pat),
    (emitDigits T U ds).length = U.length+(ds.map fun d => (c+d.1.length)*d.2).sum
  | [], U => by simp [emitDigits]
  | (X,k)::ds, U => by
    rw [emitDigits,emit_len T c hT ds,Product.sequence,List.length_append,RawTransientClosure.copies_len,
      Product.placed,List.length_append,relabel_len,hT]
    simp only [List.map_cons,List.sum_cons]; omega

theorem eC_nat : ∀ {e : ONote} {k : ℕ}, natOf e = some k → eC e = 2+k
  | .zero, _, h => by cases h; rfl
  | .oadd .zero n .zero, _, h => by
    cases h
    have q : ONote.oadd .zero n .zero ≠ omegaNote.1 := by intro e; cases e
    rw [eC,if_neg q]; simp [nN]

theorem dig_cost : ∀ {o : ONote}, o.NF → o.repr < (ω:O)^(ω:O) →
    ((Compose.Tm.epsDig o).map fun d => (2+d.1.length)*d.2).sum = wN eC o
  | .zero, _, _ => rfl
  | .oadd e n a, h, l => by
    have lo : (ω:O)^e.repr ≤ (ONote.oadd e n a).repr :=
      (Ordinal.le_mul_left _ (by exact_mod_cast n.pos)).trans le_self_add
    obtain ⟨k,hk⟩ := Compose.Tm.natOf_total h.fst ((opow_lt_opow_iff_right one_lt_omega0).mp (lo.trans_lt l))
    have r : a.repr < (ω:O)^(ω:O) := le_add_self.trans_lt l
    rw [Compose.Tm.epsDig,List.map_cons,List.sum_cons,dig_cost h.snd r,wN,eC_nat hk,hk]
    change (2+(finitePowerBlocks k).length)*(n:ℕ)+_ = _
    rw [finitePowerBlocks,RawTransientClosure.copies_len]
    change (2+1*k)*(n:ℕ)+_ = _
    rw [one_mul,Nat.mul_comm]

theorem atom_tape (f : NONote) : Compose.Tm.pTape (.ep f .z) = epsilonBody (Compose.Tm.epsDig f.1) := by
  change product (epsilonBody (Compose.Tm.epsDig f.1)) [] = _
  simp [product,liftAt]

/-- The in-place block of a low rank has exactly the length of the class. -/
theorem place_len {f : NONote} (l : f.repr < (ω:O)^(ω:O)) :
    (Compose.Tm.pTape (.ep f .z)).length = cD (.low f) := by
  rw [atom_tape,epsilonBody,emit_len epsStep 2 (fun _ => rfl),dig_cost f.2 l]
  rfl

/-- The in-place block and the tape of the class have the same length at every rank `ε_f`, `f < ω^ω`. -/
theorem place_class {f : NONote} (l : f.repr < (ω:O)^(ω:O)) :
    (Compose.Tm.pTape (.ep f .z)).length = (tapeS (.low f)).length := by
  rw [place_len l,tapeS_len (D := .low f) (.inl l)]

/-- They are not the same tape. -/
theorem place_other : Compose.Tm.pTape (.ep 0 .z) ≠ tapeS (.low 0) := by decide

/-- **Cone bound, for every tape.** If the initial node over a block `X` lies in place above `B`, then every tape
of the rank of `X` in a cone through `stem ++ B` has at least the rows of `stem ++ X`. -/
theorem cone_floor {N B X P : Pat} {a b : O} (h : Root N) (w : Reaches N (stem++B)) (bB : Block B b)
    (bX : Block X a) (d : InPlace B (Calc.initial X)) (u : Reaches N P) (r : HasRankRaw P a) :
    (stem++X).length ≤ P.length := by
  obtain ⟨Q,q,c,e,_⟩ := initial_nav bB bX d
  have rq : HasRankRaw Q (a+1) := .succ c (by rw [e]; exact bX.rank)
  obtain ⟨x,rx⟩ := h.ranked
  have t := cone_chain (raw_calls_accessible rx) h u (w.trans q) r rq (lt_add_one a)
  rcases reach_cases t with g|⟨C,⟨i,s⟩,rc⟩
  · exact absurd (hasRankRaw_unique rq (g ▸ r)) (lt_add_one a).ne'
  have eC : C = stem++X := by
    simp only [rawStep,c] at s
    split_ifs at s
    rw [← e]; exact (Option.some.inj s).symm
  exact flat_len (eC ▸ rc) bX.root bX.rank r

/-- The in-place block is shortest among all tapes of its rank in the cones of the chain. -/
theorem family_least {T : ℕ → Pat} {F : O → O} (g : Jumps T F) {n : ℕ} {P : Pat} {t : Tm}
    (h : Compose.Tm.Nf t) (l : Compose.Tm.val t < powerLimit)
    (u : Reaches (family T n) P) (r : HasRankRaw P ((ω:O)^Compose.Tm.val t)) :
    (stem++Compose.Tm.pTape t).length ≤ P.length := by
  have q := (rootAt g n).1
  refine cone_floor q (reach_pre q ?_ (by simp; omega)) factor_block (Compose.Tm.pTape_block h l)
    (Compose.Tm.pTape_place h l) u r
  exact (List.prefix_append_right_inj _).mpr (List.prefix_append ..)

theorem family_eps {T : ℕ → Pat} {F : O → O} (g : Jumps T F) {n : ℕ} {P : Pat} {f : NONote}
    (l : f.repr < (ω:O)^(ω:O)) (u : Reaches (family T n) P) (r : HasRankRaw P (ε_ f.repr)) :
    (stem++tapeS (.low f)).length ≤ P.length := by
  rw [List.length_append,← place_class l,← List.length_append]
  refine family_least g (Compose.Tm.nf_atom f) ?_ u ?_
  · rw [Compose.Tm.val_atom]; exact epsilon_jump.normal.strictMono l
  · rw [Compose.Tm.val_atom]; rwa [Compose.Tm.eps_fix]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
