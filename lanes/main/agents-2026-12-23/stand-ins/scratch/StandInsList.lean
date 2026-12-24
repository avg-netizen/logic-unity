import LogicUnity.CrossRepo.RoadCrossRootStandInsIdle
import LogicUnity.CrossRepo.RoadCrossRootOrdETest
/-!
# CROSS-ROOT: tapes with idle rows have the ranks of tapes without them, 3: sixteen tapes with seven rows

* **`same_rank`**: for each of the 16 pairs of `pairs`, the first tape (seven rows, outside `OrdE`) and the second tape (in `OrdE`) have one rank.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace StandIns
open OutsideFour (lim sh_up sh_low oneRow OrdE)
variable {U V W A P Q : Pat} {t : Row×ℕ} {a x y : O} {b c h i j n k : ℕ} {T : ℕ → Pat} {F : O → O}

/-! ## Words that act on ranks -/

theorem stub_four (j : ℕ) : BOGainMultiplication.stub j = four 3 4 j := rfl
theorem shift_four (hj : h < c) (jc : j < c) (ci : c ≤ i) (d : ℕ) : mapRow (sh c d) (four h j i) = four h j (i+d) := by
  simp only [mapRow,four,List.map_cons,List.map_nil,sh_low hj,sh_low jc,sh_up ci,sh_up (show c ≤ i+1 by omega)]
  simp; omega
theorem shift_four_up (hj : h < c) (cj : c ≤ j) (ji : j < i) (d : ℕ) : mapRow (sh c d) (four h j i) = four h (j+d) (i+d) := by
  simp only [mapRow,four,List.map_cons,List.map_nil,sh_low hj,sh_up cj,sh_up (show c ≤ i by omega),sh_up (show c ≤ i+1 by omega)]
  simp; omega

theorem step_stub : WStep (fun j => [four 3 4 j]) (fun x => x^x) where
  shift j h d := by simp only [liftAt,List.map_cons,List.map_nil,shift_four (show 3 < j by omega) h le_rfl]
  pos _ _ := by simp
  act U x H g l := H.diagonal g l
  infl x g := (bigger g).le

/-- **A row that never changes the rank may be left out at the end of the word.** -/
theorem WStep.idle (s : WStep T F) {R : ℕ → Row×ℕ} (sh' : ∀ j, 4 < j → ∀ d, mapRow (sh j d) (R j) = R (j+d))
    (k : ∀ U y, 0 < U.length → Weak (U++T (slot U)) y → Weak (U++T (slot U)++[R (slot U)]) y) : WStep (fun j => T j ++ [R j]) F where
  shift j h d := by
    have := s.shift j h d
    simp only [liftAt] at this
    simp only [liftAt,List.map_append,List.map_cons,List.map_nil,this,sh' j h d]
  pos _ _ := by simp
  act U x H g l := by have := k U _ l (s.act H g l); rwa [List.append_assoc] at this
  infl := s.infl

/-- The stub with an idle row. -/
theorem step_stub_idle (s : Bool) : WStep (fun j => [four 3 4 j] ++ [four (if s then 4 else 3) j (j+1)]) (fun x => x^x) :=
  step_stub.idle (fun j h d => by rw [shift_four_up (by split_ifs <;> omega) le_rfl (by omega)]; congr 1; omega) fun U y l H => by
    have := (idle_nil s).row fits_nil (by norm_num : 3 ≤ 3) (by norm_num : 3 < 4) (slot_gt l) H
    simpa [wr,rw] using this

/-- The stub with a closing row over the whole tape. -/
theorem step_cap : WStep (fun j => [four 3 4 j] ++ [nodeRow 4 (j+1)]) (fun x => (x^x)^(ω:O)) where
  shift j h d := by
    have := OutsideFour.lift_node_low (c:=j) (p:=4) (q:=j+1) h (by norm_num) h (by omega) d
    simp only [liftAt,List.map_cons,List.map_nil] at this
    simp only [liftAt,List.map_append,List.map_cons,List.map_nil,shift_four (show 3 < j by omega) h le_rfl,this]
    congr 3; omega
  pos _ _ := by simp
  act U x H g l := by
    have H' : Weak (U++[four 3 4 (slot U)]) (x^x) := H.diagonal g l
    have := H'.omega (g.trans (bigger g)) (by simp)
    rwa [slot_add,List.append_assoc] at this
  infl x g := (bigger g).le.trans (left_le_opow _ omega0_pos)

theorem step_cap_dead : WStep (fun j => ([four 3 4 j] ++ [nodeRow 4 (j+1)]) ++ [four 3 j (j+2)]) (fun x => (x^x)^(ω:O)) :=
  step_cap.idle (fun j h d => by rw [shift_four_up (by omega) le_rfl (by omega)]; congr 1; omega) fun U y l H => by
    rw [← List.append_assoc] at H
    have := H.four_dead (by norm_num) (by norm_num) (slot_gt l)
    rw [slot_add,slot_add,List.append_assoc U] at this
    exact this

/-- A closing row over an idle row of the first kind. -/
theorem Weak.idle_after (H : Weak (A++[four b c (slot A)]++W) a) (b3 : 3 ≤ b) (bc : b < c) (cj : c < slot A) :
    Weak (closeAt (A++[four b c (slot A)]++W) [four b (slot A) (slot (A++[four b c (slot A)]++W))]) a := by
  have all : ∀ n, ∃ W', sequence (A++[four b c (slot A)]++W) [four b (slot A) (slot (A++[four b c (slot A)]++W))] n = A++[four b c (slot A)]++W' ∧
      Weak (A++[four b c (slot A)]++W') a := fun n => by
    induction n with
    | zero => exact ⟨W,sequence_zero _ _,H⟩
    | succ n ih =>
      obtain ⟨W',e,H'⟩ := ih
      have s := sequence_slot (A++[four b c (slot A)]++W) [four b (slot A) (slot (A++[four b c (slot A)]++W))] n
      have g : slot A < slot (A++[four b c (slot A)]++W) := by rw [slot_add,slot_add]; simp; omega
      have D := H'.four_dead b3 bc cj
      refine ⟨W'++[four b (slot A) (slot (A++[four b c (slot A)]++W'))],?_,by rw [← List.append_assoc]; exact D⟩
      rw [sequence_step,e,← List.append_assoc,← e,s,liftAt,List.map_cons,List.map_nil,shift_four (by omega) g le_rfl]
  exact close_const (H.four_dead b3 bc cj) (by simp) fun n => by obtain ⟨W',e,H'⟩ := all n; rw [e]; exact H'

/-! ## The pairs -/

/-- Rules 5 and 2, at most `n` times. -/
def fives : ℕ → Pat → Pat
  | 0, P => P
  | n+1, P => if Raw.case P = .M then match M P with | some Q => fives n Q | none => P else
    if Raw.case P = .del then fives n P.dropLast else P
theorem fives_rank : ∀ (n : ℕ) (P : Pat), HasRankRaw (fives n P) x → HasRankRaw P x
  | 0, _, h => h
  | n+1, P, h => by
    unfold fives at h
    split_ifs at h with c d
    · cases e : M P with
      | none => rw [e] at h; exact h
      | some Q => rw [e] at h; exact .trans c e (fives_rank n Q h)
    · exact .del d (fives_rank n _ h)
    · exact h

/-- `S`, one closing row, the stub, and `W`. -/
def head (W : Pat) : Pat := stem ++ (oneRow ++ [four 3 4 5] ++ W)

theorem one_weak : Weak oneRow (ω:O) := of_block OutsideFour.one_block
theorem stub_weak : Weak (oneRow ++ [four 3 4 5]) ((ω:O)^(ω:O)) := one_weak.diagonal one_lt_omega0 (by decide)
theorem big_stub : 1 < (ω:O)^(ω:O) := one_lt_omega0.trans (bigger one_lt_omega0)

theorem idle_rank (s : Bool) {w : List (Option ℕ)} (d : Idle s w) : Weak (oneRow ++ [four 3 4 5] ++ wr (if s then 4 else 3) 5 w) ((ω:O)^(ω:O)) :=
  d (A:=oneRow) (b:=3) (c:=4) le_rfl (by norm_num) (by decide) stub_weak

/-- The first entry of the idle row. -/
def hd (s : Bool) : ℕ := if s then 4 else 3

theorem row_weak (s : Bool) : Weak (oneRow ++ [four 3 4 5] ++ [four (hd s) 5 6]) ((ω:O)^(ω:O)) := by
  have := idle_rank s ((idle_nil s).row fits_nil)
  simpa [wr,rw,hd] using this

/-- `(0,1,2,4,·,·)`. -/
theorem pair_one (s : Bool) : ∃ x, HasRankRaw (head [four (hd s) 5 6,nodeRow 4 7]) x ∧ HasRankRaw (head [nodeRow 4 6]) x :=
  ⟨_,((row_weak s).omega big_stub (by simp)).rank,(stub_weak.omega big_stub (by decide)).rank⟩

theorem two_weak : Weak [nodeRow 3 4,nodeRow 4 5] ((1*ω)^(ω:O)) :=
  (of_block unit).first.omega (by rw [one_mul]; exact one_lt_omega0) (by decide)
/-- `(0,1,2,4,·,·)` and a closing row over it. -/
theorem pair_two (s : Bool) : ∃ x, HasRankRaw (head [four (hd s) 5 6,nodeRow 4 7,nodeRow 7 8]) x ∧ HasRankRaw (head [nodeRow 4 6,nodeRow 6 7]) x := by
  refine ⟨_,?_,(stub_weak.opow big_stub (by decide) two_weak).rank⟩
  have := ((row_weak s).opow big_stub (by simp) two_weak).rank
  cases s <;> exact this

/-- `(0,1,2,5,·,·)`. -/
theorem pair_three (s : Bool) : ∃ x, HasRankRaw (head [four (hd s) 5 6,nodeRow 5 7]) x ∧ HasRankRaw (head [nodeRow 5 6]) x := by
  refine ⟨_,?_,(step_stub.close one_weak one_lt_omega0 (by decide)).rank⟩
  have := ((step_stub_idle s).close one_weak one_lt_omega0 (by decide)).rank
  cases s <;> exact this

/-- `(0,1,2,6,·,·)`. -/
theorem pair_four (s : Bool) : ∃ x, HasRankRaw (head [four (hd s) 5 6,nodeRow 6 7]) x ∧ HasRankRaw (head []) x := by
  refine ⟨_,?_,stub_weak.rank⟩
  have := (idle_rank s (Idle.grp 1 fits_nil (idle_nil s))).rank
  cases s <;> exact this
/-- `(0,1,2,6,·,·)` and a closing row over it. -/
theorem pair_five (s : Bool) : ∃ x, HasRankRaw (head [four (hd s) 5 6,nodeRow 6 7,nodeRow 7 8]) x ∧ HasRankRaw (head []) x := by
  refine ⟨_,?_,stub_weak.rank⟩
  have := (idle_rank s (Idle.lap s)).rank
  cases s <;> exact this

/-- The idle row after `(0,1,2,5,·,·)`. -/
theorem pair_six : ∃ x, HasRankRaw (head [nodeRow 5 6,four 3 5 7,nodeRow 7 8]) x ∧ HasRankRaw (head [nodeRow 5 6]) x := by
  have H : Weak (oneRow ++ [four 3 4 (slot oneRow)] ++ [nodeRow 5 6]) _ := step_stub.close one_weak one_lt_omega0 (by decide)
  exact ⟨_,(H.idle_after le_rfl (by norm_num) (by decide)).rank,H.rank⟩

/-- The idle row between `(0,1,2,4,·,·)` and `(0,1,2,5,·,·)`. -/
theorem pair_seven : ∃ x, HasRankRaw (head [nodeRow 4 6,four 3 5 7,nodeRow 5 8]) x ∧ HasRankRaw (head [nodeRow 4 6,nodeRow 5 7]) x :=
  ⟨_,(step_cap_dead.close one_weak one_lt_omega0 (by decide)).rank,(step_cap.close one_weak one_lt_omega0 (by decide)).rank⟩

/-- The last two rows after `S (0,1,2,3,4,5) (3,4,5,6)`, and the rows of the tape in `OrdE`. -/
def pairs : List (Pat × Pat) :=
  ([false,true].flatMap fun s =>
    [([four (hd s) 5 6,([0,1,2,4,7,8],3)],[nodeRow 4 6]),
     ([four (hd s) 5 6,([3,4,7,8],1)],[nodeRow 4 6,nodeRow 6 7]),
     ([four (hd s) 5 6,([0,1,2,5,7,8],3)],[nodeRow 5 6]),
     ([four (hd s) 5 6,([3,4,5,7,8],2)],[nodeRow 5 6]),
     ([four (hd s) 5 6,([0,1,2,6,7,8],3)],[]),
     ([four (hd s) 5 6,([3,4,5,6,7,8],3)],[]),
     ([four (hd s) 5 6,([3,4,6,7,8],2)],[])]) ++
  [([([0,1,2,5,6,7],3),([4,5,7,8],1)],[nodeRow 5 6]),
   ([([0,1,2,4,6,7],3),([4,5,7,8],1)],[nodeRow 4 6,nodeRow 5 7])]

theorem via {W L Z : Pat} (n : ℕ) (e : fives n (head W) = head L) (h : ∃ x, HasRankRaw (head L) x ∧ HasRankRaw (head Z) x) :
    ∃ x, HasRankRaw (head W) x ∧ HasRankRaw (head Z) x := by
  obtain ⟨x,a,b⟩ := h
  exact ⟨x,fives_rank n _ (e ▸ a),b⟩

/-- **Sixteen tapes with seven rows outside `OrdE`, and for each a tape of `OrdE` with the same rank.** -/
theorem same_rank : pairs.length = 16 ∧ ∀ p ∈ pairs, (head p.1).length = 7 ∧ Valid (head p.1) ∧ ¬ OrdE (head p.1) ∧ OrdE (head p.2) ∧
    ∃ x, HasRankRaw (head p.1) x ∧ HasRankRaw (head p.2) x := by
  refine ⟨by decide,fun p m => ⟨?_,?_,?_,?_,?_⟩⟩
  · exact (by decide : ∀ p ∈ pairs, (head p.1).length = 7) p m
  · exact valid_iff_syntax.mpr ((by decide +kernel : ∀ p ∈ pairs, LogicUnity.CrossRepo.OmegaLinedSeeds.patternSyntax (head p.1) = true) p m)
  · obtain ⟨k,_,h⟩ := (by decide +kernel : ∀ p ∈ pairs, ∃ k ∈ [6,8,10,12], OrdETest.inET k (head p.1) = some false) p m
    exact OrdETest.noE h
  · exact OrdETest.yesE (k:=8) ((by decide +kernel : ∀ p ∈ pairs, OrdETest.inET 8 (head p.2) = some true) p m)
  · simp only [pairs,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact pair_one false
    · exact via 40 (by decide +kernel) (pair_two false)
    · exact pair_three false
    · exact via 40 (by decide +kernel) (pair_three false)
    · exact pair_four false
    · exact via 40 (by decide +kernel) (pair_four false)
    · exact via 40 (by decide +kernel) (pair_five false)
    · exact pair_one true
    · exact via 40 (by decide +kernel) (pair_two true)
    · exact pair_three true
    · exact via 40 (by decide +kernel) (pair_three true)
    · exact pair_four true
    · exact via 40 (by decide +kernel) (pair_four true)
    · exact via 40 (by decide +kernel) (pair_five true)
    · exact via 40 (by decide +kernel) pair_six
    · exact via 40 (by decide +kernel) pair_seven

end StandIns
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.StandIns.same_rank
