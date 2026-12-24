import LogicUnity.CrossRepo.RoadCrossRootStandInsList
/-!
# CROSS-ROOT: rows that square a factor, and closing rows over them

After a tape over `L` stand the row `(0,1,2,3,j,j+1)` (a factor `ω`) and rows `(h,j,i,i+1)/1` with `4 ≤ h < j`, `j` the place of that row.
Rule 5 at such a row copies everything from `j` on, as one more factor: the factor is squared.

* **`Mult`**: a word of such rows and closing rows gives a factor that does not depend on the tape before it.
* **`Mult.row`**, **`Mult.grp`**: one more row squares it; one more closing row gives the supremum of the iterates.
* **`same_rank_square`**: seven more tapes with seven rows outside `OrdE` have the ranks of tapes in `OrdE`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOLiteralRankAlternatives BOGainSeriesValue
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace StandIns
open OutsideFour (lim sh_up sh_low oneRow OrdE)
variable {U V W A L P Q : Pat} {t : Row×ℕ} {a m x y : O} {b c h i j n k : ℕ}

/-- The word `w` after `(0,1,2,3,j,j+1)` gives the factor `m`. -/
def Mult (w : List (Option ℕ)) (m : O) : Prop := ∀ ⦃L a h⦄, 4 ≤ h → h < slot L → Weak L a →
  Weak (L++[nodeRow 3 (slot L)]++wr h (slot L) w) (a*m)

theorem mult_nil : Mult [] ω := fun L a h _ _ H => by simpa [wr] using H.first

theorem remap_three (h4 : 4 ≤ h) (hj : h < j) (ji : j < i) : remap (four h j i) (nodeRow 3 j) = some (nodeRow 3 i) := by
  simp only [remap,nodeRow,if_neg (show 3 ≠ 0 by omega),four,ap,fromEnd,optMap,entry_low (show 0 < h by omega) hj ji,
    entry_low (show 1 < h by omega) hj ji,entry_low (show 2 < h by omega) hj ji,entry_low (show 3 < h by omega) hj ji,
    entry_high hj le_rfl ji.le,entry_high hj (Nat.le_succ j) ji]
  simp; omega

/-- **One more row squares the factor.** -/
theorem Mult.row {w : List (Option ℕ)} (f : Fits w) (d : Mult w m) : Mult (w++[none]) (m*m) := by
  intro L a h h4 hj H
  have R := d h4 hj H
  have len : slot (L++[nodeRow 3 (slot L)]++wr h (slot L) w) = slot L+1+w.length := by rw [slot_add,slot_add,wr_len]; rfl
  have ji : slot L < slot L+1+w.length := by omega
  have Z := d (L:=L++[nodeRow 3 (slot L)]++wr h (slot L) w) (h:=slot L) (by omega) (by omega) R
  rw [len,mul_assoc] at Z
  rw [wr_snoc,← List.append_assoc]
  have rowA : RowAt (slot (L++[nodeRow 3 (slot L)]++wr h (slot L) w)) (four h (slot L) (slot L+1+w.length)) := by
    rw [len]; exact four_at (by omega) hj ji
  have v := valid_snoc R.valid (by rw [← slot_eq']; exact rowA)
  have cp : copied (stem++(L++[nodeRow 3 (slot L)]++wr h (slot L) w)++[four h (slot L) (slot L+1+w.length)]) =
      some (stem++(L++[nodeRow 3 (slot L)]++wr h (slot L) w++[nodeRow 3 (slot L+1+w.length)]++wr (slot L) (slot L+1+w.length) w)) := by
    rw [copy_stem v (show 4 ≤ slot L by omega),Product.body,four_span]
    have e : (stem++(L++[nodeRow 3 (slot L)]++wr h (slot L) w)).drop (slot L-1) = nodeRow 3 (slot L) :: wr h (slot L) w := by
      rw [List.append_assoc L,← List.append_assoc stem L,← slot_len L,List.drop_left]; rfl
    rw [e,List.take_of_length_le (by simp; omega)]
    simp only [optMap]
    rw [remap_three h4 hj ji,wr_optMap (by omega) hj w f le_rfl]
    simp [List.append_assoc]
  have tag : Raw.case (stem++(L++[nodeRow 3 (slot L)]++wr h (slot L) w)++[four h (slot L) (slot L+1+w.length)]) = .M := by
    rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp)]
    exact kind_concat (q:=stem++(L++[nodeRow 3 (slot L)]++wr h (slot L) w)) (s:=[h,slot L,slot L+1+w.length,slot L+1+w.length+1]) (l:=1) (by simp; omega) |>.trans
      (by rw [if_neg (by simp),if_neg (by simp)])
  have step := M_of_triv cp (fun r m z => by simpa using Z.stable [] r m z)
  exact R.snoc rowA (by show suitable (four _ _ _).1 = false; simp [suitable,four]) (four_form (by omega) hj ji) (.trans tag step Z.rank)

/-- The factor after a row of the second kind and `k` closing rows over everything from it on. -/
noncomputable def sq : ℕ → O → O
  | 0, m => m*m
  | k+1, m => ⨆ n : ℕ, (sq k)^[2^(n+1)] m

/-- **One more group.** -/
theorem Mult.grp : ∀ (k : ℕ) {w : List (Option ℕ)} {m : O}, Fits w → Mult w m → Mult (w++grp w.length k) (sq k m)
  | 0, w, m, f, d => by simpa [StandIns.grp,sq] using d.row f
  | k+1, w, m, f, d => by
    have all : ∀ n, Mult (grps w k n) ((sq k)^[n] m) := fun n => by
      induction n with
      | zero => exact d
      | succ n ih => rw [Function.iterate_succ_apply']; exact Mult.grp k (f.grps k n) ih
    intro L a h h4 hj H
    obtain ⟨U,hU⟩ : ∃ U, U = L++[nodeRow 3 (slot L)]++wr h (slot L) w := ⟨_,rfl⟩
    have len : slot U = slot L+1+w.length := by rw [hU]; rw [slot_add,slot_add,wr_len]; rfl
    have seq : ∀ n, sequence U (grow h (slot L) k (slot U)) n = L++[nodeRow 3 (slot L)]++wr h (slot L) (grps w k n) := by
      intro n
      induction n with
      | zero => rw [sequence_zero,hU]; rfl
      | succ n ih =>
        rw [sequence_step,ih,grow_shift hj (by omega) (by omega),grps,wr_grp,← List.append_assoc,grow_len,len,grps_len]
        congr 2; ring
    have W1 : ∀ n, Weak (sequence U (grow h (slot L) k (slot U)) n) (a*(sq k)^[n] m) := fun n => by rw [seq n]; exact all n h4 hj H
    have one : U++grow h (slot L) k (slot U) = sequence U (grow h (slot L) k (slot U)) 1 := by
      rw [seq 1,grps,grps,wr_grp,len,← List.append_assoc,hU]
    have C := Weak.close (U:=U) (V:=grow h (slot L) k (slot U)) (by rw [one]; exact W1 1) (by rw [grow_len]; omega) (fun n => W1 (2^(n+1)))
    have e : closeAt U (grow h (slot L) k (slot U)) = L++[nodeRow 3 (slot L)]++wr h (slot L) (w++StandIns.grp w.length (k+1)) := by
      rw [wr_grp,closeAt,slot_add,grow_len,len,hU]
      simp only [grow,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append]
      rw [show slot L+1+w.length+(k+1) = slot L+1+w.length+1+k by omega]
    rw [e] at C
    rwa [sq,Ordinal.mul_iSup]

/-! ## Values -/

theorem sup_pow (l : 1 < a) (φ : ℕ → ℕ) (hφ : ∀ n, n ≤ φ n) : (⨆ n : ℕ, a^((φ n : ℕ):O)) = a^(ω:O) := by
  have m : Monotone fun n : ℕ => a^(n:O) := fun x y h => opow_le_opow_right (zero_lt_one.trans l) (by exact_mod_cast h)
  rw [sup_sub m φ hφ,← sup_sub m (fun n => 2^(n+1)) fun n => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))]
  simpa using dyadic l 1

theorem two_big (n : ℕ) : n ≤ 2^(n+1) := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))

theorem sq_zero (m : O) (n : ℕ) : (sq 0)^[n] m = m^((2^n : ℕ):O) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,show 2^(n+1) = 2^n+2^n by ring,Nat.cast_add,opow_add]
    rfl

theorem sq_one (l : 1 < m) : sq 1 m = m^(ω:O) := by
  unfold sq
  simp only [sq_zero]
  exact sup_pow l (fun n => 2^2^(n+1)) fun n => (two_big n).trans (Nat.lt_two_pow_self).le

theorem sq_one_iter (n : ℕ) : (sq 1)^[n] (ω:O) = (ω:O)^((ω:O)^(n:O)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,sq_one (one_lt_opow.mpr ⟨one_lt_omega0,(opow_pos _ omega0_pos).ne'⟩),← opow_mul,Nat.cast_succ,opow_add_one]

theorem sq_two : sq 2 (ω:O) = (ω:O)^((ω:O)^(ω:O)) := by
  unfold sq
  simp only [sq_one_iter]
  rw [← sup_pow one_lt_omega0 (fun n => 2^(n+1)) two_big,(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small]

/-! ## The pairs -/

/-- `S`, one closing row, and `W`. -/
def head1 (W : Pat) : Pat := stem ++ (oneRow ++ W)

/-- `(0,1,2,6,·,·)`. -/
theorem quad_one : ∃ x, HasRankRaw (head1 [nodeRow 3 5,four 4 5 6,nodeRow 6 7]) x ∧ HasRankRaw (head []) x := by
  refine ⟨(ω:O)^(ω:O),?_,stub_weak.rank⟩
  have := (Mult.grp 1 fits_nil mult_nil (L:=oneRow) (h:=4) le_rfl (by decide) one_weak).rank
  rw [sq_one one_lt_omega0,← opow_one_add,one_add_omega0] at this
  exact this

/-- Two rows `(0,1,2,6,·,·)`. -/
theorem quad_two : ∃ x, HasRankRaw (head1 [nodeRow 3 5,four 4 5 6,nodeRow 6 7,nodeRow 6 8]) x ∧ HasRankRaw (head [nodeRow 4 6,nodeRow 6 7]) x := by
  refine ⟨(ω:O)^((ω:O)^(ω:O)),?_,?_⟩
  · have := (Mult.grp 2 fits_nil mult_nil (L:=oneRow) (h:=4) le_rfl (by decide) one_weak).rank
    rw [sq_two,← opow_one_add,one_add_of_omega0_le (left_le_opow _ omega0_pos)] at this
    exact this
  · have := (stub_weak.opow big_stub (by decide) two_weak).rank
    rw [one_mul,← opow_mul,← opow_one_add,one_add_omega0] at this
    exact this

/-- One factor `ω` and the row that squares it. -/
theorem step_square : WStep (fun j => [nodeRow 3 j] ++ [four 4 j (j+1)]) (fun x => x*(ω*ω)) where
  shift j h d := by
    have := OutsideFour.lift_node_low (c:=j) (p:=3) (q:=j) h (by norm_num) (by omega) le_rfl d
    simp only [liftAt,List.map_cons,List.map_nil] at this
    simp only [liftAt,List.map_append,List.map_cons,List.map_nil,shift_four_up h le_rfl (Nat.lt_succ_self j),this]
    congr 3; omega
  pos _ _ := by simp
  act U x H _ l := by
    have := mult_nil.row fits_nil (h:=4) le_rfl (slot_gt l) H
    simpa [wr,rw] using this
  infl x _ := le_mul_left x (mul_pos omega0_pos omega0_pos)

theorem step_twice : WStep (fun j => [nodeRow 3 j] ++ [nodeRow 3 (j+1)]) (fun x => x*(ω*ω)) where
  shift j h d := by
    have a := OutsideFour.lift_node_low (c:=j) (p:=3) (q:=j) h (by norm_num) (by omega) le_rfl d
    have b := OutsideFour.lift_node_low (c:=j) (p:=3) (q:=j+1) h (by norm_num) (by omega) (by omega) d
    simp only [liftAt,List.map_cons,List.map_nil] at a b
    simp only [liftAt,List.map_append,List.map_cons,List.map_nil,a,b]
    congr 3; omega
  pos _ _ := by simp
  act U x H _ l := by
    have := H.first.first
    rwa [slot_add,List.append_assoc,mul_assoc] at this
  infl x _ := le_mul_left x (mul_pos omega0_pos omega0_pos)

/-- `(0,1,2,5,·,·)`. -/
theorem quad_three : ∃ x, HasRankRaw (head1 [nodeRow 3 5,four 4 5 6,nodeRow 5 7]) x ∧ HasRankRaw (head1 [nodeRow 3 5,nodeRow 3 6,nodeRow 5 7]) x :=
  ⟨_,(step_square.close one_weak one_lt_omega0 (by decide)).rank,(step_twice.close one_weak one_lt_omega0 (by decide)).rank⟩

/-- `S (0,1,2,3,4,5) (0,1,2,3,5,6) (4,5,6,7)` with one more row, and the tape in `OrdE`. -/
def pairs1 : List (Pat × Pat) :=
  [([0,1,2,5,7,8],3),([3,4,5,7,8],2),([3,4,5,6,7,8],2)].map (fun r => (head1 [nodeRow 3 5,four 4 5 6,r],head1 [nodeRow 3 5,nodeRow 3 6,nodeRow 5 7])) ++
  [([0,1,2,6,7,8],3),([3,5,6,7,8],2),([3,4,5,6,7,8],3)].map (fun r => (head1 [nodeRow 3 5,four 4 5 6,r],head [])) ++
  [([3,4,6,7,8],2)].map (fun r => (head1 [nodeRow 3 5,four 4 5 6,r],head [nodeRow 4 6,nodeRow 6 7]))

theorem via1 {P L Z : Pat} (n : ℕ) (e : fives n P = L) (h : ∃ x, HasRankRaw L x ∧ HasRankRaw Z x) :
    ∃ x, HasRankRaw P x ∧ HasRankRaw Z x := by
  obtain ⟨x,a,b⟩ := h
  exact ⟨x,fives_rank n _ (e ▸ a),b⟩

/-- **Seven more tapes with seven rows outside `OrdE`, and for each a tape of `OrdE` with the same rank.** -/
theorem same_rank_square : pairs1.length = 7 ∧ ∀ p ∈ pairs1, p.1.length = 7 ∧ Valid p.1 ∧ ¬ OrdE p.1 ∧ OrdE p.2 ∧
    ∃ x, HasRankRaw p.1 x ∧ HasRankRaw p.2 x := by
  refine ⟨by decide,fun p m => ⟨?_,?_,?_,?_,?_⟩⟩
  · exact (by decide : ∀ p ∈ pairs1, p.1.length = 7) p m
  · exact valid_iff_syntax.mpr ((by decide +kernel : ∀ p ∈ pairs1, OmegaLinedSeeds.patternSyntax p.1 = true) p m)
  · obtain ⟨k,_,h⟩ := (by decide +kernel : ∀ p ∈ pairs1, ∃ k ∈ [6,8,10,12], OrdETest.inET k p.1 = some false) p m
    exact OrdETest.noE h
  · exact OrdETest.yesE (k:=8) ((by decide +kernel : ∀ p ∈ pairs1, OrdETest.inET 8 p.2 = some true) p m)
  · simp only [pairs1,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact quad_three
    · exact via1 60 (by decide +kernel) quad_three
    · exact via1 60 (by decide +kernel) quad_three
    · exact quad_one
    · exact via1 60 (by decide +kernel) quad_one
    · exact via1 60 (by decide +kernel) quad_one
    · exact via1 60 (by decide +kernel) quad_two

end StandIns
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.StandIns.quad_two
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.StandIns.same_rank_square
