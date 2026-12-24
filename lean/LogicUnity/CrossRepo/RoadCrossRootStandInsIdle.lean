import LogicUnity.CrossRepo.RoadCrossRootStandIns
/-!
# CROSS-ROOT: tapes with idle rows have the ranks of tapes without them, 2: idle rows

An idle row after a row `(b,c,j,j+1)/1` in place `j`: `(h,j,i,i+1)/1` in place `i` with `h = b` or `h = c`.
With `h = b` it cannot be copied. With `h = c` rule 5 turns it into a copy of the rows from `j` on whose first row cannot be copied.

* **`idle_word`**: words of idle rows and of closing rows over them, made by `Good`, do not change the rank.
* **`WStep.close`**, **`WStep.dead`**: a closing row over a word that acts on ranks; a row that cannot be copied at the end of the word may be left out.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawAffineTransient
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace StandIns
open OutsideFour (lim sh_up sh_low)
variable {U V W A P Q : Pat} {t : Row×ℕ} {a x y : O} {b c h i j n k : ℕ}

/-- The row `(h,j,i,i+1)` with step 1. -/
def four (h j i : ℕ) : Row×ℕ := ([h,j,i,i+1],1)

theorem four_at (_ : 0 < h) (hj : h < j) (ji : j < i) : RowAt i (four h j i) := by
  refine ⟨?_,show 3≤4 by decide,rfl,rfl,?_⟩
  · show List.Pairwise (·<·) [h,j,i,i+1]
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨⟨hj,by omega,by omega⟩,⟨ji,by omega⟩,by omega,by simp⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)

theorem four_form (h3 : 3 ≤ h) (hj : h < j) (ji : j < i) : Form (four h j i) :=
  .upper ⟨by simp [four,High]; omega,le_rfl⟩

theorem four_span (X : Pat) (h j i : ℕ) : spanRows X (four h j i) = (X.drop (j-1)).take (i-j) := rfl

theorem slot_len (U : Pat) : (stem++U).length = slot U - 1 := by rw [slot_eq']; omega

/-- A row that meets an entry between its first two entries cannot be copied. -/
theorem four_dead (v : Valid (stem++(A++[(four b c (slot A))]++W))) (b3 : 3 ≤ b) (bc : b < c) (cj : c < slot A) :
    copied (stem++(A++[four b c (slot A)]++W)++[four b (slot A) (slot (A++[four b c (slot A)]++W))]) = none := by
  have g : 4 ≤ slot A := by omega
  have len : slot (A++[four b c (slot A)]++W) = slot A+1+W.length := by rw [slot_add,slot_add]; rfl
  have z := valid_snoc v (r:=four b (slot A) (slot (A++[four b c (slot A)]++W)))
    (by rw [← slot_eq']; exact four_at (by omega) (by omega) (by rw [len]; omega))
  rw [copy_stem z g,Product.body,four_span]
  have e : (stem++(A++[four b c (slot A)]++W)).drop (slot A-1) = four b c (slot A) :: W := by
    rw [List.append_assoc A,← List.append_assoc stem A,← slot_len A,List.drop_left]; rfl
  rw [e,len,show slot A+1+W.length-slot A = W.length+1 by omega,List.take_succ_cons]
  rw [RawPairEncoding.optMap_none (List.mem_cons_self) (?_)]; · rfl
  have q : ap [b,c,slot A,slot A+1] [b,slot A,slot (A++[four b c (slot A)]++W),slot (A++[four b c (slot A)]++W)+1] 1 = none := by
    unfold ap
    split_ifs
    · rfl
    refine RawPairEncoding.optMap_none (x:=c) (by simp) ?_
    generalize slot (A++[four b c (slot A)]++W) = N at len ⊢
    show (if N < c then none else if c < b then some c else if c < slot A then (if c ∈ [b,slot A,N,N+1] then _ else none) else _) = none
    rw [if_neg (by omega),if_neg (by omega),if_pos cj,if_neg (by simp; omega)]
  show (ap [b,c,slot A,slot A+1] _ 1).map _ = none
  rw [← len]; exact (congrArg (Option.map _) q).trans rfl

theorem Weak.four_dead (H : Weak (A++[four b c (slot A)]++W) a) (b3 : 3 ≤ b) (bc : b < c) (cj : c < slot A) :
    Weak (A++[four b c (slot A)]++W++[four b (slot A) (slot (A++[four b c (slot A)]++W))]) a := by
  have len : slot (A++[four b c (slot A)]++W) = slot A+1+W.length := by rw [slot_add,slot_add]; rfl
  exact H.dead (four_at (by omega) (by omega) (by omega)) (by simp [suitable,four]) (four_form b3 (by omega) (by omega))
    (StandIns.four_dead H.valid b3 bc cj)

/-! ## Words of idle rows and closing rows -/

/-- Row number `n` of a word after place `j`: an idle row with first entry `h`, or a closing row from place `j+1+q` on. -/
def rw (h j n : ℕ) : Option ℕ → Row×ℕ
  | none => four h j (j+1+n)
  | some q => nodeRow (j+1+q) (j+1+n)
def wr (h j : ℕ) (w : List (Option ℕ)) : Pat := w.mapIdx (rw h j)
@[simp] theorem wr_len (w) : (wr h j w).length = w.length := by simp [wr]
theorem wr_snoc (w) (o : Option ℕ) : wr h j (w++[o]) = wr h j w ++ [rw h j w.length o] := by simp [wr,List.mapIdx_append]
theorem wr_append (w w' : List (Option ℕ)) : wr h j (w++w') = wr h j w ++ w'.mapIdx (fun n o => rw h j (n+w.length) o) := by simp [wr,List.mapIdx_append]

/-- Closing rows go back to a row of the word. -/
def Fits (w : List (Option ℕ)) : Prop := ∀ (n q : ℕ), w[n]? = some (some q) → q < n

/-- The word does not change the rank, for the first entry `b` (`s = false`) or `c` (`s = true`) of its idle rows. -/
def Idle (s : Bool) (w : List (Option ℕ)) : Prop := ∀ ⦃A b c a⦄, 3 ≤ b → b < c → c < slot A →
  Weak (A++[four b c (slot A)]) a → Weak (A++[four b c (slot A)]++wr (if s then c else b) (slot A) w) a

theorem idle_nil (s : Bool) : Idle s [] := fun A b c a _ _ _ H => by simpa [wr] using H

/-- The change of the entries when the last idle row `(c,j,i,i+1)` is copied. -/
theorem entry_low {x' : ℕ} (l : x' < c) (cj : c < j) (ji : j < i) : apEntry [c,j,i,i+1] 1 x' = some x' := by
  simp [apEntry,fromEnd]; omega
theorem entry_mid (cj : c < j) (ji : j < i) : apEntry [c,j,i,i+1] 1 c = some j := by
  simp [apEntry,fromEnd]; omega
theorem entry_high {y' : ℕ} (cj : c < j) (l : j ≤ y') (u : y' ≤ i) : apEntry [c,j,i,i+1] 1 y' = some (i+y'-j) := by
  show (if i < y' then none else if y' < c then some y' else if y' < j then _ else some (i+y'-j)) = _
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem remap_first (bc : b < c) (cj : c < j) (ji : j < i) : remap (four c j i) (four b c j) = some (four b j i) := by
  simp only [remap,four,ap,fromEnd,optMap,entry_low bc cj ji,entry_mid cj ji,entry_high cj le_rfl ji.le,entry_high cj (Nat.le_succ j) ji]
  simp; omega

theorem remap_rw (c3 : 3 ≤ c) (cj : c < j) (o : Option ℕ) (l : j+1+n < i) (f : ∀ q, o = some q → q < n) :
    remap (four c j i) (rw c j n o) = some (rw j i n o) := by
  have ji : j < i := by omega
  cases o with
  | none =>
    simp only [rw,remap,four,ap,fromEnd,optMap,entry_mid cj ji,entry_high cj le_rfl ji.le,entry_high cj (show j ≤ j+1+n by omega) l.le,
      entry_high cj (show j ≤ j+1+n+1 by omega) l]
    simp; omega
  | some q =>
    have := f q rfl
    simp only [rw,remap,nodeRow,if_neg (show j+1+q ≠ 0 by omega),if_neg (show i+1+q ≠ 0 by omega),four,ap,fromEnd,optMap,entry_low (show 0 < c by omega) cj ji,
      entry_low (show 1 < c by omega) cj ji,entry_low (show 2 < c by omega) cj ji,entry_high cj (show j ≤ j+1+q by omega) (show j+1+q ≤ i by omega),
      entry_high cj (show j ≤ j+1+n by omega) l.le,entry_high cj (show j ≤ j+1+n+1 by omega) l]
    simp; omega

theorem wr_optMap (c3 : 3 ≤ c) (cj : c < j) (w : List (Option ℕ)) (f : Fits w) (l : j+1+w.length ≤ i) :
    optMap (remap (four c j i)) (wr c j w) = some (wr j i w) := by
  have key : ∀ (w' : List (Option ℕ)) (m : ℕ), (∀ n q, w'[n]? = some (some q) → q < n+m) → j+1+m+w'.length ≤ i →
      optMap (remap (four c j i)) (w'.mapIdx fun n o => rw c j (n+m) o) = some (w'.mapIdx fun n o => rw j i (n+m) o) := by
    intro w'
    induction w' with
    | nil => intro m _ _; rfl
    | cons o w' ih =>
      intro m f l
      rw [List.length_cons] at l
      rw [List.mapIdx_cons,List.mapIdx_cons]
      have r := ih (m+1) (fun n q e => by have := f (n+1) q (by simpa using e); omega) (by omega)
      simp only [show ∀ n, n+(m+1) = n+1+m by intro n; omega] at r
      simp only [optMap]
      rw [remap_rw c3 cj o (by omega) (fun q e => f 0 q (by simp [e])),r]
  simpa [wr] using key w 0 (fun n q e => by simpa using f n q e) (by omega)

/-- **One more idle row.** -/
theorem Idle.row {s : Bool} {w : List (Option ℕ)} (f : Fits w) (d : Idle s w) : Idle s (w++[none]) := by
  intro A b c a b3 bc cj H
  have R := d b3 bc cj H
  have len : slot (A++[four b c (slot A)]++wr (if s then c else b) (slot A) w) = slot A+1+w.length := by rw [slot_add,slot_add,wr_len]; rfl
  cases s with
  | false =>
    have := R.four_dead b3 bc cj
    rw [len] at this
    rw [wr_snoc,← List.append_assoc]
    exact this
  | true =>
    simp only [if_true] at R len ⊢
    have ji : slot A < slot A+1+w.length := by omega
    have B := R.four_dead b3 bc cj
    rw [len] at B
    have Z := d (A:=A++[four b c (slot A)]++wr c (slot A) w) b3 (by omega : b < slot A) (by omega) (by rw [len]; exact B)
    simp only [if_true,len] at Z
    rw [wr_snoc,← List.append_assoc]
    have rowA : RowAt (slot (A++[four b c (slot A)]++wr c (slot A) w)) (four c (slot A) (slot A+1+w.length)) := by
      rw [len]; exact four_at (by omega) cj ji
    have v := valid_snoc R.valid (by rw [← slot_eq']; exact rowA)
    have cp : copied (stem++(A++[four b c (slot A)]++wr c (slot A) w)++[four c (slot A) (slot A+1+w.length)]) =
        some (stem++(A++[four b c (slot A)]++wr c (slot A) w++[four b (slot A) (slot A+1+w.length)]++wr (slot A) (slot A+1+w.length) w)) := by
      rw [copy_stem v (show 4 ≤ slot A by omega),Product.body,four_span]
      have e : (stem++(A++[four b c (slot A)]++wr c (slot A) w)).drop (slot A-1) = four b c (slot A) :: wr c (slot A) w := by
        rw [List.append_assoc A,← List.append_assoc stem A,← slot_len A,List.drop_left]; rfl
      rw [e,List.take_of_length_le (by simp; omega)]
      simp only [optMap]
      rw [remap_first bc cj ji,wr_optMap (by omega) cj w f le_rfl]
      simp [List.append_assoc]
    have tag : Raw.case (stem++(A++[four b c (slot A)]++wr c (slot A) w)++[four c (slot A) (slot A+1+w.length)]) = .M := by
      rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp)]
      exact kind_concat (q:=stem++(A++[four b c (slot A)]++wr c (slot A) w)) (s:=[c,slot A,slot A+1+w.length,slot A+1+w.length+1]) (l:=1) (by simp; omega) |>.trans (by rw [if_neg (by simp),if_neg (by simp)])
    have step := M_of_triv cp (fun r m z => by simpa using Z.stable [] r m z)
    exact R.snoc rowA (by show suitable (four _ _ _).1 = false; simp [suitable,four]) (four_form (by omega) cj ji) (.trans tag step Z.rank)

/-- **A closing row over words that leave the rank as it is.** -/
theorem close_const (H : Weak (U++V) a) (l : 0 < V.length) (k : ∀ n, Weak (sequence U V n) a) : Weak (closeAt U V) a := by
  have := H.close l (g:=fun _ => a) fun m => k _
  rwa [ciSup_const] at this

/-- An idle row with `k` closing rows over everything from it on. -/
def grp (m k : ℕ) : List (Option ℕ) := none :: List.replicate k (some m)
/-- `n` groups one after the other. -/
def grps (w : List (Option ℕ)) (k : ℕ) : ℕ → List (Option ℕ)
  | 0 => w
  | n+1 => grps w k n ++ grp (grps w k n).length k

theorem Fits.append {w w' : List (Option ℕ)} (f : Fits w) (g : ∀ n q, w'[n]? = some (some q) → q < n+w.length) : Fits (w++w') := by
  intro n q e
  rcases lt_or_ge n w.length with l|l
  · rw [List.getElem?_append_left l] at e; exact f n q e
  · rw [List.getElem?_append_right l] at e; have := g _ q e; omega
theorem Fits.grp {w : List (Option ℕ)} (f : Fits w) (k : ℕ) : Fits (w++grp w.length k) := by
  refine f.append fun n q e => ?_
  cases n with
  | zero => simp [StandIns.grp] at e
  | succ n =>
    rw [StandIns.grp,List.getElem?_cons_succ,List.getElem?_replicate] at e
    split_ifs at e
    simp at e; omega
theorem Fits.grps {w : List (Option ℕ)} (f : Fits w) (k : ℕ) : ∀ n, Fits (grps w k n)
  | 0 => f
  | n+1 => (f.grps k n).grp k
theorem fits_nil : Fits [] := by intro n q e; simp at e

/-- The rows of one group. -/
def grow (h j k s : ℕ) : Pat := four h j s :: (List.range k).map fun n => nodeRow s (s+1+n)
theorem grow_len : (grow h j k n).length = k+1 := by simp [grow]
theorem grow_shift {s : ℕ} (hj : h < j) (js : j < s) (s4 : 4 < s) (d : ℕ) : liftAt s d (grow h j k s) = grow h j k (s+d) := by
  unfold grow liftAt
  rw [List.map_cons,List.map_map]
  congr 1
  · simp only [mapRow,four,List.map_cons,List.map_nil,sh_low (show h < s by omega),sh_low js,sh_up le_rfl,sh_up (Nat.le_succ s)]
    simp; omega
  · refine List.map_congr_left fun n _ => ?_
    have := OutsideFour.lift_node (c:=s) (p:=s) (q:=s+1+n) s4 le_rfl (by omega) d
    simp only [liftAt,List.map_cons,List.map_nil,List.cons.injEq,and_true] at this
    simp only [Function.comp_apply,this]
    congr 1; omega
theorem wr_grp (w : List (Option ℕ)) (k : ℕ) : wr h j (w++grp w.length k) = wr h j w ++ grow h j k (j+1+w.length) := by
  rw [wr_append,grp,grow,List.mapIdx_cons]
  congr 2
  · simp [rw]
  · refine List.ext_getElem (by simp) fun n h1 h2 => ?_
    simp [rw]
    congr 1; omega

theorem grps_len (w : List (Option ℕ)) (k : ℕ) : ∀ n, (grps w k n).length = w.length+(k+1)*n
  | 0 => rfl
  | n+1 => by rw [grps,List.length_append,grps_len w k n]; simp [grp]; ring

/-- **One more group.** -/
theorem Idle.grp {s : Bool} : ∀ (k : ℕ) {w : List (Option ℕ)}, Fits w → Idle s w → Idle s (w++grp w.length k)
  | 0, w, f, d => by simpa [StandIns.grp] using d.row f
  | k+1, w, f, d => by
    have all : ∀ n, Idle s (grps w k n) := fun n => by
      induction n with
      | zero => exact d
      | succ n ih => exact Idle.grp k (f.grps k n) ih
    intro A b c a b3 bc cj H
    generalize hh : (if s then c else b) = h
    have hj : h < slot A := by rw [← hh]; split_ifs <;> omega
    obtain ⟨U,hU⟩ : ∃ U, U = A++[four b c (slot A)]++wr h (slot A) w := ⟨_,rfl⟩
    have len : slot U = slot A+1+w.length := by rw [hU]; rw [slot_add,slot_add,wr_len]; rfl
    have seq : ∀ n, sequence U (grow h (slot A) k (slot U)) n = A++[four b c (slot A)]++wr h (slot A) (grps w k n) := by
      intro n
      induction n with
      | zero => rw [sequence_zero,hU]; rfl
      | succ n ih =>
        rw [sequence_step,ih,grow_shift hj (by omega) (by omega),grps,wr_grp,← List.append_assoc,grow_len,len,grps_len]
        congr 2; ring
    have W1 : ∀ n, Weak (sequence U (grow h (slot A) k (slot U)) n) a := fun n => by rw [seq n,← hh]; exact all n b3 bc cj H
    have one : U++grow h (slot A) k (slot U) = sequence U (grow h (slot A) k (slot U)) 1 := by
      rw [seq 1,grps,grps,wr_grp,len,← List.append_assoc,hU]
    have C := close_const (U:=U) (V:=grow h (slot A) k (slot U)) (by rw [one]; exact W1 1) (by rw [grow_len]; omega) W1
    have e : closeAt U (grow h (slot A) k (slot U)) = A++[four b c (slot A)]++wr h (slot A) (w++StandIns.grp w.length (k+1)) := by
      rw [wr_grp,closeAt,slot_add,grow_len,len,hU]
      simp only [grow,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append]
      rw [show slot A+1+w.length+(k+1) = slot A+1+w.length+1+k by omega]
    rwa [e] at C

/-- **An idle row, a closing row over it, and a closing row over the closing row.** -/
theorem Idle.lap (s : Bool) : Idle s [none,some 0,some 1] := by
  intro A b c a b3 bc cj H
  have all : ∀ k, Idle s (StandIns.grp 0 k) := fun k => by simpa using Idle.grp k fits_nil (idle_nil s)
  generalize hh : (if s then c else b) = h
  have hj : h < slot A := by rw [← hh]; split_ifs <;> omega
  obtain ⟨U,hU⟩ : ∃ U, U = A++[four b c (slot A)]++[four h (slot A) (slot A+1)] := ⟨_,rfl⟩
  have len : slot U = slot A+2 := by rw [hU]; rw [slot_add,slot_add]; rfl
  have seq : ∀ n, sequence U [nodeRow (slot A+1) (slot A+2)] n = A++[four b c (slot A)]++wr h (slot A) (StandIns.grp 0 n) := by
    intro n
    have g := wr_grp (h:=h) (j:=slot A) [] n
    simp only [List.nil_append,List.length_nil] at g
    rw [g]
    simp only [wr,List.mapIdx_nil,List.nil_append]
    induction n with
    | zero => rw [sequence_zero,hU]; rfl
    | succ n ih =>
      rw [sequence_step,ih (by have := wr_grp (h:=h) (j:=slot A) [] n; simpa using this),OutsideFour.lift_node_low (c:=slot U) (p:=slot A+1) (q:=slot A+2) (by omega) (by omega) (by omega) (by omega)]
      simp only [grow,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.length_singleton]
      rw [show slot A+2+1*n = slot A+1+1+n by omega]
  have W1 : ∀ n, Weak (sequence U [nodeRow (slot A+1) (slot A+2)] n) a := fun n => by rw [seq n,← hh]; exact all n b3 bc cj H
  have one : U++[nodeRow (slot A+1) (slot A+2)] = sequence U [nodeRow (slot A+1) (slot A+2)] 1 := by rw [seq 1,hU]; simp [wr,rw,StandIns.grp]
  have C := close_const (U:=U) (by rw [one]; exact W1 1) (by simp) W1
  have e : closeAt U [nodeRow (slot A+1) (slot A+2)] = A++[four b c (slot A)]++wr h (slot A) [none,some 0,some 1] := by
    rw [closeAt,slot_add,len,hU]; simp [wr,rw]
  rwa [e] at C

/-! ## Words that act on ranks -/

/-- `T` appends rows, and after a nonempty word of rank `x > 1` it gives the rank `F x`. -/
structure WStep (T : ℕ → Pat) (F : O → O) : Prop where
  shift : ∀ j, 4 < j → ∀ d, liftAt j d (T j) = T (j+d)
  pos : ∀ j, 4 < j → 0 < (T j).length
  act : ∀ ⦃U x⦄, Weak U x → 1 < x → 0 < U.length → Weak (U ++ T (slot U)) (F x)
  infl : ∀ x, 1 < x → x ≤ F x

variable {T : ℕ → Pat} {F : O → O}

/-- **The closing row after a word**: the supremum of the iterates; the word enters only by its action `F`. -/
theorem WStep.close (s : WStep T F) (H : Weak U x) (g : 1 < x) (l : 0 < U.length) : Weak (closeAt U (T (slot U))) (lim F x) := by
  have big : ∀ n, 1 < F^[n] x := fun n => by
    induction n with
    | zero => exact g
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans_le (s.infl _ ih)
  have it : ∀ n, Weak (sequence U (T (slot U)) n) (F^[n] x) := fun n => by
    induction n with
    | zero => rw [sequence_zero]; exact H
    | succ n ih =>
      rw [sequence_step,s.shift _ (slot_gt l),← sequence_slot,Function.iterate_succ_apply']
      exact s.act ih (big n) (by simp only [Product.sequence,List.length_append]; omega)
  have a := Weak.close (s.act H g l) (s.pos _ (slot_gt l)) (g:=fun n => F^[2^(n+1)] x) fun n => it _
  have m : Monotone fun n => F^[n] x := monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact s.infl _ (big n)
  have e : (⨆ n : ℕ, F^[2^(n+1)] x) = lim F x := sup_sub (g:=fun n => F^[n] x) m (fun n => 2^(n+1))
    fun n => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
  rwa [e] at a

end StandIns
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.StandIns.Idle.lap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.StandIns.WStep.close
