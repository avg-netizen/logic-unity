import LogicUnity.CrossRepo.RoadCrossRootPureTree
import LogicUnity.CrossRepo.RoadCrossRootTreeEx

/-!
# CROSS-ROOT: what the rows of steps, words and leaves look like

A step has one opening row (`OpenRow`), its first row (`Sp.tail_st`). A word refers only to its own slots
(`word_ref`). A row list read by a direct leaf or built from a source is the seed, or goes on after the seed with
an ε-step and a return row (`mixed_head`, `src_head`).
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
open BOGainMultiplication (stub)
variable {D : Desc} {c : Cnf} {k : SKey} {s : Sp} {e : Wd} {T L : ℕ → Pat} {j : ℕ}

/-- An opening row of a step at the top level. -/
def OpenRow (r : Row × ℕ) : Prop := 3 ∈ r.1 ∧ r.2 = 1

instance : DecidablePred OpenRow := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem node_st {p q : ℕ} (h : 3 < p) (h' : 3 < q) : ¬ OpenRow (nodeRow p q) := by
  rintro ⟨a,_⟩
  rw [nodeRow,if_neg (by omega)] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  omega

/-- The numbers in a placed letter: small, the first slot, or beyond the word before it. -/
theorem jump_ref {l y : ℕ} (h : 4 < j) (hl : 0 < l) : jump (j-3) (j-4+l) y < 3 ∨ jump (j-3) (j-4+l) y = j ∨
    j+l ≤ jump (j-3) (j-4+l) y := by
  unfold jump sh
  split_ifs <;> omega

theorem relabel_ref {l : ℕ} {V : Pat} (h : 4 < j) (hl : 0 < l) {r : Row × ℕ}
    (m : r ∈ relabel (j-3) (j-4+l) V) {y : ℕ} (hy : y ∈ r.1) : y < 3 ∨ y = j ∨ j+l ≤ y := by
  obtain ⟨r',_,rfl⟩ := List.mem_map.mp m
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact jump_ref h hl

theorem relabel_st {l : ℕ} {V : Pat} (h : 4 < j) (hl : 0 < l) {r : Row × ℕ}
    (m : r ∈ relabel (j-3) (j-4+l) V) : ¬ OpenRow r := fun ⟨a,_⟩ => by
  have := relabel_ref h hl m a
  omega

/-- Only the first row is an opening row. -/
def OneOpen (T : ℕ → Pat) : Prop := ∀ j, 4 < j → ∃ R, T j = stub j :: R ∧ ∀ r ∈ R, ¬ OpenRow r

theorem OneOpen.append (h : OneOpen T) {A : ℕ → Pat} (a : ∀ j, 4 < j → ∀ r ∈ A j, ¬ OpenRow r) :
    OneOpen fun j => T j ++ A j := fun j g => by
  obtain ⟨R,e,q⟩ := h j g
  refine ⟨R ++ A j,by simp only [e,List.cons_append],fun r m => ?_⟩
  exact (List.mem_append.mp m).elim (q r) (a j g r)

theorem placed_st {A : ℕ → Pat} {V : Pat} (h : 4 < j) (hA : 0 < (A j).length) (a : ∀ r ∈ A j, ¬ OpenRow r) :
    ∀ r ∈ Product.placed A V j, ¬ OpenRow r := fun r m =>
  (List.mem_append.mp m).elim (a r) (relabel_st h hA)

theorem OneOpen.len (h : OneOpen T) (g : 4 < j) : 0 < (T j).length := by
  obtain ⟨R,e,_⟩ := h j g
  rw [e]; exact Nat.succ_pos _

theorem OneOpen.placed (h : OneOpen T) (V : Pat) : OneOpen (Product.placed T V) :=
  h.append fun _ g _ m => relabel_st g (h.len g) m

theorem pair_st {q : ℕ} (h : 4 < j) (h' : j < q) : ∀ r ∈ pairAt j q, ¬ OpenRow r := fun r m => by
  rcases List.mem_cons.mp m with rfl|m
  · exact fun q => by cases q.2
  · obtain rfl := List.mem_singleton.mp m; exact node_st (by omega) (by omega)

theorem arity_st {q p : ℕ} (h : 4 < j) (h' : j < p) : ∀ r ∈ arityPair j q p, ¬ OpenRow r := fun r m => by
  rcases List.mem_cons.mp m with rfl|m
  · exact fun q => by cases q.2
  · obtain rfl := List.mem_singleton.mp m; exact node_st (by omega) (by omega)

theorem at_st {q : ℕ} (V : Pat) (h : 4 < j) (h' : j < q) : ∀ r ∈ atBlock V j q, ¬ OpenRow r := fun r m => by
  rcases List.mem_append.mp m with m|m
  · exact pair_st h h' r m
  · exact placed_st (A:=arityPair j q) (by omega) (Nat.succ_pos _) (arity_st h (by omega)) r m

theorem OneOpen.inscribe (h : OneOpen T) (P Q : Pat) : OneOpen (inscribe (atBlock P) Q T) :=
  h.append fun j g r m => by
    have l := h.len g
    exact placed_st (A:=atBlock P j) (by omega) (Nat.succ_pos _) (at_st P g (by omega)) r m

theorem OneOpen.large (h : OneOpen T) : OneOpen (largeRows T) := by
  have p : OneOpen (movePosition T) := by
    refine OneOpen.append (T:=Product.attach (atBlock []) T) ?_ fun j g r m => ?_
    · exact h.append fun j g r m => at_st [] g (by have := h.len g; omega) r m
    · obtain rfl := List.mem_singleton.mp m; exact fun q => by cases q.2
  exact p.append fun j g r m => by
    obtain rfl := List.mem_singleton.mp m
    exact node_st (p:=j) (q:=j+(movePosition T j).length) (by omega) (by omega)

theorem eps_single : OneOpen epsStep := fun j g => ⟨_,rfl,fun r m => by
  obtain rfl := List.mem_singleton.mp m; exact node_st (by omega) (by omega)⟩

theorem lifted_single : ∀ n, OneOpen (lifted epsStep n)
  | 0 => eps_single
  | n+1 => by
    rw [lifted,Function.iterate_succ_apply']
    exact (lifted_single n).large

theorem Sp.single (s : Sp) : OneOpen s.step := by
  cases s with
  | eps => rw [Sp.step]; exact eps_single
  | ins i p q => rw [Sp.step]; exact (lifted_single i).inscribe _ _

/-! ## References -/

/-- A segment refers to the slots before the seed step and to its own slots only. -/
theorem seg_ref (s : Segment T) (h : 4 < j) {r : Row × ℕ} (m : r ∈ T j) {y : ℕ} (hy : y ∈ r.1) : y < 5 ∨ j ≤ y := by
  have a := (s.shift j h 5 (by omega) (by omega) 1).trans (s.shift j h j h le_rfl 1).symm
  unfold liftAt at a
  have b := List.map_inj_left.mp a r m
  have c := congrArg Prod.fst b
  have d : sh 5 1 y = sh j 1 y := List.map_inj_left.mp c y hy
  unfold sh at d
  split_ifs at d <;> omega

theorem word_seg {k : SKey} (h : e.inc D k = some c) : Segment e.den := by
  obtain ⟨f,m,_⟩ := Wd.moves e h
  exact m.seg

theorem word_ref (h : e.inc D k = some c) (g : 4 < j) {r : Row × ℕ} (m : r ∈ e.den j) {y : ℕ} (hy : y ∈ r.1) :
    y < 5 ∨ j ≤ y := seg_ref (word_seg h) g m hy

/-! ## Leaves and sources -/

/-- The step, or the step and a return row. -/
def Back (L : ℕ → Pat) : Prop := ∀ j, 4 < j → L j = epsStep j ∨ ∃ R, L j = epsStep j ++ back j (j+2) :: R

theorem Back.inscribe (h : Back L) (P Q : Pat) (g : 4 < j) :
    ∃ R, inscribe (atBlock P) Q L j = epsStep j ++ back j (j+2) :: R := by
  rcases h j g with e|⟨R,e⟩
  · refine ⟨(Product.placed (atBlock P j) Q (j+2)).tail,?_⟩
    change L j ++ Product.placed (atBlock P j) Q (j+(L j).length) = _
    rw [e]
    rfl
  · exact ⟨R ++ Product.placed (atBlock P j) Q (j+(L j).length),by
      change L j ++ Product.placed (atBlock P j) Q (j+(L j).length) = _
      rw [e]; simp only [List.append_assoc,List.cons_append]⟩

theorem Back.move (h : Back L) (g : 4 < j) : ∃ R, movePosition L j = epsStep j ++ back j (j+2) :: R := by
  rcases h j g with e|⟨R,e⟩
  · refine ⟨(atBlock [] j (j+2)).tail ++ [readAt j (j+(Product.attach pairAt L j).length)
      (j+(Product.attach (atBlock []) L j).length)],?_⟩
    change (L j ++ atBlock [] j (j+(L j).length)) ++ [_] = _
    rw [e]
    rfl
  · exact ⟨_,by
      change (L j ++ atBlock [] j (j+(L j).length)) ++ [_] = _
      rw [e]; simp only [List.append_assoc,List.cons_append]; rfl⟩

theorem Back.large (h : Back L) : Back (largeRows L) := fun j g => by
  obtain ⟨R,e⟩ := h.move g
  exact .inr ⟨_,by rw [largeRows,capStep,e]; simp only [List.append_assoc,List.cons_append]; rfl⟩

theorem eps_back : Back epsStep := fun _ _ => .inl rfl

/-- The seed, or the seed followed by an ε-step and a return row. -/
def Head (U : Pat) : Prop := U = factorRows ∨ ∃ R, U = factorRows ++ (epsStep 9 ++ back 9 11 :: R)

theorem Head.append {U : Pat} {S : ℕ → Pat} (h : Head U) (s : ∃ R, S 9 = epsStep 9 ++ back 9 11 :: R) (V : Pat) :
    Head (U ++ S (slot U) ++ V) := by
  rcases h with rfl|⟨R,rfl⟩
  · obtain ⟨R,e⟩ := s
    refine .inr ⟨R ++ V,?_⟩
    change factorRows ++ S 9 ++ V = _
    rw [e]; simp only [List.append_assoc,List.cons_append]
  · exact .inr ⟨R ++ S (slot (factorRows ++ (epsStep 9 ++ back 9 11 :: R))) ++ V,by simp only [List.append_assoc,List.cons_append]⟩

theorem mixed_head : ∀ (p : Mixed) {L : ℕ → Pat}, Back L → Head (p.rows L) := by
  intro p
  induction p with
  | seed => exact fun _ => .inl rfl
  | raise p ih => exact fun h => ih h.large
  | move p q d kids w a b _ =>
    intro L h
    rw [PointerCover.Stack.Mixed.Parse.following_eq]
    exact (a h).append (h.inscribe _ _ (by omega)) _

theorem describe_head {U : Pat} (h : (describe (epsStep 5) (stem ++ U)).isSome = true) : Head U := by
  obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨p,hp,_⟩ := Option.map_eq_some_iff.mp h
  have e := (PointerCover.Stack.Mixed.Parse.decoded epsilon_jump.toSegment hp).2
  rw [← List.append_cancel_left (e : stem ++ p.rows epsStep = stem ++ U)]
  exact mixed_head p eps_back

theorem copies_head (a : ℕ) (B : Pat) : ∀ n, ∃ R, RawTransientClosure.copies a B (n+1) = B ++ R
  | 0 => ⟨[],by rw [RawTransientClosure.copies_one,List.append_nil]⟩
  | n+1 => by
    obtain ⟨R,e⟩ := copies_head a B n
    exact ⟨_,by rw [RawTransientClosure.copies,e,List.append_assoc]⟩

theorem src_head (p : Src) (h : p.lv4.isSome = true) : Head (Src.im4 epsStep p) := by
  cases p with
  | seed => exact .inl rfl
  | mv p q =>
    obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨n,k,hp,_⟩ := Src.lv4_mv h
    rw [Src.im4_mv _ hp]
    obtain ⟨R,e⟩ := copies_head (slot factorRows) (movePosition epsStep (slot factorRows)) n
    obtain ⟨R',e'⟩ := eps_back.move (j:=9) (by omega)
    refine .inr ⟨?_,?_⟩
    rotate_left
    · rw [img,seqB,Product.sequence,pb,Product.sequence,e]
      change factorRows ++ (movePosition epsStep 9 ++ R) ++ _ ++ _ = _
      rw [e']
      simp only [List.append_assoc,List.cons_append]
      rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
