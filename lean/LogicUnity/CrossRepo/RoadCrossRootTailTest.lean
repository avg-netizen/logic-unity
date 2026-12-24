import LogicUnity.CrossRepo.RoadCrossRootTailClass
import LogicUnity.CrossRepo.RoadCrossRootOrdETest
/-!
# CROSS-ROOT: tails of rows (h,j,·,·)/1, 3: a test for `OrdG` that also gives the stand-in

Two searches with one budget: `blk k U` for blocks, `wrd k s A V` for words `V` after the rows `A` that may point back to places below `s`.
An answer is `some (some W)`: yes, with stand-in `W` (for a word: its rows at place 5), `some none`: no, `none`: the budget is too small.

* `tl`: a finite search that reads a tail and gives the code of its exponent (`tl_yes`, `tl_no`).
* **`yes_right`**: a yes is right, and the pair is in `St`. **`no_right`**: a no is right. **`blk_halts`**: the search ends if the tape has a rank. The measure is that of the test for `OrdE`.
* **`inG`**: the test for `OrdG`: `inG_yes`, `inG_no`, `inG_halts`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
namespace Tail
open StandIns
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (tall tall_child)
open Back (Pre Five preB preB_iff next5 next5_iff Sits)
open OutsideFour (Law cat cap lap BlkE OrdE sh_up)
open OrdETest (isCap isLap sits_left pre_left)
variable {U V W A X Y T P : Pat} {x : O} {b c h i j k n p s : ℕ} {q : TC} {lf : Pat → Bool} {β : Type}

/-! ## Answers with a value -/

abbrev An (β : Type) := Option (Option β)
def orA (a : An β) (b : Unit → An β) : An β := a.bind fun x => if x.isSome = true then some x else b ()
def biA {γ : Type} (a : An β) (f : β → An γ) : An γ := a.bind fun x => x.elim (some none) f
def ifA (c : Prop) [Decidable c] (a : An β) : An β := if c then a else some none
def anyA (f : ℕ → An β) : ℕ → An β | 0 => some none | k+1 => orA (anyA f k) fun _ => f k
def Gro (a a' : An β) : Prop := ∀ q, a = some q → a' = some q

theorem orA_yes {a : An β} {b : Unit → An β} {v : β} (h : orA a b = some (some v)) : a = some (some v) ∨ b () = some (some v) := by
  rcases a with _|_|w
  · cases h
  · exact .inr h
  · exact .inl h
theorem orA_no {a : An β} {b : Unit → An β} (h : orA a b = some none) : a = some none ∧ b () = some none := by
  rcases a with _|_|w
  · cases h
  · exact ⟨rfl,h⟩
  · cases h
theorem orA_done {a : An β} {b : Unit → An β} (h : a.isSome = true) (k : (b ()).isSome = true) : (orA a b).isSome = true := by
  rcases a with _|_|w
  · cases h
  · exact k
  · rfl
theorem Gro.or {a a' : An β} {b b' : Unit → An β} (h : Gro a a') (k : Gro (b ()) (b' ())) : Gro (orA a b) (orA a' b') := by
  intro q e
  rcases a with _|_|w
  · cases e
  · rw [h _ rfl]; exact k _ e
  · rw [h _ rfl]; exact e
theorem biA_yes {γ : Type} {a : An β} {f : β → An γ} {v : γ} (h : biA a f = some (some v)) : ∃ w, a = some (some w) ∧ f w = some (some v) := by
  rcases a with _|_|w
  · cases h
  · cases h
  · exact ⟨w,rfl,h⟩
theorem biA_no {γ : Type} {a : An β} {f : β → An γ} (h : biA a f = some none) : a = some none ∨ ∃ w, a = some (some w) ∧ f w = some none := by
  rcases a with _|_|w
  · cases h
  · exact .inl rfl
  · exact .inr ⟨w,rfl,h⟩
theorem biA_done {γ : Type} {a : An β} {f : β → An γ} (h : a.isSome = true) (k : ∀ w, (f w).isSome = true) : (biA a f).isSome = true := by
  rcases a with _|_|w
  · cases h
  · rfl
  · exact k w
theorem Gro.bi {γ : Type} {a a' : An β} {f f' : β → An γ} (h : Gro a a') (k : ∀ w, Gro (f w) (f' w)) : Gro (biA a f) (biA a' f') := by
  intro q e
  rcases a with _|_|w
  · cases e
  · rw [h _ rfl]; exact e
  · rw [h _ rfl]; exact k w _ e
theorem Gro.refl (a : An β) : Gro a a := fun _ h => h
theorem ifA_yes {c : Prop} [Decidable c] {a : An β} {v : β} (h : ifA c a = some (some v)) : c ∧ a = some (some v) := by
  unfold ifA at h; split at h
  · exact ⟨‹_›,h⟩
  · cases h
theorem ifA_no {c : Prop} [Decidable c] {a : An β} (h : ifA c a = some none) (t : c) : a = some none := by rwa [ifA,if_pos t] at h
theorem ifA_done {c : Prop} [Decidable c] {a : An β} (h : c → a.isSome = true) : (ifA c a).isSome = true := by
  unfold ifA; split
  · exact h ‹_›
  · rfl
theorem Gro.if {c : Prop} [Decidable c] {a a' : An β} (h : Gro a a') : Gro (ifA c a) (ifA c a') := by
  unfold ifA; split
  · exact h
  · exact Gro.refl _
theorem anyA_yes {f : ℕ → An β} {v : β} : ∀ {n : ℕ}, anyA f n = some (some v) → ∃ c < n, f c = some (some v)
  | 0, h => by cases h
  | n+1, h => by
    rcases orA_yes h with h|h
    · obtain ⟨c,l,e⟩ := anyA_yes h; exact ⟨c,by omega,e⟩
    · exact ⟨n,by omega,h⟩
theorem anyA_no {f : ℕ → An β} : ∀ {n : ℕ}, anyA f n = some none → ∀ c < n, f c = some none
  | 0, _, _, l => absurd l (Nat.not_lt_zero _)
  | n+1, h, c, l => by
    obtain ⟨h,k⟩ := orA_no h
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · exact anyA_no h c l
    · exact k
theorem anyA_done {f : ℕ → An β} : ∀ {n : ℕ}, (∀ c < n, (f c).isSome = true) → (anyA f n).isSome = true
  | 0, _ => rfl
  | n+1, h => orA_done (anyA_done fun c l => h c (by omega)) (h n (Nat.lt_succ_self n))
theorem Gro.any {f g : ℕ → An β} (h : ∀ c, Gro (f c) (g c)) : ∀ n, Gro (anyA f n) (anyA g n)
  | 0 => Gro.refl _
  | n+1 => (Gro.any h n).or (h n)

/-! ## Tails are read -/

/-- The first value in a list of tries. -/
def fst? (f : ℕ → Option β) : ℕ → Option β | 0 => none | k+1 => (fst? f k).orElse fun _ => f k
theorem fst?_some {f : ℕ → Option β} {v : β} : ∀ {n : ℕ}, fst? f n = some v → ∃ c < n, f c = some v
  | 0, h => by cases h
  | n+1, h => by
    unfold fst? at h
    cases e : fst? f n with
    | none => rw [e] at h; exact ⟨n,by omega,h⟩
    | some w => rw [e] at h; obtain ⟨c,l,k⟩ := fst?_some e; exact ⟨c,by omega,by rw [k]; exact h⟩
theorem fst?_hit {f : ℕ → Option β} : ∀ {n c : ℕ}, c < n → (f c).isSome = true → (fst? f n).isSome = true
  | n+1, c, l, h => by
    unfold fst?
    cases e : fst? f n with
    | some w => rfl
    | none =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
      · have := fst?_hit l h; rw [e] at this; cases this
      · exact h

/-- Reads the rows `V` from place `i` on as a tail over `(h,j)`. -/
def tl (h j : ℕ) : ℕ → ℕ → Pat → Option TC
  | 0, _, _ => none
  | n+1, i, V => if V = [four h j i] then some (none,1) else
    (if isCap i V then (tl h j n i V.dropLast).map TC.cap else none).orElse fun _ =>
    (if isLap i V then (tl h j n i V.dropLast.dropLast).map TC.lap else none).orElse fun _ =>
      fst? (fun m => if 0 < m then (tl h j n i (V.take m)).bind fun q => (tl h j n (i+m) (V.drop m)).map q.mul else none) V.length

theorem or_some {a : Option β} {b : Unit → Option β} {v : β} (h : a.orElse b = some v) : a = some v ∨ b () = some v := by
  cases a with
  | none => exact .inr h
  | some w => exact .inl h
theorem tl_yes : ∀ (n : ℕ) {i : ℕ} {V : Pat} {q : TC}, tl h j n i V = some q → ∃ y : Tl, V = y.rows h j i ∧ q = code y
  | 0, _, _, _, e => by cases e
  | n+1, i, V, q, e => by
    unfold tl at e
    split at e
    next c => cases e; exact ⟨.row,c,rfl⟩
    rcases or_some e with e|e
    · split at e
      next c =>
        obtain ⟨r,e1,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨y,a,rfl⟩ := tl_yes n e1
        have l : V.dropLast.length = y.len := by rw [a,Tl.rows_len]
        exact ⟨.cap y,by rw [Tl.rows,← a,← l]; exact c.2,rfl⟩
      next => cases e
    rcases or_some e with e|e
    · split at e
      next c =>
        obtain ⟨r,e1,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨y,a,rfl⟩ := tl_yes n e1
        have l : V.dropLast.dropLast.length = y.len := by rw [a,Tl.rows_len]
        exact ⟨.lap y,by rw [Tl.rows,← a,← l]; exact c.2,rfl⟩
      next => cases e
    · obtain ⟨m,ml,e⟩ := fst?_some e
      split at e
      next c =>
        obtain ⟨r,e1,e⟩ := Option.bind_eq_some_iff.mp e
        obtain ⟨r',e2,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨y,a,rfl⟩ := tl_yes n e1
        obtain ⟨y',a',rfl⟩ := tl_yes n e2
        have l : y.len = m := by have := congrArg List.length a; rw [Tl.rows_len,List.length_take] at this; omega
        exact ⟨.cat y y',by rw [Tl.rows,l,← a,← a',List.take_append_drop],rfl⟩
      next => cases e
theorem tl_hit : ∀ (y : Tl) (n i : ℕ), y.len ≤ n → (tl h j n i (y.rows h j i)).isSome = true := by
  intro y
  have ord : ∀ {a : Option TC} {b : Unit → Option TC}, (a.isSome = true ∨ (b ()).isSome = true) → (a.orElse b).isSome = true := by
    intro a b h
    cases a with
    | none => exact h.resolve_left (by simp)
    | some w => rfl
  induction y with
  | row =>
    rintro (_|n) i l
    · simp [Tl.len] at l
    · unfold tl; split
      · rfl
      · exact absurd rfl ‹_›
  | cat a b ia ib =>
    rintro (_|n) i l
    · have := a.pos; simp [Tl.len] at l; omega
    rw [Tl.len] at l
    have ap := a.pos; have bp := b.pos
    unfold tl
    split
    · rfl
    refine ord (.inr (ord (.inr (fst?_hit (c:=a.len) (by rw [Tl.rows_len,Tl.len]; omega) ?_))))
    rw [if_pos ap,Tl.rows,List.take_left' (Tl.rows_len a i),List.drop_left' (Tl.rows_len a i)]
    obtain ⟨q,e⟩ := Option.isSome_iff_exists.mp (ia n i (by omega))
    obtain ⟨q',e'⟩ := Option.isSome_iff_exists.mp (ib n (i+a.len) (by omega))
    rw [e,e']; rfl
  | cap a ia =>
    rintro (_|n) i l
    · simp [Tl.len] at l
    rw [Tl.len] at l
    unfold tl
    split
    · rfl
    have d : (Tl.rows h j (.cap a) i).dropLast = a.rows h j i := by rw [Tl.rows,List.dropLast_concat]
    refine ord (.inl ?_)
    rw [if_pos (show isCap i _ from ⟨by rw [d]; exact fun e => by have := a.pos; have k := congrArg List.length e; simp at k; omega,by rw [d,Tl.rows_len]; rfl⟩),d]
    obtain ⟨q,e⟩ := Option.isSome_iff_exists.mp (ia n i (by omega))
    rw [e]; rfl
  | lap a ia =>
    rintro (_|n) i l
    · simp [Tl.len] at l
    rw [Tl.len] at l
    unfold tl
    split
    · rfl
    have d : (Tl.rows h j (.lap a) i).dropLast.dropLast = a.rows h j i := by rw [Tl.rows,List.dropLast_concat,List.dropLast_concat]
    refine ord (.inr (ord (.inl ?_)))
    rw [if_pos (show isLap i _ from ⟨by rw [d]; exact fun e => by have := a.pos; have k := congrArg List.length e; simp at k; omega,by rw [d,Tl.rows_len]; rfl⟩),d]
    obtain ⟨q,e⟩ := Option.isSome_iff_exists.mp (ia n i (by omega))
    rw [e]; rfl

/-- `Y` is a tail behind `X` that points to a row `(b,c,·,·)/1` of `X`; `X` stands from place `j` on. -/
def spotOK (X Y : Pat) (j : ℕ) : Bool := (List.range X.length).any fun p => [false,true].any fun s =>
  decide (Spot X p s j) && (tl (ent X p s) (j+p) Y.length (j+X.length) Y).isSome
theorem spotOK_iff : spotOK X Y j = true ↔ ∃ p s, Spot X p s j ∧ ∃ y : Tl, Y = y.rows (ent X p s) (j+p) (j+X.length) := by
  unfold spotOK
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,_,s,_,a,b⟩
    obtain ⟨q,e⟩ := Option.isSome_iff_exists.mp b
    obtain ⟨y,e,_⟩ := tl_yes _ e
    exact ⟨p,s,a,y,e⟩
  · rintro ⟨p,s,a,y,rfl⟩
    exact ⟨p,a.1,s,by cases s <;> simp,a,tl_hit y _ _ (by rw [Tl.rows_len])⟩

theorem first_ent : ∀ (y : Tl) (i : ℕ), ∃ R, y.rows h j i = four h j i :: R
  | .row, _ => ⟨[],rfl⟩
  | .cat a b, i => by obtain ⟨R,e⟩ := first_ent a i; exact ⟨_,by rw [Tl.rows,e]; rfl⟩
  | .cap a, i => by obtain ⟨R,e⟩ := first_ent a i; exact ⟨_,by rw [Tl.rows,e]; rfl⟩
  | .lap a, i => by obtain ⟨R,e⟩ := first_ent a i; exact ⟨_,by rw [Tl.rows,e]; rfl⟩
/-- Reads a row `(0,1,2,3,j,j+1)/3` and a tail with first entry in `[lo,hi)`. -/
def sqC (lo hi j : ℕ) (V : Pat) : Option TC :=
  if V.take 1 = [nodeRow 3 j] ∧ lo ≤ ent V 1 false ∧ ent V 1 false < hi then tl (ent V 1 false) j V.length (j+1) (V.drop 1) else none
theorem sqC_yes {lo hi : ℕ} (e : sqC lo hi j V = some q) : ∃ (y : Tl) (h : ℕ), lo ≤ h ∧ h < hi ∧ V = sqT y h j ∧ q = code y := by
  unfold sqC at e
  split at e
  next c =>
    obtain ⟨y,a,b⟩ := tl_yes _ e
    exact ⟨y,_,c.2.1,c.2.2,by rw [sqT,← a,← c.1,List.take_append_drop],b⟩
  next => cases e
theorem sqC_hit {lo hi : ℕ} (y : Tl) (a : lo ≤ h) (b : h < hi) : (sqC lo hi j (sqT y h j)).isSome = true := by
  obtain ⟨R,e⟩ := first_ent (h:=h) (j:=j) y (j+1)
  have d : ent (sqT y h j) 1 false = h := by rw [sqT,e]; rfl
  unfold sqC
  rw [d,if_pos ⟨rfl,a,b⟩]
  exact tl_hit y _ _ (by simp [sqT])

/-! ## The two searches -/

section
variable (rb : Pat → An Pat) (rw' : ℕ → Pat → Pat → An Pat)
/-- Two words one after the other, as rows at place 5. -/
def glue (W W' : Pat) : Pat := W ++ liftAt 5 W.length W'
def partA (p : ℕ) (A V : Pat) : An Pat := ifA (V = relabel p A.length (unlayer p A.length V)) (biA (rb (unlayer p A.length V)) fun W => ifA (W ≠ []) (some (some (relabel p 1 W))))
def catA (s : ℕ) (A V : Pat) (i : ℕ) : An Pat := ifA (0 < i) (biA (rw' s A (V.take i)) fun W => biA (rw' s (A ++ V.take i) (V.drop i)) fun W' => some (some (glue W W')))
def idleA (s : ℕ) (A V : Pat) (i : ℕ) : An Pat := biA (rw' s A (V.take i)) fun W => ifA (spotOK (V.take i) (V.drop i) (slot A) = true) (some (some W))
def sqrA (s : ℕ) (A V : Pat) (i : ℕ) : An Pat := biA (rw' s A (V.take i)) fun W => some ((sqC (slot A) (slot A+i) (slot A+i) (V.drop i)).map fun q => glue W (relabel 0 1 (fac q)))
def stepW (s : ℕ) (A V : Pat) : An Pat :=
  if V = [BOGainMultiplication.stub (slot A)] then some (some [BOGainMultiplication.stub 5]) else
    orA (partA rb 0 A V) fun _ => orA (partA rb 1 A V) fun _ =>
    orA (ifA (isCap (slot A) V) (biA (rw' s A V.dropLast) fun W => some (some (W ++ [nodeRow 5 (5+W.length)])))) fun _ =>
    orA (ifA (isLap (slot A) V) (biA (rw' s A V.dropLast.dropLast) fun W => some (some (W ++ [nodeRow 5 (5+W.length)] ++ [nodeRow (5+W.length) (5+W.length+1)])))) fun _ =>
    orA (some ((sqC 4 s (slot A) V).map fun q => relabel 0 1 (fac q))) fun _ =>
    orA (anyA (catA rw' s A V) V.length) fun _ => orA (anyA (idleA rw' s A V) V.length) fun _ => anyA (sqrA rw' s A V) V.length

def cutA (U : Pat) (i : ℕ) : An Pat := ifA (0 < i) (biA (rw' (slot (U.take i)) (U.take i) (U.drop i)) fun W' => biA (rb (U.take i)) fun W =>
  ifA (W ≠ []) (some (some (W ++ liftAt 5 (slot W-5) W'))))
def tailA (U : Pat) (i : ℕ) : An Pat := biA (rb (U.take i)) fun W => ifA (spotOK (U.take i) (U.drop i) 4 = true) (some (some W))
def fiveA (U : Pat) : An Pat := match next5 U with
  | none => some none
  | some W => rb W
def dropA (U : Pat) : An Pat := ifA (U.length ≠ 0 ∧ Raw.case (stem++U) = .del) (rb U.dropLast)
def stepB (lf : Pat → Bool) (U : Pat) : An Pat :=
  if preB U = true then if lf U = true then some (some U) else
    orA (anyA (cutA rb rw' U) U.length) fun _ => orA (fiveA rb U) fun _ => orA (dropA rb U) fun _ => anyA (tailA rb U) U.length else some none
end

/-- Both searches to a given depth, over the leaves `lf`. -/
def tst (lf : Pat → Bool) : ℕ → (Pat → An Pat) × (ℕ → Pat → Pat → An Pat)
  | 0 => (fun _ => none,fun _ _ _ => none)
  | k+1 => (stepB (tst lf k).1 (tst lf k).2 lf,stepW (tst lf k).1 (tst lf k).2)
def blk (lf : Pat → Bool) (k : ℕ) (U : Pat) : An Pat := (tst lf k).1 U
def wrd (lf : Pat → Bool) (k s : ℕ) (A V : Pat) : An Pat := (tst lf k).2 s A V
theorem blk_step (k : ℕ) (U : Pat) : blk lf (k+1) U = stepB (blk lf k) (wrd lf k) lf U := rfl
theorem wrd_step (k s : ℕ) (A V : Pat) : wrd lf (k+1) s A V = stepW (blk lf k) (wrd lf k) s A V := rfl

theorem step_gro {rb rb' : Pat → An Pat} {rw rw' : ℕ → Pat → Pat → An Pat} (b : ∀ U, Gro (rb U) (rb' U)) (w : ∀ s A V, Gro (rw s A V) (rw' s A V)) :
    (∀ U, Gro (stepB rb rw lf U) (stepB rb' rw' lf U)) ∧ ∀ s A V, Gro (stepW rb rw s A V) (stepW rb' rw' s A V) := by
  constructor
  · intro U
    unfold stepB
    split
    · split
      · exact Gro.refl _
      · refine (Gro.any (fun i => .if (.bi (w _ _ _) fun _ => .bi (b _) fun _ => .refl _)) _).or (Gro.or ?_ (Gro.or (.if (b _)) (Gro.any (fun i => .bi (b _) fun _ => .refl _) _)))
        unfold fiveA
        split
        · exact Gro.refl _
        · exact b _
    · exact Gro.refl _
  · intro s A V
    unfold stepW
    split
    · exact Gro.refl _
    · exact .or (.if (.bi (b _) fun _ => .refl _)) (.or (.if (.bi (b _) fun _ => .refl _)) (.or (.if (.bi (w _ _ _) fun _ => .refl _)) (.or (.if (.bi (w _ _ _) fun _ => .refl _))
        (.or (.refl _) (.or (Gro.any (fun i => .if (.bi (w _ _ _) fun _ => .bi (w _ _ _) fun _ => .refl _)) _)
          (.or (Gro.any (fun i => .bi (w _ _ _) fun _ => .refl _) _) (Gro.any (fun i => .bi (w _ _ _) fun _ => .refl _) _)))))))

theorem tst_succ : ∀ k, (∀ U, Gro (blk lf k U) (blk lf (k+1) U)) ∧ ∀ s A V, Gro (wrd lf k s A V) (wrd lf (k+1) s A V)
  | 0 => ⟨fun _ _ h => (by cases h),fun _ _ _ _ h => (by cases h)⟩
  | k+1 => step_gro (tst_succ k).1 (tst_succ k).2
theorem blk_mono (l : j ≤ k) (U : Pat) : Gro (blk lf j U) (blk lf k U) := by
  induction l with
  | refl => exact Gro.refl _
  | step _ ih => exact fun _ h => (tst_succ _).1 _ _ (ih _ h)
theorem wrd_mono (l : j ≤ k) (s : ℕ) (A V : Pat) : Gro (wrd lf j s A V) (wrd lf k s A V) := by
  induction l with
  | refl => exact Gro.refl _
  | step _ ih => exact fun _ h => (tst_succ _).2 _ _ _ _ (ih _ h)

/-! ## A yes is right -/

theorem mapRow_four {c d i : ℕ} {r : Row×ℕ} (ci : c ≤ i) (e : mapRow (sh c d) r = four h j (i+d)) : ∃ h0 j0, r = four h0 j0 i ∧ h = sh c d h0 ∧ j = sh c d j0 := by
  obtain ⟨l,m⟩ := r
  simp only [mapRow,four,Prod.mk.injEq] at e
  obtain ⟨e,rfl⟩ := e
  rcases l with _|⟨a,_|⟨b,_|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩⟩⟩ <;> simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true,and_false,reduceCtorEq] at e
  obtain ⟨e1,e2,e3,e4⟩ := e
  have x' : x = i := by unfold sh at e3; split_ifs at e3 <;> omega
  have y' : y = i+1 := by unfold sh at e4; split_ifs at e4 <;> omega
  subst x' y'
  exact ⟨a,b,rfl,e1.symm,e2.symm⟩

/-- A word meets the condition on row `p` at every place if it does at one. -/
theorem spot_all {g : ℕ} {T : ℕ → Pat} {F : O → O} {s : Bool} {j0 : ℕ} (t : WL g T F) (gj : g ≤ j0) (h : Spot (T j0) p s j0) : ∀ j, g ≤ j → Spot (T j) p s j := by
  have lo := t.low
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le gj
  have lg : (T (g+d)).length = (T g).length := t.len le_rfl d
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have pg : p < (T g).length := lg ▸ h1
  have e2 := h2
  rw [← t.shift g g le_rfl le_rfl d,getD_lift _ _ _ pg,t.shift g g le_rfl le_rfl d,show g+d+p = g+p+d by omega] at e2
  obtain ⟨b0,c0,e0,eb,ec⟩ := mapRow_four (show g ≤ g+p by omega) e2
  rw [eb] at h3 h4
  rw [ec] at h4 h5
  have b3 : 3 ≤ b0 := by unfold sh at h3; split_ifs at h3 <;> omega
  have bc : b0 < c0 := by unfold sh at h4; split_ifs at h4 <;> omega
  have cj : c0 < g+p := by unfold sh at h5; split_ifs at h5 <;> omega
  intro j gj'
  obtain ⟨d',rfl⟩ := Nat.exists_eq_add_of_le gj'
  have lj : (T (g+d')).length = (T g).length := t.len le_rfl d'
  have key : (T (g+d')).getD p ([],0) = four (sh g d' b0) (sh g d' c0) (g+d'+p) := by
    rw [← t.shift g g le_rfl le_rfl d',getD_lift _ _ _ pg,e0]
    simp only [mapRow,four,List.map_cons,List.map_nil,sh_up (show g ≤ g+p by omega),sh_up (show g ≤ g+p+1 by omega)]
    simp; omega
  have ef : ent (T (g+d')) p false = sh g d' b0 := by unfold ent; rw [key]; rfl
  have et : ent (T (g+d')) p true = sh g d' c0 := by unfold ent; rw [key]; rfl
  refine ⟨by omega,by rw [ef,et]; exact key,?_,?_,?_,fun q => by rw [lj,← lg]; exact h6 q⟩
  · rw [ef]; unfold sh; split_ifs <;> omega
  · rw [ef,et]; unfold sh; split_ifs <;> omega
  · rw [et]; unfold sh; split_ifs <;> omega

theorem law_at {S : ℕ → Pat} {F : O → O} {m k : O} (s : Law S F m k) (h : 5 ≤ j) : S j = liftAt 5 (j-5) (S 5) := by
  rw [s.shift 5 (by norm_num) 5 (by norm_num) le_rfl]; congr 1; omega
theorem slot_len (A : Pat) : slot A - 4 = A.length := by rw [slot_eq]; omega
theorem slot_pos (h : V ≠ []) : 5 ≤ slot V := by have := List.length_pos_iff.mpr h; rw [slot_eq]; omega
theorem lift_part (p : ℕ) (hp : p ≤ 1) (W : Pat) (h : 5 ≤ j) : liftAt 5 (j-5) (relabel p 1 W) = relabel p (j-4) W := by
  have := OutsideFour.shift_relabel hp W 5 (by norm_num) 5 (by norm_num) le_rfl (j-5)
  rw [show 5-4 = 1 from rfl] at this
  rw [this]; congr 1; omega

theorem yes_right (iff : ∀ U, lf U = true ↔ Wide.BlkA U) : ∀ k, (∀ {U V}, blk lf k U = some (some V) → St (.bl U) (.bl V)) ∧
    ∀ {s A V W}, 4 < s → s ≤ slot A → wrd lf k s A V = some (some W) → ∃ g T S, g ≤ s ∧ St (.wo g T) (.wo S) ∧ T (slot A) = V ∧ S 5 = W
  | 0 => ⟨fun h => (by cases h),fun _ _ h => (by cases h)⟩
  | k+1 => by
    obtain ⟨hb,hw⟩ := yes_right iff k
    constructor
    · intro U V h
      rw [blk_step,stepB] at h
      split at h
      swap; · cases h
      next p =>
      have p := preB_iff.mp p
      split at h
      next e => cases h; exact .leaf ((iff U).mp e)
      rcases orA_yes h with h|h
      · obtain ⟨i,_,h⟩ := anyA_yes h
        obtain ⟨c,h⟩ := ifA_yes h
        obtain ⟨W',w,h⟩ := biA_yes h
        obtain ⟨W,b,h⟩ := biA_yes h
        obtain ⟨n,h⟩ := ifA_yes h
        cases h
        have u := hb b
        obtain ⟨e,x,H,B⟩ := u.good
        have l := List.length_pos_iff.mpr n
        have lU := slot_gt (Weak.nonempty H (B.large l))
        obtain ⟨g,T,S,gs,t,e1,e2⟩ := hw lU le_rfl w
        obtain ⟨_,F,m,k',_,ls⟩ := t.good
        have q := St.app u t l gs
        rw [e1,List.take_append_drop,law_at ls (slot_pos n),e2] at q
        exact q
      rcases orA_yes h with h|h
      · unfold fiveA at h
        split at h
        next => cases h
        next W e =>
          have f := next5_iff.mp e
          exact .back ⟨p.linked,p.valid,p.stable,f.1,f.2⟩ (hb h)
      rcases orA_yes h with h|h
      · obtain ⟨c,h⟩ := ifA_yes h
        exact .drop ⟨p.linked,p.valid,p.stable,c.2,c.1,rfl⟩ (hb h)
      · obtain ⟨i,l,h⟩ := anyA_yes h
        obtain ⟨W,b,h⟩ := biA_yes h
        obtain ⟨c,h⟩ := ifA_yes h
        cases h
        obtain ⟨q,s,⟨q1,q2,b3,bc,cj,q6⟩,y,e⟩ := spotOK_iff.mp c
        have u := hb b
        have eU : U = U.take i ++ U.drop i := (List.take_append_drop ..).symm
        rw [eU,e]
        generalize U.take i = X at *
        have D : X = X.take q ++ [four (ent X q false) (ent X q true) (4+q)] ++ X.drop (q+1) := by
          rw [← q2,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem q1,Option.getD_some,List.append_assoc,List.singleton_append,List.getElem_cons_drop,List.take_append_drop]
        generalize hb1 : ent X q false = b' at *
        generalize hc1 : ent X q true = c' at *
        have sA : 4+q = slot (X.take q) := by rw [slot_eq,List.length_take]; omega
        have sX : 4+X.length = slot X := by rw [slot_eq]
        rw [sA] at D cj ⊢
        cases s with
        | false =>
          have es := hb1
          rw [es,sX]
          have := St.dead (A:=X.take q) (W:=X.drop (q+1)) (b:=b') (c:=c') (V:=V) (by rw [← D]; exact u) b3 bc cj y
          rwa [← D] at this
        | true =>
          have es := hc1
          have n : X.drop (q+1) = [] := List.drop_eq_nil_of_le (by rw [q6 rfl])
          rw [n,List.append_nil] at D
          have := St.idle (A:=X.take q) (b:=b') (c:=c') (V:=V) (by rw [← D]; exact u) b3 bc cj y
          rw [← D] at this
          rwa [es,show 4+X.length = slot (X.take q)+1 by rw [← sA,← q6 rfl]; omega]
    · intro s A V W s4 sA h
      have a5 : 5 ≤ slot A := by omega
      have part : ∀ p, p ≤ 1 → partA (blk lf k) p A V = some (some W) → ∃ X Y, St (.bl X) (.bl Y) ∧ 0 < Y.length ∧ relabel p (slot A - 4) X = V ∧ relabel p 1 Y = W := by
        intro p hp h
        obtain ⟨e,h⟩ := ifA_yes h
        obtain ⟨Y,b,h⟩ := biA_yes h
        obtain ⟨n,h⟩ := ifA_yes h
        cases h
        exact ⟨_,Y,hb b,List.length_pos_iff.mpr n,by rw [slot_len]; exact e.symm,rfl⟩
      rw [wrd_step,stepW] at h
      split at h
      next e => cases h; exact ⟨5,_,_,s4,.self,e.symm,rfl⟩
      rcases orA_yes h with h|h
      · obtain ⟨X,Y,b,l,e,e'⟩ := part 0 (by omega) h
        exact ⟨5,_,_,s4,.mul b l,e,e'⟩
      rcases orA_yes h with h|h
      · obtain ⟨X,Y,b,l,e,e'⟩ := part 1 le_rfl h
        exact ⟨5,_,_,s4,.pow b l,e,e'⟩
      rcases orA_yes h with h|h
      · obtain ⟨⟨_,c⟩,h⟩ := ifA_yes h
        obtain ⟨X,w,h⟩ := biA_yes h
        cases h
        obtain ⟨g,T,S,gs,t,e,e'⟩ := hw s4 sA w
        exact ⟨g,_,_,gs,.cap t,by unfold OutsideFour.cap; rw [e]; exact c.symm,by unfold OutsideFour.cap; rw [e']⟩
      rcases orA_yes h with h|h
      · obtain ⟨⟨_,c⟩,h⟩ := ifA_yes h
        obtain ⟨X,w,h⟩ := biA_yes h
        cases h
        obtain ⟨g,T,S,gs,t,e,e'⟩ := hw s4 sA w
        exact ⟨g,_,_,gs,.lap t,by unfold OutsideFour.lap; rw [e]; exact c.symm,by unfold OutsideFour.lap; rw [e']⟩
      rcases orA_yes h with h|h
      · obtain ⟨q,e,rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj h)
        obtain ⟨y,h0,h4,hs,rfl,rfl⟩ := sqC_yes e
        exact ⟨h0+1,_,_,hs,.sq y h0 h4,rfl,rfl⟩
      have second : ∀ {X : Pat} {q : TC} {S : ℕ → Pat} {F : O → O} {m k' : O}, Law S F m k' → S 5 = X →
          cat S (fun j => relabel 0 (j-4) (fac q)) 5 = glue X (relabel 0 1 (fac q)) := by
        intro X q S F m k' l e
        unfold OutsideFour.cat glue
        rw [e]; congr 1
        have := lift_part 0 (by omega) (fac q) (j:=5+X.length) (by omega)
        rw [show 5+X.length-5 = X.length by omega] at this
        exact this.symm
      rcases orA_yes h with h|h
      · obtain ⟨i,l,h⟩ := anyA_yes h
        obtain ⟨c,h⟩ := ifA_yes h
        obtain ⟨X,w,h⟩ := biA_yes h
        obtain ⟨X',w',h⟩ := biA_yes h
        cases h
        obtain ⟨g,T,S,gs,t,e,e'⟩ := hw s4 sA w
        obtain ⟨g',T',S',gs',t',f,f'⟩ := hw s4 (by rw [slot_add]; omega) w'
        obtain ⟨_,_,_,_,_,ls⟩ := t'.good
        refine ⟨max g g',_,_,max_le gs gs',.cat t t',?_,?_⟩
        · unfold OutsideFour.cat; rw [e,← slot_add,f,List.take_append_drop]
        · unfold OutsideFour.cat glue; rw [e',law_at ls (by omega),f',show 5+X.length-5 = X.length by omega]
      rcases orA_yes h with h|h
      · obtain ⟨i,l,h⟩ := anyA_yes h
        obtain ⟨X,w,h⟩ := biA_yes h
        obtain ⟨c,h⟩ := ifA_yes h
        cases h
        obtain ⟨g,T,S,gs,t,e,e'⟩ := hw s4 sA w
        obtain ⟨_,_,_,_,wl,_⟩ := t.good
        obtain ⟨p,s',sp,y,ey⟩ := spotOK_iff.mp c
        rw [← e] at sp ey
        refine ⟨g,_,_,gs,.idleW t y p s' (spot_all wl (by omega) sp),?_,e'⟩
        unfold addI
        rw [← ey,e,List.take_append_drop]
      · obtain ⟨i,l,h⟩ := anyA_yes h
        obtain ⟨X,w,h⟩ := biA_yes h
        obtain ⟨q,c,rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj h)
        obtain ⟨g,T,S,gs,t,e,e'⟩ := hw s4 sA w
        obtain ⟨_,_,_,_,wl,ls⟩ := t.good
        obtain ⟨y,h,h1,h2,ey,rfl⟩ := sqC_yes c
        have len : (T (slot A)).length = i := by rw [e,List.length_take]; omega
        obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le h1
        have lens : ∀ j, g ≤ j → (T j).length = i := fun j gj => by
          have := wl.len le_rfl (j-g); have h' := wl.len le_rfl (slot A-g)
          rw [show g+(j-g) = j by omega] at this
          rw [show g+(slot A-g) = slot A by omega] at h'
          omega
        refine ⟨g,_,_,gs,.sqR t y p (fun j gj => by rw [lens j gj]; omega),?_,second ls e'⟩
        unfold addS
        rw [len,List.append_assoc]
        have : sqT y (slot A+p) (slot A+i) = [nodeRow 3 (slot A+i)] ++ y.rows (slot A+p) (slot A+i) (slot A+i+1) := rfl
        rw [← this,← ey,e,List.take_append_drop]

/-! ## A no is right -/

theorem long (X : Pat) (y : Tl) (h j i : ℕ) : X.length < (X ++ y.rows h j i).length := by rw [List.length_append,Tl.rows_len]; have := y.pos; omega

theorem stand_ne (iff : ∀ U, lf U = true ↔ Wide.BlkA U) (u : St (.bl U) (.bl V)) (l : 0 < V.length) (h : blk lf k U = some (some W)) : W ≠ [] := by
  obtain ⟨_,x,H,b⟩ := u.good
  obtain ⟨_,x',H',b'⟩ := ((yes_right iff k).1 h).good
  have e := hasRankRaw_unique H'.rank H.rank
  subst e
  exact List.length_pos_iff.mp (Weak.nonempty (of_block b') (b.large l))

theorem no_right (iff : ∀ U, lf U = true ↔ Wide.BlkA U) {o : Ob} {o' : OutsideFour.Obj} (h : St o o') :
    match o, o' with
    | .bl U, .bl _ => ∀ k, blk lf k U ≠ some none
    | .wo g T, .wo _ => ∀ k s A, g ≤ s → s ≤ slot A → wrd lf k s A (T (slot A)) ≠ some none
    | _, _ => True := by
  have b0 : ∀ {U V k}, St (.bl U) (.bl V) → blk lf (k+1) U = some none →
      lf U = false ∧ (∀ i < U.length, cutA (blk lf k) (wrd lf k) U i = some none) ∧ fiveA (blk lf k) U = some none ∧ dropA (blk lf k) U = some none ∧ ∀ i < U.length, tailA (blk lf k) U i = some none := by
    intro U V k b h
    obtain ⟨_,x,H,_⟩ := b.good
    rw [blk_step,stepB,if_pos (preB_iff.mpr ⟨H.linked,H.valid,H.stable⟩)] at h
    split at h
    · cases h
    next e =>
    obtain ⟨a,h⟩ := orA_no h
    obtain ⟨b,h⟩ := orA_no h
    obtain ⟨c,h⟩ := orA_no h
    exact ⟨Bool.eq_false_iff.mpr e,anyA_no a,b,c,anyA_no h⟩
  have w0 : ∀ {A V k s}, wrd lf (k+1) s A V = some none → V ≠ [BOGainMultiplication.stub (slot A)] ∧
      (partA (blk lf k) 0 A V = some none ∧ partA (blk lf k) 1 A V = some none) ∧
      (isCap (slot A) V → wrd lf k s A V.dropLast = some none) ∧ (isLap (slot A) V → wrd lf k s A V.dropLast.dropLast = some none) ∧
      sqC 4 s (slot A) V = none ∧ (∀ i < V.length, catA (wrd lf k) s A V i = some none) ∧ (∀ i < V.length, idleA (wrd lf k) s A V i = some none) ∧
      ∀ i < V.length, sqrA (wrd lf k) s A V i = some none := by
    intro A V k s h
    rw [wrd_step,stepW] at h
    split at h
    · cases h
    next e =>
    obtain ⟨a,h⟩ := orA_no h
    obtain ⟨b,h⟩ := orA_no h
    obtain ⟨c,h⟩ := orA_no h
    obtain ⟨d,h⟩ := orA_no h
    obtain ⟨f,h⟩ := orA_no h
    obtain ⟨g,h⟩ := orA_no h
    obtain ⟨i,h⟩ := orA_no h
    refine ⟨e,⟨a,b⟩,fun q => ?_,fun q => ?_,?_,anyA_no g,anyA_no i,anyA_no h⟩
    · rcases biA_no (ifA_no c q) with c|⟨w,_,c⟩
      · exact c
      · cases c
    · rcases biA_no (ifA_no d q) with c|⟨w,_,c⟩
      · exact c
      · cases c
    · simpa using f
  have part : ∀ (p : ℕ) {U V A k}, St (.bl U) (.bl V) → 0 < V.length → (∀ k, blk lf k U ≠ some none) → partA (blk lf k) p A (relabel p (slot A - 4) U) ≠ some none := by
    intro p U V A k u l iv h
    rw [slot_len] at h
    have q := ifA_no h (by rw [Compose.Tm.unlayer_relabel])
    rw [Compose.Tm.unlayer_relabel] at q
    rcases biA_no q with q|⟨w,e,q⟩
    · exact iv k q
    · have := ifA_no q (stand_ne iff u l e); cases this
  have wpos : ∀ {g T S}, St (.wo g T) (.wo S) → ∀ {j}, g ≤ j → 0 < (T j).length := fun t j l => by
    obtain ⟨_,_,_,_,w,_⟩ := t.good; exact w.pos j l
  induction h with
  | leaf h =>
    rintro (_|k) e
    · cases e
    · have := (b0 (.leaf h) e).1
      rw [(iff _).mpr h] at this; cases this
  | @app U V T S g u t l gl iu iw =>
    rintro (_|k) e
    · cases e
    have p := wpos t gl
    obtain ⟨_,x,H,b⟩ := u.good
    have h := (b0 (.app u t l gl) e).2.1 U.length (by rw [List.length_append]; omega)
    have h := ifA_no h (Weak.nonempty H (b.large l))
    rw [List.take_left,List.drop_left] at h
    rcases biA_no h with h|⟨w,_,h⟩
    · exact iw k _ U gl le_rfl h
    rcases biA_no h with h|⟨w',e',h⟩
    · exact iu k h
    · have := ifA_no h (stand_ne iff u l e'); cases this
  | back s w iw =>
    rintro (_|k) e
    · cases e
    have h := (b0 (.back s w) e).2.2.1
    unfold fiveA at h
    rw [next5_iff.mpr ⟨s.isM,s.step⟩] at h
    exact iw k h
  | drop s w iw =>
    rintro (_|k) e
    · cases e
    have h := ifA_no (b0 (.drop s w) e).2.2.2.1 ⟨s.step.1,s.isDel⟩
    rw [← s.step.2] at h
    exact iw k h
  | @dead A W V b c u b3 bc cj y iu =>
    rintro (_|k) e
    · cases e
    have h := (b0 (.dead u b3 bc cj y) e).2.2.2.2 (A++[four b c (slot A)]++W).length (long _ _ _ _ _)
    unfold tailA at h
    rw [List.take_left,List.drop_left] at h
    rcases biA_no h with h|⟨w,_,h⟩
    · exact iu k h
    · have sA : 4+A.length = slot A := by rw [slot_eq]
      have g : (A++[four b c (slot A)]++W).getD A.length ([],0) = four b c (slot A) := by simp [List.getD_eq_getElem?_getD]
      have e1 : ent (A++[four b c (slot A)]++W) A.length false = b := by unfold ent; rw [g]; rfl
      have e2 : ent (A++[four b c (slot A)]++W) A.length true = c := by unfold ent; rw [g]; rfl
      have := ifA_no h (spotOK_iff.mpr ⟨A.length,false,⟨by simp,by rw [e1,e2,sA]; exact g,by rw [e1]; exact b3,by rw [e1,e2]; exact bc,by rw [e2,sA]; exact cj,by simp⟩,y,
        by rw [e1,sA,← slot_eq]⟩)
      cases this
  | @idle A V b c u b3 bc cj y iu =>
    rintro (_|k) e
    · cases e
    have h := (b0 (.idle u b3 bc cj y) e).2.2.2.2 (A++[four b c (slot A)]).length (long _ _ _ _ _)
    unfold tailA at h
    rw [List.take_left,List.drop_left] at h
    rcases biA_no h with h|⟨w,_,h⟩
    · exact iu k h
    · have sA : 4+A.length = slot A := by rw [slot_eq]
      have g : (A++[four b c (slot A)]).getD A.length ([],0) = four b c (slot A) := by simp [List.getD_eq_getElem?_getD]
      have e1 : ent (A++[four b c (slot A)]) A.length false = b := by unfold ent; rw [g]; rfl
      have e2 : ent (A++[four b c (slot A)]) A.length true = c := by unfold ent; rw [g]; rfl
      have := ifA_no h (spotOK_iff.mpr ⟨A.length,true,⟨by simp,by rw [e1,e2,sA]; exact g,by rw [e1]; exact b3,by rw [e1,e2]; exact bc,by rw [e2,sA]; exact cj,by simp⟩,y,
        by rw [e2,sA,List.length_append,← Nat.add_assoc,sA]; rfl⟩)
      cases this
  | self =>
    rintro (_|k) s A _ _ e
    · cases e
    exact (w0 e).1 rfl
  | mul v l iv =>
    rintro (_|k) s A _ _ e
    · cases e
    exact part 0 v l iv (w0 e).2.1.1
  | pow v l iv =>
    rintro (_|k) s A _ _ e
    · cases e
    exact part 1 v l iv (w0 e).2.1.2
  | @cat T T' S S' g g' t t' i1 i2 =>
    rintro (_|k) s A l l' e
    · cases e
    have p := wpos t (j:=slot A) (by omega)
    have p' := wpos t' (j:=slot A + (T (slot A)).length) (by omega)
    have h := (w0 e).2.2.2.2.2.1 (T (slot A)).length (by unfold OutsideFour.cat; rw [List.length_append]; omega)
    have h := ifA_no h p
    unfold OutsideFour.cat at h
    rw [List.take_left,List.drop_left] at h
    rcases biA_no h with h|⟨_,_,h⟩
    · exact i1 k s A (by omega) l' h
    rcases biA_no h with h|⟨_,_,h⟩
    · rw [← slot_add] at h
      exact i2 k s _ (by omega) (by rw [slot_add]; omega) h
    · cases h
  | @cap T S g t it =>
    rintro (_|k) s A l l' e
    · cases e
    have p := wpos t (j:=slot A) (by omega)
    have q : (OutsideFour.cap T (slot A)).dropLast = T (slot A) := by simp [OutsideFour.cap]
    have h := (w0 e).2.2.1 ⟨by rw [q]; exact List.length_pos_iff.mp p,by rw [q]; rfl⟩
    rw [q] at h
    exact it k s A l l' h
  | @lap T S g t it =>
    rintro (_|k) s A l l' e
    · cases e
    have p := wpos t (j:=slot A) (by omega)
    have q : (OutsideFour.lap T (slot A)).dropLast.dropLast = T (slot A) := by simp [OutsideFour.lap]
    have h := (w0 e).2.2.2.1 ⟨by rw [q]; exact List.length_pos_iff.mp p,by rw [q]; rfl⟩
    rw [q] at h
    exact it k s A l l' h
  | @idleW T S g t y p s' ok it =>
    rintro (_|k) s A l l' e
    · cases e
    have h := (w0 e).2.2.2.2.2.2.1 (T (slot A)).length (by unfold addI; rw [List.length_append,Tl.rows_len]; have := y.pos; omega)
    unfold idleA addI at h
    rw [List.take_left,List.drop_left] at h
    rcases biA_no h with h|⟨_,_,h⟩
    · exact it k s A l l' h
    · have := ifA_no h (spotOK_iff.mpr ⟨p,s',ok _ (by omega),y,rfl⟩); cases this
  | sq y h h4 =>
    rintro (_|k) s A l l' e
    · cases e
    have h := (w0 e).2.2.2.2.1
    have := sqC_hit (j:=slot A) y h4 (show _ < s by omega)
    rw [h] at this; cases this
  | @sqR T S g t y p ok it =>
    rintro (_|k) s A l l' e
    · cases e
    have h := (w0 e).2.2.2.2.2.2.2 (T (slot A)).length (by unfold addS; simp only [List.length_append,List.length_singleton]; omega)
    unfold sqrA addS at h
    rw [List.append_assoc,List.take_left,List.drop_left] at h
    rcases biA_no h with h|⟨_,_,h⟩
    · exact it k s A l l' h
    · have := sqC_hit (lo:=slot A) (hi:=slot A+(T (slot A)).length) (j:=slot A+(T (slot A)).length) y (show slot A ≤ slot A+p by omega) (by have := ok (slot A) (by omega); omega)
      unfold sqT at this
      simp only [Option.some.injEq,Option.map_eq_none_iff] at h
      rw [h] at this; cases this

/-! ## The search ends -/

def DoneB (lf : Pat → Bool) (U : Pat) : Prop := ∃ N, ∀ k, N ≤ k → (blk lf k U).isSome = true
def DoneW (lf : Pat → Bool) (s : ℕ) (A V : Pat) : Prop := ∃ N, ∀ k, N ≤ k → (wrd lf k s A V).isSome = true
theorem upB (h : ∃ k, (blk lf k U).isSome = true) : DoneB lf U := by
  obtain ⟨N,h⟩ := h
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨N,fun k l => by rw [blk_mono l U _ e]; rfl⟩
theorem upW {s : ℕ} (h : ∃ k, (wrd lf k s A V).isSome = true) : DoneW lf s A V := by
  obtain ⟨N,h⟩ := h
  obtain ⟨r,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨N,fun k l => by rw [wrd_mono l s A V _ e]; rfl⟩

theorem word_done {s : ℕ} (parts : ∀ p, V = relabel p A.length (unlayer p A.length V) → DoneB lf (unlayer p A.length V))
    (left : ∀ i < V.length, DoneW lf s A (V.take i)) (right : ∀ i < V.length, 0 < i → DoneW lf s (A ++ V.take i) (V.drop i)) : DoneW lf s A V := by
  have one : ∀ p, ∃ N, ∀ k, N ≤ k → (partA (blk lf k) p A V).isSome = true := by
    intro p
    by_cases c : V = relabel p A.length (unlayer p A.length V)
    · obtain ⟨N,h⟩ := parts p c
      exact ⟨N,fun k l => ifA_done fun _ => biA_done (h k l) fun _ => ifA_done fun _ => rfl⟩
    · exact ⟨0,fun k _ => ifA_done fun d => absurd d c⟩
  have cp : ∃ N, ∀ k, N ≤ k → isCap (slot A) V → (wrd lf k s A V.dropLast).isSome = true := by
    by_cases c : isCap (slot A) V
    · obtain ⟨N,h⟩ := left (V.length-1) (by have := List.length_pos_iff.mpr c.1; rw [List.length_dropLast] at this; omega)
      rw [← List.dropLast_eq_take] at h
      exact ⟨N,fun k l _ => h k l⟩
    · exact ⟨0,fun k _ d => absurd d c⟩
  have lp : ∃ N, ∀ k, N ≤ k → isLap (slot A) V → (wrd lf k s A V.dropLast.dropLast).isSome = true := by
    by_cases c : isLap (slot A) V
    · have p := List.length_pos_iff.mpr c.1
      rw [List.length_dropLast,List.length_dropLast] at p
      obtain ⟨N,h⟩ := left (V.length-1-1) (by omega)
      have e : V.dropLast.dropLast = V.take (V.length-1-1) := by
        rw [List.dropLast_eq_take,List.length_dropLast,List.dropLast_eq_take,List.take_take]
        congr 1; omega
      rw [← e] at h
      exact ⟨N,fun k l _ => h k l⟩
    · exact ⟨0,fun k _ d => absurd d c⟩
  have lt : ∃ N, ∀ k, N ≤ k → ∀ i < V.length, (wrd lf k s A (V.take i)).isSome = true := all_up _ left
  have rt : ∃ N, ∀ k, N ≤ k → ∀ i < V.length, 0 < i → (wrd lf k s (A ++ V.take i) (V.drop i)).isSome = true := by
    refine all_up _ fun i l => ?_
    by_cases c : 0 < i
    · obtain ⟨N,h⟩ := right i l c; exact ⟨N,fun k l _ => h k l⟩
    · exact ⟨0,fun k _ d => absurd d c⟩
  obtain ⟨N0,h0⟩ := one 0
  obtain ⟨N1,h1⟩ := one 1
  obtain ⟨N2,h2⟩ := cp
  obtain ⟨N3,h3⟩ := lp
  obtain ⟨N4,h4⟩ := lt
  obtain ⟨N5,h5⟩ := rt
  refine upW ⟨N0+N1+N2+N3+N4+N5+1,?_⟩
  rw [wrd_step,stepW]
  split
  · rfl
  · exact orA_done (h0 _ (by omega)) (orA_done (h1 _ (by omega))
      (orA_done (ifA_done fun c => biA_done (h2 _ (by omega) c) fun _ => rfl)
      (orA_done (ifA_done fun c => biA_done (h3 _ (by omega) c) fun _ => rfl)
      (orA_done rfl (orA_done (anyA_done fun i l => ifA_done fun c => biA_done (h4 _ (by omega) i l) fun _ => biA_done (h5 _ (by omega) i l c) fun _ => rfl)
      (orA_done (anyA_done fun i l => biA_done (h4 _ (by omega) i l) fun _ => ifA_done fun _ => rfl)
        (anyA_done fun i l => biA_done (h4 _ (by omega) i l) fun _ => rfl)))))))

/-- **Both searches end if the tape has a rank**; the measure is that of the test for `OrdE`: the call height, then the number of rows. -/
theorem both_done : ∀ (a : O) (n : ℕ),
    (∀ (U T : Pat), Sits U T → Valid (stem++T) → Stable (stem++T) → ∀ h : Acc (StepR rawStep) (stem++T), tall h = a → U.length = n → DoneB lf U) ∧
    ∀ (s : ℕ) (A V T : Pat), 0 < A.length → Pre (A++V) → Sits (A++V) T → Valid (stem++T) → Stable (stem++T) →
      ∀ h : Acc (StepR rawStep) (stem++T), tall h = a → (A++V).length = n → DoneW lf s A V := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro n
  induction n using Nat.strong_induction_on with
  | h n ihn =>
  have words : ∀ (m s : ℕ) (A V T : Pat), V.length = m → 0 < A.length → Pre (A++V) → Sits (A++V) T → Valid (stem++T) → Stable (stem++T) →
      ∀ h : Acc (StepR rawStep) (stem++T), tall h = a → (A++V).length = n → DoneW lf s A V := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
    rintro st A V T rfl l p s vT sT h rfl rfl
    refine word_done (fun q c => ?_) (fun i il => ?_) (fun i il i0 => ?_)
    · refine (ihn _ ?_).1 _ T (.under (p:=q) (pre_left p) ?_) vT sT h rfl rfl
      · rw [List.length_append]; simp only [unlayer,List.length_map]; omega
      · have e : layer q A (unlayer q A.length V) = A ++ V := by rw [layer,← c]
        rwa [e]
    · have e : A ++ V = (A ++ V.take i) ++ V.drop i := by rw [List.append_assoc,List.take_append_drop]
      rw [e] at p s
      obtain ⟨T',s',v',t',h',lt⟩ := sits_left s (by rw [← List.length_pos_iff,List.length_drop]; omega) vT sT h
      exact (iha _ lt _).2 _ _ _ T' l (pre_left p) s' v' t' h' rfl rfl
    · have e : (A ++ V.take i) ++ V.drop i = A ++ V := by rw [List.append_assoc,List.take_append_drop]
      exact ihm _ (by rw [List.length_drop]; omega) _ _ _ T rfl (by rw [List.length_append]; omega) (e ▸ p) (e ▸ s) vT sT h rfl (by rw [e])
  refine ⟨?_,fun s A V T => words _ s A V T rfl⟩
  rintro U T s vT sT h rfl rfl
  by_cases p : Pre U
  swap
  · exact upB ⟨1,by rw [blk_step,stepB,if_neg (fun h => p (preB_iff.mp h))]; rfl⟩
  have left : ∃ N, ∀ k, N ≤ k → ∀ i < U.length, (blk lf k (U.take i)).isSome = true := by
    refine all_up _ fun i l => ?_
    have e : U.take i ++ U.drop i = U := List.take_append_drop ..
    obtain ⟨T',s',v',t',h',lt⟩ := sits_left (e.symm ▸ s) (by rw [← List.length_pos_iff,List.length_drop]; omega) vT sT h
    exact (iha _ lt _).1 _ T' s' v' t' h' rfl rfl
  have right : ∃ N, ∀ k, N ≤ k → ∀ i < U.length, 0 < i → (wrd lf k (slot (U.take i)) (U.take i) (U.drop i)).isSome = true := by
    refine all_up _ fun i l => ?_
    by_cases c : 0 < i
    swap
    · exact ⟨0,fun k _ d => absurd d c⟩
    have e : U.take i ++ U.drop i = U := List.take_append_drop ..
    obtain ⟨N,h1⟩ := words _ (slot (U.take i)) (U.take i) (U.drop i) T rfl (by rw [List.length_take]; omega) (e.symm ▸ p) (e.symm ▸ s) vT sT h rfl (by rw [e])
    exact ⟨N,fun k l _ => h1 k l⟩
  have five : ∃ N, ∀ k, N ≤ k → (fiveA (blk lf k) U).isSome = true := by
    unfold fiveA
    cases e : next5 U with
    | none => exact ⟨0,fun _ _ => rfl⟩
    | some W =>
      obtain ⟨T',s',f⟩ := s.five p.linked p.valid (next5_iff.mp e)
      have g : rawStep (stem++T) 0 = some (stem++T') := by simp [rawStep,f.1,f.2]
      obtain ⟨k,l⟩ := tall_child h g (.refl _)
      exact (iha _ l _).1 _ _ s' (raw_call_valid vT g) (raw_stable vT sT ⟨0,g⟩) k rfl rfl
  obtain ⟨N,h1⟩ := left
  obtain ⟨M,h2⟩ := right
  obtain ⟨K,h3⟩ := five
  refine upB ⟨N+M+K+1,?_⟩
  rw [blk_step,stepB,if_pos (preB_iff.mpr p)]
  split
  · rfl
  · exact orA_done (anyA_done fun i l => ifA_done fun c => biA_done (h2 _ (by omega) i l c) fun _ => biA_done (h1 _ (by omega) i l) fun _ => ifA_done fun _ => rfl)
      (orA_done (h3 _ (by omega)) (orA_done (ifA_done fun c => by rw [List.dropLast_eq_take]; exact h1 _ (by omega) _ (by have := c.1; omega))
        (anyA_done fun i l => biA_done (h1 _ (by omega) i l) fun _ => ifA_done fun _ => rfl)))

/-- **The search for a block ends if the tape over it has a rank.** -/
theorem blk_halts (r : Ranked (stem++U)) : DoneB lf U := by
  by_cases p : Pre U
  · exact (both_done _ _).1 U U (.refl _) p.valid p.stable ((ranked_iff_acc p.valid).mp r) rfl rfl
  · exact upB ⟨1,by rw [blk_step,stepB,if_neg (fun h => p (preB_iff.mp h))]; rfl⟩

/-! ## The test for the class -/
open Back (askP askP_mono askP_eq askP_halts)

def leafP (lf : Pat → Bool) (k : ℕ) (P : Pat) : Ans3 :=
  if Tool.leafKR Tool.reader P = true then some true else if P = stem ++ P.drop 3 then (blk lf k (P.drop 3)).map Option.isSome else some false
/-- **The test for `OrdG`**, with a budget. -/
def inG : ℕ → Pat → Ans3 := askP (leafP Wide.blkAQ)
theorem leafP_grow (k : ℕ) (P : Pat) : Grow (leafP lf k P) (leafP lf (k+1) P) := by
  unfold leafP
  split
  · exact fun _ h => h
  split
  · intro q h
    obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [(tst_succ k).1 _ _ e]; rfl
  · exact fun _ h => h
noncomputable def leafX (P : Pat) : Bool := @decide (Tool.leafKR Tool.reader P = true ∨ ∃ U, P = stem++U ∧ BlkG U) (Classical.propDecidable _)
theorem leafX_iff : leafX P = true ↔ Tool.leafKR Tool.reader P = true ∨ ∃ U, P = stem++U ∧ BlkG U := @decide_eq_true_iff _ (Classical.propDecidable _)
theorem clsX_iff : Cls leafX P ↔ OrdG P := cls_joint fun P v => by
  rw [leafX_iff,Tool.leafKR_eq,leafK_iff v]
  simp only [or_assoc]
theorem leafP_right (k : ℕ) (P : Pat) (b : Bool) (h : leafP Wide.blkAQ k P = some b) : leafX P = b := by
  unfold leafP at h
  split at h
  next c => cases h; exact leafX_iff.mpr (.inl c)
  next c =>
  split at h
  next e =>
    obtain ⟨a,e1,rfl⟩ := Option.map_eq_some_iff.mp h
    cases a with
    | some W => exact leafX_iff.mpr (.inr ⟨_,e,_,(yes_right (fun _ => Wide.blkA_iff) k).1 e1⟩)
    | none =>
      refine Bool.eq_false_iff.mpr fun q => ?_
      rcases leafX_iff.mp q with q|⟨U,rfl,V,b⟩
      · exact c q
      · exact no_right (fun _ => Wide.blkA_iff) b k e1
  next e =>
    cases h
    refine Bool.eq_false_iff.mpr fun q => ?_
    rcases leafX_iff.mp q with q|⟨U,rfl,q⟩
    · exact c q
    · exact e rfl
/-- **A yes is right**, on every tape. -/
theorem inG_yes (h : inG k P = some true) : OrdG P := clsX_iff.mp (askB_in k (askP_eq leafP_right k P _ h))
/-- **A no is right**, on every tape. -/
theorem inG_no (h : inG k P = some false) : ¬ OrdG P := fun c => askB_cls (clsX_iff.mpr c) k (askP_eq leafP_right k P _ h)
/-- **The test ends on every valid tape with a rank.** -/
theorem inG_halts (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (inG k P).isSome = true := by
  refine askP_halts leafP_grow (fun P _ r => ?_) v r
  by_cases c : Tool.leafKR Tool.reader P = true
  · exact ⟨0,fun k _ => by unfold leafP; rw [if_pos c]; rfl⟩
  by_cases e : P = stem ++ P.drop 3
  · obtain ⟨N,h⟩ := blk_halts (lf:=Wide.blkAQ) (U:=P.drop 3) (e ▸ r)
    exact ⟨N,fun k l => by unfold leafP; rw [if_neg c,if_pos e,Option.isSome_map]; exact h k l⟩
  · exact ⟨0,fun k _ => by unfold leafP; rw [if_neg c,if_neg e]; rfl⟩

/-- The test with parts that do not sort. -/
def inGT : ℕ → Pat → Ans3 := askP (leafP OrdETest.lfT)
theorem inGT_eq : inGT = inG := by unfold inGT inG; rw [OrdETest.lfT_eq]
theorem yesG (h : inGT k P = some true) : OrdG P := inG_yes (inGT_eq ▸ h)
theorem noG (h : inGT k P = some false) : ¬ OrdG P := inG_no (inGT_eq ▸ h)

end Tail
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.yes_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.no_right
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.blk_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.inG_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.inG_no
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.inG_halts
