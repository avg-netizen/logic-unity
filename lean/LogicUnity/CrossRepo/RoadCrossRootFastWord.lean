import LogicUnity.CrossRepo.RoadCrossRootFastPure
import LogicUnity.CrossRepo.RoadCrossRootUniqRead

/-!
# CROSS-ROOT: the readers of a word do not depend on their fuel

`wordT_fuel`: for more fuel than rows the answer is `wordV`. `ASpec`, `TSpec`: a list that holds the answers of `rdA`, `rdT` for all
depths and all numbers of rows at once.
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
variable {U X P Q S R : Pat} {D E : Desc} {i j k m n a K : ℕ} {G : Pat → Option Desc} {c : Cnf} {e : Wd} {cs : List SCand}

/-! ## Congruence -/

theorem orE {ι : Type} {a a' b b' : Option ι} (h : a = a') (k : b = b') : (a.orElse fun _ => b) = a'.orElse fun _ => b' := by rw [h,k]
theorem biE {ι κ : Type} {a a' : Option ι} {f f' : ι → Option κ} (h : a = a') (k : ∀ x, f x = f' x) : a.bind f = a'.bind f' := by
  rw [h]; exact Option.bind_congr fun x _ => k x
theorem maE {ι κ : Type} {a a' : Option ι} (f : ι → κ) (h : a = a') : a.map f = a'.map f := by rw [h]
theorem fiE {ι κ : Type} (l : List ι) {f f' : ι → Option κ} (k : ∀ x ∈ l, f x = f' x) : l.findSome? f = l.findSome? f' := findSome_congr l k
theorem ifE {ι : Type} {p : Prop} [Decidable p] {a a' b : ι} (h : p → a = a') : (if p then a else b) = if p then a' else b := by
  split
  · exact h ‹_›
  · rfl
theorem neE {ι : Type} {p : Prop} [Decidable p] {a a' b : ι} (h : ¬ p → a = a') : (if p then b else a) = if p then b else a' := by
  split
  · rfl
  · exact h ‹_›

abbrev RecS := Option Pat → ℕ → Pat → Option Cnf
abbrev RecK := Option Pat → SKey → ℕ → Pat → Option Cnf
abbrev RecB := Bool → Option Pat → SKey → ℕ → Pat → Option Cnf

theorem readSp_congr {r r' : RecS} : ∀ (l : List ℕ) (h : Option Pat) (j : ℕ) (R : Pat),
    (∀ h j S, S.length ≤ R.length → r h j S = r' h j S) → readSp r l h j R = readSp r' l h j R
  | [], _, _, _, _ => rfl
  | [s], h, j, R, H => by rw [readSp,readSp]; exact ifE fun _ => H _ _ _ le_rfl
  | s::s'::t, h, j, R, H => by
    rw [readSp,readSp]
    exact ifE fun _ => fiE _ fun u _ => biE (H _ _ _ (by simp)) fun x => maE _
      (readSp_congr (s'::t) _ _ _ fun h j S l => H h j S (l.trans (by simp)))

theorem rdA_congr {r r' : RecK} : ∀ (f d : ℕ) (o : Option Bool) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ),
    (∀ h k j S', S'.length ≤ S.length → r h k j S' = r' h k j S') → rdA r cs D f d o h k j S a = rdA r' cs D f d o h k j S a
  | 0, _, _, _, _, _, _, _, _ => rfl
  | f+1, d, o, h, k, j, S, a, H => by
    rw [rdA,rdA]
    refine orE (ifE fun _ => fiE _ fun u _ => biE (H _ _ _ _ (by simp)) fun x => maE _ (H _ _ _ _ (by simp))) (orE
      (fiE _ fun m _ => fiE _ fun u _ => biE (rdA_congr f _ _ _ _ _ _ _ fun h k j S' l => H h k j S' (l.trans (by simp)))
        fun x => maE _ (H _ _ _ _ (by simp))) (orE (neE fun _ => fiE _ fun m _ => fiE _ fun u _ => biE (H _ _ _ _ (by simp))
          fun x => maE _ (rdA_congr f _ _ _ _ _ _ _ fun h k j S' l => H h k j S' (l.trans (by simp)))) ?_))
    exact ifE fun _ => biE rfl fun d' => fiE _ fun x _ => biE (rdA_congr f _ _ _ _ _ _ _ fun h k j S' l => H h k j S' (l.trans (by simp))) fun _ => rfl

theorem rdT_congr {r r' : RecK} : ∀ (f d z : ℕ) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ),
    (∀ h k j S', S'.length ≤ S.length → r h k j S' = r' h k j S') → rdT r cs D f d z h k j S a = rdT r' cs D f d z h k j S a
  | 0, _, _, _, _, _, _, _, _ => rfl
  | f+1, d, z, h, k, j, S, a, H => by
    rw [rdT,rdT]
    refine orE (fiE _ fun m _ => fiE _ fun u _ => biE (rdT_congr f _ _ _ _ _ _ _ fun h k j S' l => H h k j S' (l.trans (by simp)))
        fun x => maE _ (H _ _ _ _ (by simp))) (orE ?_ ?_)
    · exact ifE fun _ => fiE _ fun x _ => biE (orE (ifE fun _ => rdA_congr _ _ _ _ _ _ _ _ fun h k j S' l => H h k j S' (l.trans (by simp)))
        (rdT_congr f _ _ _ _ _ _ _ fun h k j S' l => H h k j S' (l.trans (by simp)))) fun _ => rfl
    · exact fiE _ fun q _ => ifE fun _ => fiE _ fun x _ => biE (rdT_congr f _ _ _ _ _ _ _ fun h k j S' l => H h k j S' (l.trans (by simp))) fun _ => rfl

/-- `shutT` asks only for shorter words. -/
theorem shutT_congr {r r' : RecB} {b : Bool} {h : Option Pat} {k : SKey}
    (H : ∀ b h k j S', S'.length < S.length ∨ S' = [] → r b h k j S' = r' b h k j S') :
    shutT n r cs D b h k j S = shutT n r' cs D b h k j S := by
  have dl : S.dropLast.length < S.length ∨ S.dropLast = [] := by
    rcases S.eq_nil_or_concat with e|⟨T,x,e⟩
    · right; rw [e]; rfl
    · left; rw [e]; simp
  have sub : ∀ {A : Pat}, A.length ≤ S.dropLast.length → A.length < S.length ∨ A = [] := fun {A} l => by
    rcases dl with h|h
    · left; omega
    · right; rw [h] at l; exact List.length_eq_zero_iff.mp (Nat.le_zero.mp l)
  have tk : ∀ {m : ℕ}, m ∈ List.range S.length → (S.take m).length < S.length := fun {m} hm => by
    rw [take_len hm]; exact List.mem_range.mp hm
  have w1 : S.dropLast.dropLast.length ≤ S.dropLast.length := by simp
  have w2 : S.dropLast.dropLast.dropLast.length ≤ S.dropLast.length := by simp; omega
  unfold shutT
  refine fiE _ fun x _ => neE fun _ => ?_
  dsimp only
  refine orE (ifE fun _ => biE (H _ _ _ _ _ dl) fun _ => rfl) (orE (ifE fun _ => orE (ifE fun _ => biE (H _ _ _ _ _ (sub w1)) fun _ => rfl)
    (fiE _ fun q _ => ifE fun _ => fiE _ fun t _ => biE (H _ _ _ _ _ (sub (by simp only [List.length_take]; omega))) fun _ =>
      biE (H _ _ _ _ _ (sub (by simp only [List.length_drop]; omega))) fun _ => rfl)) (orE ?_ (orE ?_ (orE ?_ ?_))))
  · exact fiE _ fun m hm => ifE fun _ => biE rfl fun _ => neE fun _ => biE (H _ _ _ _ _ (.inl (tk hm))) fun _ => rfl
  · exact fiE _ fun q _ => ifE fun _ => fiE _ fun p _ => ifE fun _ => fiE _ fun t _ => fiE _ fun u _ =>
      biE (H _ _ _ _ _ (sub (by simp only [List.length_take]; omega))) fun _ => biE (H _ _ _ _ _ (sub (by simp only [List.length_take,List.length_drop]; omega))) fun _ =>
        biE (H _ _ _ _ _ (sub (by simp only [List.length_drop]; omega))) fun _ => rfl
  · exact fiE _ fun q hq => ifE fun _ => biE (readSp_congr _ _ _ _ fun h j S' l => H _ _ _ _ _ (.inl (lt_of_le_of_lt l (tk hq)))) fun _ => rfl
  · exact fiE _ fun q hq => ifE fun _ => fiE _ fun d _ => fiE _ fun z _ =>
      biE (rdT_congr _ _ _ _ _ _ _ _ fun h k j S' l => H _ _ _ _ _ (.inl (lt_of_le_of_lt l (tk hq)))) fun _ => rfl

/-! ## Words -/

/-- The steps have rows. -/
def FullS (cs : List SCand) : Prop := ∀ x ∈ cs, ∀ j, x.step j ≠ []

theorem full_of (hc : ∀ x ∈ cs, StepOK n x) : FullS cs := fun x hx j h => by
  obtain ⟨s,_,e,_⟩ := hc x hx
  have := s.pos j
  rw [e,h] at this
  exact Nat.lt_irrefl _ this

theorem shutT_nil {r : RecB} {b : Bool} {h : Option Pat} {k : SKey} : shutT n r cs D b h k j [] = none := by
  rw [shutT,List.findSome?_eq_none_iff]
  intro x _
  split
  · rfl
  · simp

theorem wordT_nil (hc : FullS cs) : ∀ (f : ℕ) (b : Bool) (h : Option Pat) (k : SKey) (j : ℕ), wordT n G cs D f b h k j [] = none
  | 0, _, _, _, _ => rfl
  | f+1, b, h, k, j => by
    rw [wordT,shutT_nil]
    have : cs.findSome? (fun x => if b = true ∧ sameS k x.key = false then none else atomT n G D h k x j []) = none := by
      rw [List.findSome?_eq_none_iff]
      intro x hx
      split
      · rfl
      unfold atomT
      rw [if_neg (Ne.symm (hc x hx j))]
      dsimp only
      rw [if_neg]
      intro e
      have := congrArg List.length e
      rw [Product.placed,List.length_append,List.length_nil] at this
      exact hc x hx j (List.length_eq_zero_iff.mp (by omega))
    rw [this]; rfl

/-- The answer with enough fuel. -/
def wordV (n : ℕ) (G : Pat → Option Desc) (cs : List SCand) (D : Desc) (b : Bool) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) : Option Cnf :=
  wordT n G cs D (S.length+1) b h k j S

theorem wordT_same (hc : FullS cs) : ∀ (N f f' : ℕ) (b : Bool) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat), S.length < N → S.length < f →
    S.length < f' → wordT n G cs D f b h k j S = wordT n G cs D f' b h k j S
  | 0, _, _, _, _, _, _, _, l, _, _ => absurd l (Nat.not_lt_zero _)
  | _+1, 0, _, _, _, _, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | _+1, _+1, 0, _, _, _, _, _, _, _, l => absurd l (Nat.not_lt_zero _)
  | N+1, f+1, f'+1, b, h, k, j, S, l, l1, l2 => by
    have H : ∀ b h k j S', S'.length < S.length ∨ S' = [] → wordT n G cs D f b h k j S' = wordT n G cs D f' b h k j S' := by
      intro b h k j S' q
      rcases q with q|rfl
      · exact wordT_same hc N f f' b h k j S' (by omega) (by omega) (by omega)
      · rw [wordT_nil hc,wordT_nil hc]
    rw [wordT,wordT]
    refine orE rfl (orE (shutT_congr H) (fiE _ fun m hm => fiE _ fun t _ => ?_))
    rcases Nat.eq_zero_or_pos m with rfl|p
    · rw [List.take_zero,wordT_nil hc,wordT_nil hc]; rfl
    · have := List.mem_range.mp hm
      exact biE (H _ _ _ _ _ (.inl (by rw [take_len hm]; exact this))) fun _ => maE _ (H _ _ _ _ _ (.inl (by rw [List.length_drop]; omega)))

theorem wordT_fuel (hc : FullS cs) {f : ℕ} {b : Bool} {h : Option Pat} {k : SKey} (l : S.length < f) :
    wordT n G cs D f b h k j S = wordV n G cs D b h k j S := wordT_same hc _ _ _ _ _ _ _ _ (Nat.lt_succ_self _) l (Nat.lt_succ_self _)

theorem wordV_nil (hc : FullS cs) {b : Bool} {h : Option Pat} {k : SKey} : wordV n G cs D b h k j [] = none := wordT_nil hc _ _ _ _ _

/-- One level, over itself. -/
theorem wordV_eq (hc : FullS cs) {b : Bool} {h : Option Pat} {k : SKey} : wordV n G cs D b h k j S =
    (cs.findSome? fun x => if b = true ∧ sameS k x.key = false then none else atomT n G D h k x j S).orElse fun _ =>
    (shutT n (wordV n G cs D) cs D b h k j S).orElse fun _ =>
    (List.range S.length).findSome? fun m => if m = 0 then none else (splits h).findSome? fun t =>
      (wordV n G cs D false t.1 k j (S.take m)).bind fun a =>
        (wordV n G cs D b t.2 k (j+m) (S.drop m)).map fun b => cnfAdd a b := by
  have H : ∀ b h k j S', S'.length < S.length ∨ S' = [] → wordT n G cs D S.length b h k j S' = wordV n G cs D b h k j S' := by
    intro b h k j S' q
    rcases q with q|rfl
    · exact wordT_fuel hc q
    · rw [wordT_nil hc,wordV_nil hc]
  rw [wordV,wordT]
  refine orE rfl (orE (shutT_congr H) (fiE _ fun m hm => ?_))
  by_cases z : m = 0
  · rw [if_pos z,List.findSome?_eq_none_iff]
    intro t _
    rw [z,List.take_zero,wordT_nil hc]; rfl
  · rw [if_neg z]
    have := List.mem_range.mp hm
    exact fiE _ fun t _ => biE (H _ _ _ _ _ (.inl (by rw [take_len hm]; exact this))) fun _ =>
      maE _ (H _ _ _ _ _ (.inl (by rw [List.length_drop]; omega)))

/-- A word begins with a step at its slot. -/
theorem wordV_head (tg : TreesT n G) (hc : ∀ x ∈ cs, StepOK n x) (hj : 4 < j) {b : Bool} {h : Option Pat} {k : SKey}
    (q : S.head? ≠ some (stub j)) : wordV n G cs D b h k j S = none := by
  cases e : wordV n G cs D b h k j S with
  | none => rfl
  | some c =>
    obtain ⟨w,_,d,i,_⟩ := wordT_tree tg hc _ _ _ _ _ _ e
    obtain ⟨r,d'⟩ := Wd.rd_of_inc i
    obtain ⟨R,z⟩ := w.norm.den_head r hj
    rw [d',d] at z
    rw [z] at q
    exact absurd rfl q

/-! ## Lists of answers -/

section Lists
variable {κ κ' ι : Type} [DecidableEq κ] [DecidableEq κ']

/-- The list holds the answers of `g`. -/
def Holds (l : List (κ × Cnf)) (g : κ → Option Cnf) : Prop := ∀ i, at? l i = g i

theorem at_cons (x : κ × Cnf) (l : List (κ × Cnf)) (i : κ) : at? (x::l) i = if x.1 = i then some x.2 else at? l i := by
  unfold at?
  by_cases h : x.1 = i
  · rw [if_pos h,List.find?_cons_of_pos (by simpa using h)]; rfl
  · rw [if_neg h,List.find?_cons_of_neg (by simpa using h)]
theorem holds_nil : Holds ([] : List (κ × Cnf)) fun _ => none := fun _ => rfl
theorem at_append (l l' : List (κ × Cnf)) (i : κ) : at? (l++l') i = (at? l i).orElse fun _ => at? l' i := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.cons_append,at_cons,at_cons]
    split
    · rfl
    · exact ih
theorem Holds.append {l l' : List (κ × Cnf)} {g g' : κ → Option Cnf} (h : Holds l g) (h' : Holds l' g') :
    Holds (l++l') fun i => (g i).orElse fun _ => g' i := fun i => by rw [at_append,h i,h' i]
theorem Holds.cast {l : List (κ × Cnf)} {g g' : κ → Option Cnf} (h : Holds l g) (e : ∀ i, g i = g' i) : Holds l g' := fun i => (h i).trans (e i)
theorem at_filter (l : List (κ × Cnf)) (y i : κ) (h : y ≠ i) : at? (l.filter fun x => decide (x.1 ≠ y)) i = at? l i := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons,at_cons]
    split
    · rw [at_cons,ih]
    next q =>
      have : x.1 = y := by simpa using q
      rw [ih,if_neg (by rw [this]; exact h)]
theorem Holds.heads {l : List (κ × Cnf)} {g : κ → Option Cnf} (h : Holds l g) : Holds (heads l) g := fun i => by
  rw [← h i]
  clear h
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [Gen.heads,at_cons,at_cons]
    split
    · rfl
    next q => rw [at_filter _ _ _ q,ih]
/-- No place occurs twice. -/
def Single (l : List (κ × Cnf)) : Prop := (l.map Prod.fst).Nodup
theorem single_heads (l : List (κ × Cnf)) : Single (heads l) := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rw [heads,Single,List.map_cons,List.nodup_cons]
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      have := (List.mem_filter.mp hy).2
      simp only [decide_eq_true_eq] at this
      exact this e
    · exact ih.sublist ((List.filter_sublist).map _)
theorem Holds.map {l : List (κ × Cnf)} {g : κ → Option Cnf} (h : Holds l g) (f : Cnf → Cnf) :
    Holds (l.map fun x => (x.1,f x.2)) fun i => (g i).map f := fun i => by
  dsimp only
  rw [← h i]
  clear h
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,at_cons,at_cons]
    split
    · rfl
    · exact ih
theorem at_none {l : List (κ × Cnf)} {i : κ} (h : i ∉ l.map Prod.fst) : at? l i = none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,List.mem_cons,not_or] at h
    rw [at_cons,if_neg (fun e => h.1 e.symm),ih h.2]
/-- Move the places and change the values. -/
theorem Single.sel {l : List (κ × Cnf)} (s : Single l) (φ : κ → κ') (inj : Function.Injective φ) (f : κ → Cnf → Option Cnf) :
    (∀ i, at? (l.filterMap fun x => (f x.1 x.2).map fun c => (φ x.1,c)) (φ i) = (at? l i).bind (f i)) ∧
      ∀ i', (∀ i, φ i ≠ i') → at? (l.filterMap fun x => (f x.1 x.2).map fun c => (φ x.1,c)) i' = none := by
  induction l with
  | nil => exact ⟨fun _ => rfl,fun _ _ => rfl⟩
  | cons x l ih =>
    rw [Single,List.map_cons,List.nodup_cons] at s
    obtain ⟨a,b⟩ := ih s.2
    rw [List.filterMap_cons]
    refine ⟨fun i => ?_,fun i' h => ?_⟩
    · rw [at_cons]
      cases q : f x.1 x.2 with
      | none =>
        rw [Option.map_none]
        dsimp only
        rw [a]
        split
        next e => rw [← e,at_none s.1,Option.bind_none,Option.bind_some,q]
        next => rfl
      | some c =>
        rw [Option.map_some]
        dsimp only
        rw [at_cons,a]
        by_cases e : x.1 = i
        · rw [if_pos (by rw [e]),if_pos e,Option.bind_some,← e,q]
        · rw [if_neg (fun h => e (inj h)),if_neg e]
    · cases q : f x.1 x.2 with
      | none => rw [Option.map_none]; exact b i' h
      | some c =>
        rw [Option.map_some]
        dsimp only
        rw [at_cons,if_neg (h _)]; exact b i' h
end Lists

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
