import LogicUnity.CrossRepo.RoadCrossRootWalkImage

/-!
# CROSS-ROOT: the parser of the word is complete

* `Tail J j rest`: what may follow a subword — nothing, the first row of a step, or closing
  rows with pointers at most `J` and then one of these.
* `best_none`, `best_some`: the choice of the index letter. After a step alone no image
  matches (`letter_none`); after an index step no longer image matches (`letter_long`).
* `Run`, `Good`: the items the parser has pushed after reading the segment of a word cover
  that segment; `good_den`: for every word whose letters are visible.
* **`parse_complete`**: on the segment of a word the parser returns a word with the same
  segment.
* `AllWB b`, **`parsed_of_class : AllWB b P → ParsedW b P`**,
  **`allWP_class_law : LimitLawOnC (AllWB b) (allWP b)`**: the clause on the parser is a law
  on the syntactic class — closing rows over words whose step sources and index letters have
  codes below `b`, over a recognized Mixed base.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc

abbrev Wd := SegE (Option Src)

variable {b j J : ℕ} {L : ℕ → Pat} {rows rest : Pat}

/-- The step begins with its stub. -/
def Head (S : ℕ → Pat) : Prop := ∀ j, ∃ R, S j = stub j :: R

/-! ## What may follow a subword -/

inductive Tail (J : ℕ) : ℕ → Pat → Prop
  | nil (j : ℕ) : Tail J j []
  | stub (j : ℕ) (t : Pat) : Tail J j (stub j :: t)
  | cap (j j₀ : ℕ) (t : Pat) : j₀ ≤ J → 4 ≤ j₀ → Tail J (j+1) t → Tail J j (nodeRow j₀ j :: t)

theorem Tail.mono {J' : ℕ} (l : J ≤ J') : ∀ {j : ℕ} {t : Pat}, Tail J j t → Tail J' j t
  | _,_,.nil j => .nil j
  | _,_,.stub j t => .stub j t
  | _,_,.cap j j₀ t a c h => .cap j j₀ t (a.trans l) c (h.mono l)

theorem node_six {j₀ k : ℕ} (h : 4 ≤ j₀) : nodeRow j₀ k = ([0,1,2,j₀,k,k+1],3) := by
  rw [nodeRow,if_neg (by omega)]

/-! ## The choice of the index letter -/

/-- One step of the fold in `bestLetter`. -/
def letterStep (j : ℕ) (L : ℕ → Pat) (rows : Pat) (acc : Option Src) (c : ℕ) : Option Src :=
  if (Src.ofNat c c).lv4.isSome && decide (Product.placed L (LX (Src.ofNat c c)) j <+: rows) &&
      (acc.map fun t : Src => decide ((LX t).length < (LX (Src.ofNat c c)).length)).getD true
  then some (Src.ofNat c c) else acc

theorem bestLetter_succ (b j : ℕ) (L : ℕ → Pat) (rows : Pat) :
    bestLetter (b+1) j L rows = letterStep j L rows (bestLetter b j L rows) b := by
  unfold bestLetter
  rw [List.range_succ,List.foldl_append]
  rfl

/-- The candidate with code `c` matches. -/
def Cand (j : ℕ) (L : ℕ → Pat) (rows : Pat) (s : Src) : Prop :=
  s.lv4.isSome = true ∧ Product.placed L (LX s) j <+: rows

theorem best_spec (j : ℕ) (L : ℕ → Pat) (rows : Pat) : ∀ b,
    (bestLetter b j L rows = none → ∀ c, c < b → ¬ Cand j L rows (Src.ofNat c c)) ∧
    (∀ s, bestLetter b j L rows = some s → Cand j L rows s ∧
      ∀ c, c < b → Cand j L rows (Src.ofNat c c) → (LX (Src.ofNat c c)).length ≤ (LX s).length)
  | 0 => ⟨fun _ c h => by omega,fun s h => by simp [bestLetter] at h⟩
  | b+1 => by
    obtain ⟨n,sm⟩ := best_spec j L rows b
    rw [bestLetter_succ]
    by_cases cd : Cand j L rows (Src.ofNat b b)
    · cases e : bestLetter b j L rows with
      | none =>
        have v : letterStep j L rows none b = some (Src.ofNat b b) := by
          simp [letterStep,cd.1,cd.2]
        rw [v]
        refine ⟨fun h => (by cases h),fun s h => ?_⟩
        obtain rfl := Option.some.inj h
        refine ⟨cd,fun c hc k => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with x|rfl
        · exact (n e c x k).elim
        · exact le_rfl
      | some t =>
        obtain ⟨ct,mx⟩ := sm t e
        by_cases lt : (LX t).length < (LX (Src.ofNat b b)).length
        · have v : letterStep j L rows (some t) b = some (Src.ofNat b b) := by
            simp [letterStep,cd.1,cd.2,lt]
          rw [v]
          refine ⟨fun h => (by cases h),fun s h => ?_⟩
          obtain rfl := Option.some.inj h
          refine ⟨cd,fun c hc k => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with x|rfl
          · exact (mx c x k).trans lt.le
          · exact le_rfl
        · have v : letterStep j L rows (some t) b = some t := by
            simp [letterStep,lt]
          rw [v]
          refine ⟨fun h => (by cases h),fun s h => ?_⟩
          obtain rfl := Option.some.inj h
          refine ⟨ct,fun c hc k => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with x|rfl
          · exact mx c x k
          · omega
    · have v : ∀ acc, letterStep j L rows acc b = acc := by
        intro acc
        unfold letterStep
        have f : ((Src.ofNat b b).lv4.isSome &&
            decide (Product.placed L (LX (Src.ofNat b b)) j <+: rows)) = false := by
          by_contra h
          rw [Bool.not_eq_false,Bool.and_eq_true,decide_eq_true_eq] at h
          exact cd h
        rw [f]
        simp
      rw [v]
      refine ⟨fun h c hc => ?_,fun s h => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with x|rfl
        · exact n h c x
        · exact cd
      · obtain ⟨cs,mx⟩ := sm s h
        refine ⟨cs,fun c hc k => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with x|rfl
        · exact mx c x k
        · exact (cd k).elim

/-! ## Images under the relabeling of an index step -/

/-- The image of the letter `s`, as it stands after the step at slot `j`. -/
def relI (L : ℕ → Pat) (j : ℕ) (s : Src) : Pat := relabel (j-3) (j-4+(L j).length) (LX s)

theorem placed_eq (L : ℕ → Pat) (j : ℕ) (s : Src) :
    Product.placed L (LX s) j = L j ++ relI L j s := rfl

theorem relI_length (L : ℕ → Pat) (j : ℕ) (s : Src) : (relI L j s).length = (LX s).length := by
  simp [relI,relabel]

theorem LX_rows (s : Src) : ∃ R, LX s = nodeRow 3 4 :: R ∧ AllPtr 4 R := image_rows _

theorem LX_two (s : Src) : ∃ R, LX s = nodeRow 3 4 :: ([3,4,5,6],1) :: R := by
  obtain ⟨R,e⟩ := image_factor (ltr s)
  exact ⟨_,by rw [LX,← e]; rfl⟩

variable (hL : Head L) (hj : 4 ≤ j)
include hL hj

theorem piv_pos : 0 < j - 3 ∧ 0 < j - 4 + (L j).length := by
  obtain ⟨R,e⟩ := hL j
  rw [e]
  simp
  omega

/-- After a step alone, no image matches. -/
theorem letter_none (s : Src) (ht : Tail J (j + (L j).length) rest) :
    ¬ Product.placed L (LX s) j <+: L j ++ rest := by
  intro pre
  obtain ⟨pp,pd⟩ := piv_pos hL hj
  rw [placed_eq] at pre
  have p2 := (List.prefix_append_right_inj _).mp pre
  obtain ⟨R,e⟩ := LX_two s
  rw [relI,e,relabel,List.map_cons,List.map_cons] at p2
  cases ht with
  | nil => exact absurd p2.length_le (by simp)
  | stub _ t =>
    have h := (List.cons_prefix_cons.mp p2).1
    have := congrArg Prod.snd h
    simp [mapRow,nodeRow,stub] at this
  | cap _ j₀ t a c h =>
    have p3 := (List.cons_prefix_cons.mp p2).2
    cases h with
    | nil => exact absurd p3.length_le (by simp)
    | stub _ t =>
      have h := (List.cons_prefix_cons.mp p3).1
      have x := congrArg (fun r : Row × ℕ => r.1.head?) h
      simp only [mapRow,stub,List.map_cons,List.head?_cons,Option.some.injEq] at x
      exact jump_ne_three pp pd x
    | cap _ j₁ t a' c' h' =>
      have h := (List.cons_prefix_cons.mp p3).1
      have := congrArg Prod.snd h
      rw [node_six c'] at this
      simp [mapRow] at this

/-- After an index step, no longer image matches. -/
theorem letter_long {i s : Src} (lt : (LX i).length < (LX s).length) (hJ : J ≤ j)
    (ht : Tail J (j + (Product.placed L (LX i) j).length) rest) :
    ¬ Product.placed L (LX s) j <+: Product.placed L (LX i) j ++ rest := by
  intro pre
  obtain ⟨pp,pd⟩ := piv_pos hL hj
  rw [placed_eq,placed_eq,List.append_assoc] at pre
  have p2 := (List.prefix_append_right_inj _).mp pre
  have len : (relI L j i).length ≤ (relI L j s).length := by
    rw [relI_length,relI_length]
    exact lt.le
  have p3 : relI L j i <+: relI L j s :=
    List.prefix_of_prefix_length_le (List.prefix_append _ _) p2 len
  obtain ⟨u,hu⟩ := p3
  rw [← hu] at p2
  have p4 := (List.prefix_append_right_inj _).mp p2
  have une : u ≠ [] := by
    rintro rfl
    have := congrArg List.length hu
    rw [List.append_nil,relI_length,relI_length] at this
    omega
  obtain ⟨c,t,rfl⟩ := List.exists_cons_of_ne_nil une
  -- the row of the longer image behind `c`
  rw [relI,relI,relabel,relabel] at hu
  obtain ⟨A,B,eAB,eA,eB⟩ := List.map_eq_append_iff.mp hu.symm
  obtain ⟨r,B',rfl,er,_⟩ := List.map_eq_cons_iff.mp eB
  obtain ⟨R,eR,hR⟩ := LX_rows s
  have hA : A ≠ [] := by
    rintro rfl
    have := congrArg List.length eA
    obtain ⟨R',e'⟩ := LX_two i
    rw [e'] at this
    simp at this
  obtain ⟨a0,A',rfl⟩ := List.exists_cons_of_ne_nil hA
  rw [eR,List.cons_append,List.cons.injEq] at eAB
  have pr : Ptr 4 r := hR r (by rw [eAB.2]; simp)
  -- the row `c` is the head of `rest`
  have tl : (j + (Product.placed L (LX i) j).length) = j + (L j).length + (LX i).length := by
    rw [placed_eq,List.length_append,relI_length]
    omega
  cases ht with
  | nil => exact absurd p4.length_le (by simp)
  | stub _ t' =>
    have h := (List.cons_prefix_cons.mp p4).1
    rw [← er] at h
    have x := congrArg (fun r : Row × ℕ => r.1.head?) h
    obtain ⟨l,st⟩ := r
    cases l with
    | nil => simp [mapRow,stub] at x
    | cons y ys =>
      simp only [mapRow,stub,List.map_cons,List.head?_cons,Option.some.injEq] at x
      exact jump_ne_three pp pd x
  | cap _ j₀ t' a c' h' =>
    have h := (List.cons_prefix_cons.mp p4).1
    rw [← er,node_six c'] at h
    obtain ⟨l,st⟩ := r
    have h1 := congrArg Prod.fst h
    simp only [mapRow] at h1
    rcases l with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,l'⟩⟩⟩⟩
    · simp at h1
    · simp at h1
    · simp at h1
    · simp at h1
    · simp only [List.map_cons,List.cons.injEq] at h1
      obtain ⟨t0,t1,t2,t3,_⟩ := h1
      have e0 := jump_small (x:=a0) (pivot:=j-3) (d:=j-4+(L j).length) (by omega)
      have e1 := jump_small (x:=a1) (pivot:=j-3) (d:=j-4+(L j).length) (by omega)
      have e2 := jump_small (x:=a2) (pivot:=j-3) (d:=j-4+(L j).length) (by omega)
      have four : 4 ≤ a3 := pr (by simp; omega) a3 (by simp)
      rw [jump_four four] at t3
      obtain ⟨R0,eR0⟩ := hL j
      have lpos : 0 < (L j).length := by rw [eR0]; simp
      omega

/-- The choice after a step alone. -/
theorem best_none (ht : Tail J (j + (L j).length) rest) : bestLetter b j L (L j ++ rest) = none := by
  cases e : bestLetter b j L (L j ++ rest) with
  | none => rfl
  | some s => exact absurd ((best_spec j L _ b).2 s e).1.2 (letter_none hL hj s ht)

/-- The choice after an index step: a source with the same rows. -/
theorem best_some {i : Src} {c : ℕ} (hc : c < b) (lv : (Src.ofNat c c).lv4.isSome = true)
    (same : LX (Src.ofNat c c) = LX i) (hJ : J ≤ j)
    (ht : Tail J (j + (Product.placed L (LX i) j).length) rest) :
    ∃ s, bestLetter b j L (Product.placed L (LX i) j ++ rest) = some s ∧
      Product.placed L (LX s) j = Product.placed L (LX i) j := by
  have cd : Cand j L (Product.placed L (LX i) j ++ rest) (Src.ofNat c c) :=
    ⟨lv,by rw [same]; exact List.prefix_append _ _⟩
  cases e : bestLetter b j L (Product.placed L (LX i) j ++ rest) with
  | none => exact absurd cd ((best_spec j L _ b).1 e c hc)
  | some s =>
    obtain ⟨cs,mx⟩ := (best_spec j L _ b).2 s e
    have le := mx c hc cd
    rw [same] at le
    have eq : (LX s).length = (LX i).length := by
      rcases Nat.lt_or_ge (LX i).length (LX s).length with x|x
      · exact absurd cs.2 (letter_long hL hj x hJ ht)
      · omega
    refine ⟨s,rfl,?_⟩
    have l2 : (Product.placed L (LX s) j).length = (Product.placed L (LX i) j).length := by
      rw [placed_eq,placed_eq,List.length_append,List.length_append,relI_length,relI_length,eq]
    have p := List.prefix_of_prefix_length_le cs.2 (List.prefix_append _ rest) l2.le
    exact p.eq_of_length_le l2.ge

omit hL hj

/-! ## The items of a segment -/

section items

variable (A : Option Src → ℕ → Pat)

/-- The items (the last one first) cover the rows from slot `j`. -/
inductive Run : ℕ → List Item → Pat → Prop
  | one (j : ℕ) (w : Wd) : Run j [(j,w)] (w.den A j)
  | snoc {j : ℕ} {items : List Item} {rows : Pat} (w : Wd) : Run j items rows →
      Run j ((j + rows.length,w) :: items) (rows ++ w.den A (j + rows.length))

variable {A}

theorem Run.append {j : ℕ} {is is' : List Item} {r r' : Pat} (h : Run A j is r)
    (k : Run A (j + r.length) is' r') : Run A j (is' ++ is) (r ++ r') := by
  induction k with
  | one w => exact .snoc w h
  | @snoc items rows w _ ih =>
    have x := Run.snoc (A:=A) w ih
    rw [List.length_append,← Nat.add_assoc,List.append_assoc] at x
    exact x

/-- Every word's segment is not empty. -/
def NonEmpty (A : Option Src → ℕ → Pat) : Prop := ∀ (w : Wd) (j : ℕ), 0 < (w.den A j).length

theorem Run.pos (ne : NonEmpty A) {j : ℕ} {is : List Item} {r : Pat} (h : Run A j is r) :
    0 < r.length := by
  cases h with
  | one w => exact ne w j
  | snoc w _ =>
    rw [List.length_append]
    exact Nat.add_pos_right _ (ne w _)

theorem Run.close (ne : NonEmpty A) {j : ℕ} {is : List Item} {r : Pat} (h : Run A j is r)
    (stack : List Item) : ∃ w, closeItems j (is ++ stack) = some (w,stack) ∧ w.den A j = r := by
  induction h with
  | one w => exact ⟨w,by simp [closeItems],rfl⟩
  | @snoc items rows w hr ih =>
    obtain ⟨w0,c0,d0⟩ := ih
    have p := hr.pos ne
    refine ⟨.cat w0 w,?_,?_⟩
    · rw [List.cons_append,closeItems,if_neg (by omega),if_pos (by omega),c0]
      rfl
    · change w0.den A _ ++ w.den A (_ + (w0.den A _).length) = _
      rw [d0]

theorem Run.finish {j : ℕ} {is : List Item} {r : Pat} (h : Run A j is r) :
    ∃ w, finishItems is = some w ∧ w.den A j = r ∧
      ∃ w1 ws, is.reverse = (j,w1) :: ws ∧ ws.foldl (fun a x => SegE.cat a x.2) w1 = w := by
  induction h with
  | one w => exact ⟨w,rfl,rfl,w,[],rfl,rfl⟩
  | @snoc items rows w hr ih =>
    obtain ⟨w0,_,d0,w1,ws,e1,e2⟩ := ih
    have rv : ((j + rows.length,w) :: items).reverse = (j,w1) :: (ws ++ [(j + rows.length,w)]) := by
      rw [List.reverse_cons,e1]
      rfl
    refine ⟨.cat w0 w,?_,?_,w1,_,rv,?_⟩
    · rw [finishItems,rv]
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,e2]
    · change w0.den A _ ++ w.den A (_ + (w0.den A _).length) = _
      rw [d0]
    · simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,e2]

end items

/-! ## One step of the parser -/

theorem parseE_nil (b : ℕ) (L : ℕ → Pat) (f j : ℕ) (stack : List Item) :
    parseE b L (f+1) j [] stack = finishItems stack := rfl

theorem parseE_step {f : ℕ} {r : Row × ℕ} {rs : Pat} {stack : List Item}
    (pre : L j <+: r :: rs) (bn : bestLetter b j L (r :: rs) = none) :
    parseE b L (f+1) j (r :: rs) stack =
      parseE b L f (j + (L j).length) ((r :: rs).drop (L j).length) ((j,.atom none) :: stack) := by
  rw [parseE.eq_def]
  simp only [if_pos pre,bn]

theorem parseE_letter {f : ℕ} {r : Row × ℕ} {rs : Pat} {stack : List Item} {s : Src}
    (pre : L j <+: r :: rs) (bs : bestLetter b j L (r :: rs) = some s) :
    parseE b L (f+1) j (r :: rs) stack =
      parseE b L f (j + (Product.placed L (LX s) j).length)
        ((r :: rs).drop (Product.placed L (LX s) j).length) ((j,.atom (some s)) :: stack) := by
  rw [parseE.eq_def]
  simp only [if_pos pre,bs]

theorem parseE_close {f j₀ : ℕ} {r : Row × ℕ} {rs : Pat} {stack st : List Item} {w : Wd}
    (np : ¬ L j <+: r :: rs) (cr : capRow r j = some j₀)
    (cl : closeItems j₀ stack = some (w,st)) :
    parseE b L (f+1) j (r :: rs) stack = parseE b L f (j+1) rs ((j₀,.cap w) :: st) := by
  rw [parseE.eq_def]
  simp only [if_neg np,cr,cl]

/-! ## Reading the segment of a word -/

/-- The parser, started at slot `j` on the segment `S j` followed by an admissible tail, has
pushed items that cover the segment when it reaches the tail. -/
def Good (b : ℕ) (L : ℕ → Pat) (S : ℕ → Pat) : Prop :=
  ∀ (j : ℕ) (rest : Pat) (stack : List Item), 4 ≤ j → Tail j (j + (S j).length) rest →
    ∃ items c, c ≤ (S j).length ∧ Run (advAtoms L LX) j items (S j) ∧
      ∀ f, parseE b L (f + c) j (S j ++ rest) stack =
        parseE b L f (j + (S j).length) rest (items ++ stack)

theorem den_head (hL : Head L) : ∀ e : Wd, Head (e.den (advAtoms L LX))
  | .atom none => hL
  | .atom (some i) => fun j => by
    obtain ⟨R,e⟩ := hL j
    exact ⟨R ++ relI L j i,by
      change Product.placed L (LX i) j = _
      rw [placed_eq,e]
      rfl⟩
  | .cat a c => fun j => by
    obtain ⟨R,e⟩ := den_head hL a j
    exact ⟨R ++ _,by
      change a.den _ j ++ c.den _ _ = _
      rw [e]
      rfl⟩
  | .rep a m => by
    change Head (many (a.den _) m)
    induction m with
    | zero => exact den_head hL a
    | succ m ih =>
      intro j
      obtain ⟨R,e⟩ := ih j
      exact ⟨R ++ _,by
        change many (a.den _) m j ++ _ = _
        rw [e]
        rfl⟩
  | .cap a => fun j => by
    obtain ⟨R,e⟩ := den_head hL a j
    exact ⟨R ++ _,by
      change a.den _ j ++ _ = _
      rw [e]
      rfl⟩

theorem nonEmpty (hL : Head L) : NonEmpty (advAtoms L LX) := fun w j => by
  obtain ⟨R,e⟩ := den_head hL w j
  rw [e]
  simp

/-- Two segments in a row. -/
theorem good_two {S S' : ℕ → Pat} (g : Good b L S) (g' : Good b L S') (h' : Head S') :
    Good b L (two S S') := by
  intro j rest stack hj ht
  have len : (two S S' j).length = (S j).length + (S' (j + (S j).length)).length := by
    simp [two]
  obtain ⟨R,eR⟩ := h' (j + (S j).length)
  obtain ⟨is,c,lc,r,p⟩ := g j (S' (j + (S j).length) ++ rest) stack hj (by
    rw [eR]
    exact .stub _ _)
  obtain ⟨is',c',lc',r',p'⟩ := g' (j + (S j).length) rest (is ++ stack) (by omega) (by
    rw [len,← Nat.add_assoc] at ht
    exact ht.mono (by omega))
  refine ⟨is' ++ is,c + c',by omega,r.append r',fun f => ?_⟩
  have e1 : f + (c + c') = (f + c') + c := by omega
  rw [e1,two,List.append_assoc,p,p']
  simp only [List.length_append,Nat.add_assoc,List.append_assoc]

theorem head_two {S S' : ℕ → Pat} (h : Head S) : Head (two S S') := fun j => by
  obtain ⟨R,e⟩ := h j
  exact ⟨R ++ _,by rw [two,e]; rfl⟩

theorem good_many {S : ℕ → Pat} (g : Good b L S) (h : Head S) : ∀ m, Good b L (many S m)
  | 0 => g
  | m+1 => good_two (good_many g h m) g h

/-- A closed segment. -/
theorem good_cap (hL : Head L) {a : Wd} (g : Good b L (a.den (advAtoms L LX))) :
    Good b L ((SegE.cap a).den (advAtoms L LX)) := by
  intro j rest stack hj ht
  have len : ((SegE.cap a).den (advAtoms L LX) j).length = (a.den (advAtoms L LX) j).length + 1 := by
    change (a.den _ j ++ [_]).length = _
    simp
  have ht' : Tail j (j + (a.den (advAtoms L LX) j).length + 1) rest := by
    rw [len,← Nat.add_assoc] at ht
    exact ht
  obtain ⟨is,c,lc,r,p⟩ := g j (nodeRow j (j + (a.den (advAtoms L LX) j).length) :: rest) stack hj
    (.cap _ j _ le_rfl hj ht')
  obtain ⟨w,cl,dw⟩ := r.close (nonEmpty hL) stack
  refine ⟨[(j,.cap w)],c+1,by omega,?_,fun f => ?_⟩
  · have x := Run.one (A:=advAtoms L LX) j (.cap w)
    have e : (SegE.cap w).den (advAtoms L LX) j = (SegE.cap a).den (advAtoms L LX) j := by
      change w.den _ j ++ [nodeRow j (j + (w.den _ j).length)] =
        a.den _ j ++ [nodeRow j (j + (a.den _ j).length)]
      rw [dw]
    rwa [e] at x
  · have e1 : f + (c + 1) = (f + 1) + c := by omega
    have e2 : (SegE.cap a).den (advAtoms L LX) j ++ rest =
        a.den (advAtoms L LX) j ++ nodeRow j (j + (a.den (advAtoms L LX) j).length) :: rest := by
      change (a.den _ j ++ [_]) ++ rest = _
      simp
    rw [e1,e2,p]
    obtain ⟨R,eR⟩ := hL (j + (a.den (advAtoms L LX) j).length)
    have np : ¬ L (j + (a.den (advAtoms L LX) j).length) <+:
        nodeRow j (j + (a.den (advAtoms L LX) j).length) :: rest := by
      intro pre
      rw [eR] at pre
      have h := (List.cons_prefix_cons.mp pre).1
      have := congrArg Prod.snd h
      rw [node_six hj] at this
      simp [stub] at this
    have cr : capRow (nodeRow j (j + (a.den (advAtoms L LX) j).length))
        (j + (a.den (advAtoms L LX) j).length) = some j := by
      rw [node_six hj]
      simp [capRow]
    rw [parseE_close np cr cl,len,← Nat.add_assoc]
    rfl

/-- The letters of the word are images of sources with codes below `b`. -/
def Visible (b : ℕ) : Wd → Prop
  | .atom none => True
  | .atom (some i) => ∃ c, c < b ∧ (Src.ofNat c c).lv4.isSome = true ∧ LX (Src.ofNat c c) = LX i
  | .cat x y => Visible b x ∧ Visible b y
  | .rep x _ => Visible b x
  | .cap x => Visible b x

theorem good_den (hL : Head L) : ∀ e : Wd, Visible b e → Good b L (e.den (advAtoms L LX))
  | .atom none, _ => by
    intro j rest stack hj ht
    obtain ⟨R,eR⟩ := hL j
    refine ⟨[(j,.atom none)],1,?_,.one j _,fun f => ?_⟩
    · change 1 ≤ (L j).length
      rw [eR]
      simp
    · change parseE b L (f+1) j (L j ++ rest) stack = _
      have bn := best_none (b:=b) hL hj ht
      have ne : L j ++ rest = stub j :: (R ++ rest) := by rw [eR]; rfl
      have pre : L j <+: L j ++ rest := List.prefix_append _ _
      rw [ne] at bn pre
      have x := parseE_step (f:=f) (stack:=stack) pre bn
      rw [← ne] at x
      rw [x,List.drop_left]
      rfl
  | .atom (some i), ⟨c,hc,lv,same⟩ => by
    intro j rest stack hj ht
    obtain ⟨R,eR⟩ := hL j
    obtain ⟨s,bs,eq⟩ := best_some (b:=b) hL hj hc lv same le_rfl ht
    refine ⟨[(j,.atom (some s))],1,?_,?_,fun f => ?_⟩
    · change 1 ≤ (Product.placed L (LX i) j).length
      rw [placed_eq,eR]
      simp
    · have x := Run.one (A:=advAtoms L LX) j (.atom (some s))
      have e : (SegE.atom (some s)).den (advAtoms L LX) j =
          (SegE.atom (some i)).den (advAtoms L LX) j := eq
      rwa [e] at x
    · change parseE b L (f+1) j (Product.placed L (LX i) j ++ rest) stack = _
      have ne : Product.placed L (LX i) j ++ rest = stub j :: (R ++ relI L j i ++ rest) := by
        rw [placed_eq,eR]
        simp
      have pre : L j <+: Product.placed L (LX i) j ++ rest := by
        rw [placed_eq,List.append_assoc]
        exact List.prefix_append _ _
      rw [ne] at bs pre
      have x := parseE_letter (f:=f) (stack:=stack) pre bs
      rw [← ne,eq] at x
      rw [x,List.drop_left]
      rfl
  | .cat x y, ⟨vx,vy⟩ => good_two (good_den hL x vx) (good_den hL y vy) (den_head hL y)
  | .rep x m, v => good_many (good_den hL x v) (den_head hL x) m
  | .cap x, v => good_cap hL (good_den hL x v)

/-- **Completeness of the parser of the word.** -/
theorem parse_complete (hL : Head L) (hj : 4 ≤ j) {e : Wd} (v : Visible b e) :
    ∃ e' : Wd, parseE b L ((e.den (advAtoms L LX) j).length + 1) j (e.den (advAtoms L LX) j) [] =
        some e' ∧ e'.den (advAtoms L LX) j = e.den (advAtoms L LX) j := by
  obtain ⟨is,c,lc,r,p⟩ := good_den hL e v j [] [] hj (.nil _)
  obtain ⟨w,fw,dw,_⟩ := r.finish
  refine ⟨w,?_,dw⟩
  have e2 : (e.den (advAtoms L LX) j).length - c + 1 + c =
      (e.den (advAtoms L LX) j).length + 1 := by omega
  have q := p ((e.den (advAtoms L LX) j).length - c + 1)
  rw [List.append_nil,List.append_nil,e2] at q
  rw [q,parseE_nil]
  exact fw

/-! ## The syntactic class -/

/-- The index letters of the word are sources with codes below `b`. -/
def Below (b : ℕ) : Wd → Prop
  | .atom none => True
  | .atom (some i) => (ltr i).code < b
  | .cat x y => Below b x ∧ Below b y
  | .rep x _ => Below b x
  | .cap x => Below b x

theorem ltr_ltr (s : Src) : ltr (ltr s) = ltr s := by
  unfold ltr
  split_ifs <;> rfl

theorem below_visible : ∀ e : Wd, Below b e → Visible b e
  | .atom none, _ => trivial
  | .atom (some i), h => ⟨(ltr i).code,h,by
      rw [Src.ofNat_code _ _ le_rfl]
      exact ltr_ok i,by
      rw [Src.ofNat_code _ _ le_rfl,LX,LX,ltr_ltr]⟩
  | .cat x y, h => ⟨below_visible x h.1,below_visible y h.2⟩
  | .rep x _, h => below_visible x h
  | .cap x, h => below_visible x h

theorem gStep_head (p q : Src) : Head (gStep p q) := fun _ => ⟨_,rfl⟩

/-- The segment of a word begins with the step. -/
theorem den_step : ∀ (e : Wd) (j : ℕ), L j <+: e.den (advAtoms L LX) j
  | .atom none, _ => List.prefix_refl _
  | .atom (some _), _ => List.prefix_append _ _
  | .cat a _, j => (den_step a j).trans (List.prefix_append _ _)
  | .rep a m, j => by
    change L j <+: many (a.den _) m j
    induction m with
    | zero => exact den_step a j
    | succ m ih => exact ih.trans (List.prefix_append _ _)
  | .cap a, j => (den_step a j).trans (List.prefix_append _ _)

/-- **The syntactic class of the clause on the parser**: closing rows over the segment of a
word, over a recognized base; the sources of the step and of the index letters have codes
below `b`. The word is not bounded. -/
def AllWB (b : ℕ) (P : Pat) : Prop :=
  ∃ (U : Pat) (p q : Src) (e : Wd),
    p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ p.code < b ∧ q.code < b ∧ Below b e ∧
    P = stem ++ closeAt U (e.den (advAtoms (gStep p q) LX) (slot U)) ∧
    recognized epsStep (stem ++ U) = true

theorem segOf_close (U V : Pat) : segOf (stem ++ closeAt U V) = V := by
  unfold segOf
  rw [baseOf_close]
  unfold closeAt
  have : (stem ++ (U ++ V ++ [nodeRow (slot U) (slot (U ++ V))])) =
      (stem ++ U) ++ (V ++ [nodeRow (slot U) (slot (U ++ V))]) := by simp
  rw [this,List.drop_left' (by rw [List.length_append,show stem.length = 3 from rfl]),
    List.dropLast_concat]

/-- **Completeness on the syntactic class.** -/
theorem parsed_of_class {P : Pat} (K : AllWB b P) : ParsedW b P := by
  obtain ⟨U,p,q,e,lp,lq,cp,cq,be,eP,rc⟩ := K
  have bU : baseOf P = U := by rw [eP,baseOf_close]
  have sg : segOf P = e.den (advAtoms (gStep p q) LX) (slot U) := by rw [eP,segOf_close]
  have bpos : 0 < b := by omega
  have dv : (p.code * b + q.code) / b = p.code := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ bpos,Nat.div_eq_of_lt cq,Nat.zero_add]
  have md : (p.code * b + q.code) % b = q.code := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt cq]
  have sp : Src.ofNat p.code p.code = p := Src.ofNat_code _ _ le_rfl
  have sq : Src.ofNat q.code q.code = q := Src.ofNat_code _ _ le_rfl
  obtain ⟨e',pe,de⟩ := parse_complete (b:=b) (gStep_head p q) (j:=slot U)
    (by rw [slot_eq]; omega) (below_visible e be)
  refine ⟨p.code * b + q.code,e',?_,?_,?_,?_,?_,?_,?_⟩
  · calc p.code * b + q.code < p.code * b + b := by omega
      _ = (p.code + 1) * b := by rw [Nat.add_mul,Nat.one_mul]
      _ ≤ b * b := Nat.mul_le_mul_right _ cp
  · rw [dv,sp]; exact lp
  · rw [md,sq]; exact lq
  · rw [dv,md,sp,sq,bU,sg]
    exact den_step e _
  · rw [dv,md,sp,sq,bU,sg]
    exact pe
  · rw [dv,md,sp,sq,bU,de]
    exact eP
  · rw [bU]
    exact rc

theorem class_allW {P : Pat} (K : AllWB b P) : AllW P := by
  obtain ⟨U,p,q,e,lp,lq,_,_,_,eP,rc⟩ := K
  exact ⟨U,p,q,e,lp,lq,eP,rc⟩

/-- **The clause on the parser is a law on the syntactic class.** -/
theorem allWP_class_law (b : ℕ) : LimitLawOnC (AllWB b) (allWP b) :=
  ⟨(allWP_law b).1,fun _ K => (allWP_law b).2 (parsed_of_class K)⟩

/-- Every tape of `AllW` is in the class for some bound. -/
theorem allW_bounded {P : Pat} (K : AllW P) : ∃ b, AllWB b P := by
  obtain ⟨U,p,q,e,lp,lq,eP,rc⟩ := K
  have bd : ∀ e : Wd, ∃ b, ∀ b' ≥ b, Below b' e := by
    intro e
    induction e with
    | atom a =>
      cases a with
      | none => exact ⟨0,fun _ _ => trivial⟩
      | some i => exact ⟨(ltr i).code + 1,fun b' h => by change _ < _; omega⟩
    | cat x y ihx ihy =>
      obtain ⟨bx,hx⟩ := ihx
      obtain ⟨by',hy⟩ := ihy
      exact ⟨max bx by',fun b' h => ⟨hx b' (by omega),hy b' (by omega)⟩⟩
    | rep x m ih => exact ih
    | cap x ih => exact ih
  obtain ⟨b0,h0⟩ := bd e
  exact ⟨max b0 (max (p.code+1) (q.code+1)),U,p,q,e,lp,lq,by omega,by omega,h0 _ (by omega),eP,rc⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.best_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letter_none
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letter_long
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.good_den
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.parse_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.parsed_of_class
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWP_class_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allW_bounded
