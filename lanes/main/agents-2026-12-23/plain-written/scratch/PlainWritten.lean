import LogicUnity.CrossRepo.RoadCrossRootPlainRead
import LogicUnity.CrossRepo.RoadCrossRootPlainLevels

/-! # The rank of a written block by rules

* `Adds l y`: the list of items `l` adds `y`. A letter adds its rank; a pointing row stands for a limit of repetitions of the part since its target.
* `adds_iff`: this is the amount of the library, so `y` exists and is unique for the lists that occur.
* `adds_closed`: if the part since the target points only into itself and adds y by itself, the pointing row turns y into y·ω. `adds_first`, `adds_example`.
* `WRank n U x`: the written blocks with their ranks (`wrank_iff`, `written_rank`). -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open BOPath.Above.Product (epsStep epsilon_jump atBlock inscribe level)
open BOPath.Above.Words (lower lower_len lower_cat lower_end lower_link lower_blocks low)
open RawPointerWords (Allowed blocks)
open PointerCover.Stack (Mixed support stage stage_succ body width addr emit body_snoc body_len amount rank_code rates offset offset_spec sectionAfter)
open PointerCover.Stack.Mixed.Normal (describe)
open Alexander313.Carlson (coreBound)

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Lists of items -/

/-- An item of a list: a letter with the rank r of its block, or a row that points to the start of item i (counted from 0). -/
inductive Item where
  | letter (r : O)
  | back (i : ℕ)

/-- The pointers to items from a on are moved up by k. -/
def Item.move (a k : ℕ) : Item → Item
  | .letter r => .letter r
  | .back i => .back (if i < a then i else i+k)

/-- The part t, which begins at item a, written m times; pointers into t point into the same copy. -/
def copies (a : ℕ) (t : List Item) : ℕ → List Item
  | 0 => []
  | m+1 => copies a t m ++ t.map (Item.move a (t.length*m))

/-- **What a list of items adds.** Nothing: 0. One letter more: the rank of the letter is added. A row that points to the start of the part t: the limit of
what the lists add in which t is written 1, 2, 3, … times. -/
inductive Adds : List Item → O → Prop
  | nil : Adds [] 0
  | letter {l : List Item} {x : O} (r : O) : Adds l x → Adds (l ++ [.letter r]) (x+r)
  | point {s t : List Item} {f : ℕ → O} {x : O} : t ≠ [] → (∀ m, Adds (s ++ copies s.length t (m+1)) (f m)) → IsLUB (Set.range f) x →
      Adds (s ++ t ++ [.back s.length]) x

variable {l s t : List Item} {x y z p q r : O} {d n i j k m : ℕ} {ρ : ℕ → O} {u v w : List ℕ}

theorem Adds.unique (h : Adds l x) : ∀ {y}, Adds l y → x = y := by
  induction h with
  | nil =>
    intro y h
    generalize e : ([] : List Item) = l at h
    cases h with
    | nil => rfl
    | letter => simp at e
    | point => simp at e
  | @letter l x r _ ih =>
    intro y h
    generalize e : l ++ [Item.letter r] = l' at h
    cases h with
    | nil => simp at e
    | letter r' h =>
      obtain ⟨e1,e⟩ := List.append_inj' e rfl
      subst e1
      obtain rfl : r = r' := by simpa using e
      rw [ih h]
    | point => have := (List.append_inj' e rfl).2; cases this
  | @point s t f x _ _ lub ih =>
    intro y h
    generalize e : s ++ t ++ [Item.back s.length] = l' at h
    cases h with
    | nil => simp at e
    | letter => have := (List.append_inj' e rfl).2; cases this
    | @point s' t' f' _ _ h lub' =>
      obtain ⟨e,e'⟩ := List.append_inj' e rfl
      have e' : s.length = s'.length := by simpa using e'
      obtain ⟨rfl,rfl⟩ := List.append_inj e e'
      obtain rfl : f = f' := funext fun m => ih m (h m)
      exact lub.unique lub'

/-! ## The amounts of the library -/

/-- The list of items of a word of the library with d letters of the ranks ρ. -/
def itemsOf (d : ℕ) (ρ : ℕ → O) (w : List ℕ) : List Item := w.map fun p => if p < d then .letter (ρ p) else .back (p-d)

theorem itemsOf_len : (itemsOf d ρ w).length = w.length := List.length_map _
theorem itemsOf_cat : itemsOf d ρ (u++v) = itemsOf d ρ u ++ itemsOf d ρ v := List.map_append

theorem itemsOf_blocks (k : ℕ) (t : List ℕ) : ∀ m, itemsOf d ρ (blocks (d+k) t m) = copies k (itemsOf d ρ t) m
  | 0 => rfl
  | m+1 => by
    rw [blocks,itemsOf_cat,itemsOf_blocks k t m,copies,itemsOf_len]
    congr 1
    simp only [itemsOf,List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply,Raw.sh]
    by_cases h : p < d
    · rw [if_pos (show p < d+k by omega),if_pos h]; rfl
    · rw [if_neg h,Item.move]
      split_ifs <;> first | omega | rfl | (congr 1; omega)

theorem blocks_prefix (a : ℕ) (t : List ℕ) {m n : ℕ} (h : m ≤ n) : blocks a t m <+: blocks a t n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => exact ih.trans (by rw [blocks]; exact List.prefix_append _ _)

/-- Every beginning of the word satisfies the rules, and its amount is not larger. -/
def Rules (d : ℕ) (ρ : ℕ → O) (w : List ℕ) : Prop := ∀ v, v <+: w → Adds (itemsOf d ρ v) (amount ρ d v) ∧ amount ρ d v ≤ amount ρ d w

theorem Rules.last (h : Rules d ρ w) (i : ℕ) (a : Adds (itemsOf d ρ (w++[i])) (amount ρ d (w++[i]))) (l : amount ρ d w ≤ amount ρ d (w++[i])) :
    Rules d ρ (w++[i]) := by
  intro v hv
  rcases List.prefix_concat_iff.mp hv with rfl|hv
  · exact ⟨a,le_rfl⟩
  · exact ⟨(h v hv).1,(h v hv).2.trans l⟩

theorem rules_closed : BOPath.Above.Words.Closed fun w _ => ∀ u, lower d u = w → Rules d ρ u := by
  constructor
  · intro u e v hv
    have := congrArg List.length e
    simp only [lower_len,List.length_nil] at this
    obtain rfl := List.length_eq_zero_iff.mp this
    obtain rfl := List.prefix_nil.mp hv
    exact ⟨.nil,le_rfl⟩
  · intro w a h u e
    obtain ⟨z,p,rfl,t,g⟩ := lower_end e
    have l : p < d := by unfold low at g; split at g <;> omega
    have a := PointerCover.Stack.amount_atom ρ z l
    refine (h z t).last p ?_ (by rw [a]; exact le_self_add)
    rw [a,itemsOf_cat,show itemsOf d ρ [p] = [.letter (ρ p)] by simp [itemsOf,l]]
    exact .letter _ ((h z t) z List.prefix_rfl).1
  · intro s t x f l b c w e
    obtain ⟨u,v,rfl,y,q⟩ := lower_link e
    have lv : 0 < v.length := by rw [← lower_len (d:=d),q]; exact l
    have g : u.length = s.length := by simpa using congrArg List.length y
    have H : ∀ m, Rules d ρ (u ++ blocks (d+u.length) v (2^(m+1))) := fun m => c m _ (by rw [lower_cat,lower_blocks,y,q,g])
    have am := PointerCover.Stack.amount_copy ρ u d lv
    have pre : ∀ {a b : ℕ}, a ≤ b → u ++ blocks (d+u.length) v a <+: u ++ blocks (d+u.length) v b := fun h =>
      (List.prefix_append_right_inj _).mpr (blocks_prefix _ _ h)
    have two : ∀ m : ℕ, m+1 ≤ 2^(m+1) := fun m => (Nat.lt_two_pow_self).le
    have sup : IsLUB (Set.range fun m => amount ρ d (u ++ blocks (d+u.length) v (m+1))) (amount ρ d ((u++v)++[d+u.length])) := by
      rw [am]
      constructor
      · rintro _ ⟨m,rfl⟩
        exact ((H m) _ (pre (two m))).2.trans (Ordinal.le_iSup (fun m : ℕ => amount ρ d (u ++ blocks (d+u.length) v (2^(m+1)))) m)
      · intro z hz
        refine Ordinal.iSup_le fun m => hz ⟨2^(m+1)-1,?_⟩
        dsimp only
        rw [Nat.sub_add_cancel (Nat.one_le_two_pow)]
    refine (b _ (by rw [lower_cat,y,q])).last _ ?_ ?_
    · rw [itemsOf_cat,itemsOf_cat,show itemsOf d ρ [d+u.length] = [.back (itemsOf d ρ u).length] by simp [itemsOf]]
      refine .point (fun h => ?_) (fun m => ?_) sup
      · rw [← List.length_eq_zero_iff,itemsOf_len] at h; omega
      · rw [itemsOf_len,← itemsOf_blocks,← itemsOf_cat]
        exact ((H m) _ (pre (two m))).1
    · have := sup.1 ⟨0,rfl⟩
      simpa [blocks,show Raw.sh (d+u.length) 0 = id from funext (RawPointerAccessible.sh_zero _)] using this

/-- **The rules give the amount of the library**, and no other number. -/
theorem adds_iff (ok : Allowed (lower d w)) : Adds (itemsOf d ρ w) y ↔ y = amount ρ d w := by
  have h := ((rules_closed (d:=d) (ρ:=ρ)).all ok (rank_code ok) w rfl w List.prefix_rfl).1
  exact ⟨fun a => a.unique h,fun e => e ▸ h⟩

/-! ## A part that points only into itself -/

/-- The list placed after k items. -/
def after (k : ℕ) (t : List Item) : List Item := t.map (Item.move 0 k)

theorem after_len : (after k t).length = t.length := List.length_map _

theorem after_copies (k a : ℕ) (t : List Item) : ∀ m, after k (copies a t m) = copies (k+a) (after k t) m
  | 0 => rfl
  | m+1 => by
    rw [copies,after,List.map_append,copies,after_len,← after_copies k a t m]
    congr 1
    simp only [after,List.map_map]
    refine List.map_congr_left fun e _ => ?_
    cases e with
    | letter => rfl
    | back i => simp only [Function.comp_apply,Item.move]; split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- Two lists after each other add the sum. -/
theorem Adds.cat (h : Adds s x) (h' : Adds t y) : Adds (s ++ after s.length t) (x+y) := by
  induction h' with
  | nil => simpa [after] using h
  | letter r _ ih => simpa [after,Item.move,add_assoc] using ih.letter r
  | @point s' t' f y ne _ lub ih =>
    have : s ++ after s.length (s' ++ t' ++ [.back s'.length]) =
        (s ++ after s.length s') ++ after s.length t' ++ [.back (s ++ after s.length s').length] := by
      simp [after,Item.move,Nat.add_comm]
    rw [this]
    refine .point (f:=fun m => x + f m) (by simpa [after] using ne) (fun m => ?_) ?_
    · have := ih m
      rw [after,List.map_append,← after,← after,after_copies] at this
      simpa [after_len] using this
    · have := (isNormal_add_right x).map_isLUB lub (Set.range_nonempty _)
      rwa [← Set.range_comp] at this

theorem copies_first (t : List Item) : ∀ m, copies 0 t (m+1) = copies 0 t m ++ after (copies 0 t m).length t := by
  intro m
  have : ∀ m, (copies 0 t m).length = t.length*m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [copies,List.length_append,ih,List.length_map,Nat.mul_succ]
  rw [copies,this]; rfl

/-- **A pointing row whose part points only into itself**: s adds x, the part adds y by itself; with the pointing row the list adds x + y·ω. -/
theorem adds_closed (h : Adds s x) (h' : Adds t y) (ne : t ≠ []) : Adds (s ++ after s.length t ++ [.back s.length]) (x+y*ω) := by
  have c : ∀ m : ℕ, Adds (copies 0 t m) (y*m) := by
    intro m; induction m with
    | zero => rw [Nat.cast_zero,mul_zero]; exact .nil
    | succ m ih => rw [copies_first,Nat.cast_succ,mul_add_one]; exact ih.cat h'
  refine .point (f:=fun m => x+y*((m+1:ℕ):O)) (by simpa [after] using ne) (fun m => ?_) ?_
  · have := h.cat (c (m+1))
    rwa [after_copies,Nat.add_zero] at this
  · have w : IsLUB (Set.range fun m : ℕ => ((m+1:ℕ):O)) ω := by
      constructor
      · rintro _ ⟨m,rfl⟩; exact (natCast_lt_omega0 _).le
      · intro z hz
        refine omega0_le.mpr fun m => ?_
        exact (Nat.cast_le.mpr (Nat.le_succ m)).trans (hz ⟨m,rfl⟩)
    rcases eq_or_ne y 0 with rfl|e
    · simp only [zero_mul,add_zero,Set.range_const]; exact isLUB_singleton
    · have := ((isNormal_add_right x).comp (isNormal_mul_right (pos_iff_ne_zero.mpr e))).map_isLUB w (Set.range_nonempty _)
      rwa [← Set.range_comp] at this

/-- A row that points to the first item multiplies by ω. -/
theorem adds_first (h : Adds t y) (ne : t ≠ []) : Adds (t ++ [.back 0]) (y*ω) := by
  have := adds_closed .nil h ne
  have e : after ([] : List Item).length t = t := by
    unfold after
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id _)
    cases a <;> simp [Item.move]
  rwa [e,zero_add] at this

/-- **An example with a part that points outside itself**: letters of the ranks x and y, a row that points to the first and one that points to the second
letter. The part since the second letter contains a pointer to the first. The list adds (x+y)·ω^ω. -/
theorem adds_example (x y : O) : Adds [.letter x,.letter y,.back 0,.back 1] ((x+y)*ω^(ω:O)) := by
  have c : ∀ m, copies 1 [.letter y,.back 0] (m+1) = copies 1 [.letter y,.back 0] m ++ [.letter y,.back 0] := by
    intro m; rw [copies]; simp [Item.move]
  have h : ∀ m : ℕ, Adds ([.letter x] ++ copies 1 [.letter y,.back 0] (m+1)) ((x+y)*ω^((m+1:ℕ):O)) := by
    intro m
    have st : ∀ {l : List Item} {z : O}, Adds l z → Adds (l ++ [.letter y,.back 0]) ((z+y)*ω) := fun {l z} h => by
      have := adds_first (h.letter y) (by simp)
      simpa using this
    induction m with
    | zero =>
      have := st (show Adds [.letter x] x by simpa using Adds.nil.letter x)
      simpa [copies,Item.move] using this
    | succ m ih =>
      have := st ih
      rw [c,← List.append_assoc]
      convert this using 1
      have e : (x+y)*ω^((m+1+1:ℕ):O) = (x+y)*ω^((m+1:ℕ):O)*ω := by rw [Nat.cast_succ (m+1),opow_add,opow_one,mul_assoc]
      rw [e]
      generalize hA : (x+y)*ω^((m+1:ℕ):O) = A
      have yA : y ≤ A := by
        rw [← hA]
        exact le_add_self.trans (le_mul_of_one_le_right' (Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)))
      refine le_antisymm (mul_le_mul_left le_self_add _) ?_
      calc (A+y)*ω ≤ (A*2)*ω := mul_le_mul_left (by rw [← one_add_one_eq_two,mul_add,mul_one]; exact add_le_add_right yA A) _
        _ = A*ω := by rw [mul_assoc]; congr 1; exact_mod_cast natCast_mul_omega0 (n:=2) (by decide)
  have := Adds.point (s:=[.letter x]) (t:=[.letter y,.back 0]) (x:=(x+y)*ω^(ω:O)) (by simp) h ?_
  · simpa using this
  · have w : IsLUB (Set.range fun m : ℕ => ((m+1:ℕ):O)) ω := by
      constructor
      · rintro _ ⟨m,rfl⟩; exact (natCast_lt_omega0 _).le
      · intro z hz
        refine omega0_le.mpr fun m => ?_
        exact (Nat.cast_le.mpr (Nat.le_succ m)).trans (hz ⟨m,rfl⟩)
    rcases eq_or_ne (x+y) 0 with e|e
    · simp only [e,zero_mul,Set.range_const]; exact isLUB_singleton
    · have := ((isNormal_mul_right (pos_iff_ne_zero.mpr e)).comp (isNormal_opow one_lt_omega0)).map_isLUB w (Set.range_nonempty _)
      rwa [← Set.range_comp] at this

/-! ## Written blocks with their ranks -/

mutual
/-- **The written blocks of level n with their ranks.** The block of C has the rank C. For P, the jump with the number n, the position P and the coefficient Q,
and a list of items, let p and q be the ranks of P and Q, G = `F_n[p,q]`, o the least index with G(o) > p, and y what the items add: the rank is G(o+y). -/
inductive WRank : ℕ → Tape → O → Prop
  | start (n : ℕ) : WRank n cBlock coreBound
  | up {n : ℕ} {U : Tape} {x : O} : WRank (n+1) U x → WRank n U x
  | step {n : ℕ} {P Q W : Tape} {ss : List ℕ} {l : List Item} {p q o y : O} : WRank n P p → WRank n Q q →
      IRank n P Q (next (P ++ jump n P Q (next P))) W ss l → Adds l y → IsLeast {o | p < level p (stage εF n) q o} o →
      WRank n (P ++ jump n P Q (next P) ++ W) (level p (stage εF n) q (o+y))
/-- The lists of items of `Items`, with their starts in order and with what they are: a letter with its rank, or a pointer to item i. -/
inductive IRank : ℕ → Tape → Tape → ℕ → Tape → List ℕ → List Item → Prop
  | nil (n : ℕ) (P Q : Tape) (j : ℕ) : IRank n P Q j [] [] []
  | letter {n : ℕ} {P Q : Tape} {j : ℕ} {W X : Tape} {ss : List ℕ} {l : List Item} {r : O} : IRank n P Q j W ss l → WRank n X r →
      IRank n P Q j (W ++ (jump n P Q (j+W.length) ++ place (j+W.length) (j+W.length+(jump n P Q (j+W.length)).length) X))
        (ss ++ [j+W.length]) (l ++ [.letter r])
  | point {n : ℕ} {P Q : Tape} {j i p : ℕ} {W : Tape} {ss : List ℕ} {l : List Item} : IRank n P Q j W ss l → ss[i]? = some p →
      IRank n P Q j (W ++ [link p (j+W.length)]) (ss ++ [j+W.length]) (l ++ [.back i])
end

variable {U V W P Q X : Tape} {S : ℕ → Tape} {ss : List ℕ} {K : ℕ → Tape}

/-- From words to items, with ranks. -/
theorem word_irank (sg : BOPath.Above.Product.Segment S) (hS : ∀ i > 3, S i = jump n P Q i) (h : 4 < j)
    (hK : ∀ i < d, WRank n (K i) (ρ i)) (w : List ℕ) : Allowed (lower d w) →
    ∃ ss, IRank n P Q j (body j (lets S j d K) d w) ss (itemsOf d ρ w) ∧ ss.length = w.length ∧
      ∀ i < w.length, ss[i]? = some (j+width (lets S j d K) d (w.take i)) := by
  induction w using List.reverseRecOn with
  | nil => exact fun _ => ⟨[],.nil _ _ _ _,rfl,fun i l => absurd l (Nat.not_lt_zero _)⟩
  | append_singleton w p ih =>
    intro a
    have a' : Allowed (lower d w) := by
      intro i l
      have := a i (by simp only [lower,List.length_map,List.length_append] at l ⊢; omega)
      have l' : i < (List.map (low d) w).length := l
      simpa only [lower,List.map_append,List.getElem_append_left l'] using this
    obtain ⟨ss,I,e,m⟩ := ih a'
    refine ⟨ss ++ [j+(body j (lets S j d K) d w).length],?_,by simp [e],?_⟩
    · rw [body_snoc,itemsOf_cat]
      by_cases l : p < d
      · rw [emit_letter sg hS h l,← body_len (o:=j),show itemsOf d ρ [p] = [.letter (ρ p)] by simp [itemsOf,l]]
        exact I.letter (hK p l)
      · rw [emit_point (by omega) l,← body_len (o:=j),show itemsOf d ρ [p] = [.back (p-d)] by simp [itemsOf,l]]
        refine I.point (m _ ?_)
        have := a w.length (by simp [lower])
        simp only [lower,List.map_append,List.map_cons,List.map_nil,low,if_neg l] at this
        rw [List.getElem_append_right (by simp)] at this
        simp at this
        omega
    · intro i l
      rw [List.length_append,List.length_singleton] at l
      rcases (Nat.lt_succ_iff_lt_or_eq.mp l) with q|rfl
      · rw [List.take_append_of_le_length q.le,List.getElem?_append_left (by omega)]; exact m i q
      · rw [List.take_left,← e,List.getElem?_concat_length,body_len]

/-- From items to words, with ranks: the items are those of a word, in order. -/
structure FitsR (S : ℕ → Tape) (R : Mixed → Tape) (G : Mixed → O) (j N : ℕ) (K : ℕ → Mixed) (c : ℕ → Option ℕ) (W : Tape) (ss : List ℕ) (l : List Item) : Prop where
  fits : Fits S R j N K c W []
  len : ss.length = N
  starts : ∀ i < N, ∀ (K' : ℕ → Mixed) (c' : ℕ → Option ℕ), (∀ i < N, K' i = K i ∧ c' i = c i) → ∀ d ≥ N,
      ss[i]? = some (j+width (lets S j d fun i => R (K' i)) d ((List.range i).map (code d c')))
  items : l = (List.range N).map fun i => match c i with | none => .letter (G (K i)) | some a => .back a

variable {R : Mixed → Tape} {G : Mixed → O} {N : ℕ} {M : ℕ → Mixed} {c : ℕ → Option ℕ}

theorem FitsR.nil : FitsR S R G j 0 (fun _ => .seed) (fun _ => none) [] [] [] :=
  ⟨.nil,rfl,fun _ l => absurd l (Nat.not_lt_zero _),rfl⟩

theorem FitsR.snoc {g : Mixed} {o : Option ℕ} {Y : Tape} {ss' : List ℕ} (I : FitsR S R G j N M c W ss l)
    (H : Fits S R j (N+1) (Function.update M N g) (Function.update c N o) (W ++ Y) ss') :
    FitsR S R G j (N+1) (Function.update M N g) (Function.update c N o) (W ++ Y) (ss ++ [j+W.length])
      (l ++ [match o with | none => .letter (G g) | some a => .back a]) := by
  have low : ∀ (K' : ℕ → Mixed) (c' : ℕ → Option ℕ), (∀ i < N+1, K' i = Function.update M N g i ∧ c' i = Function.update c N o i) →
      ∀ i < N, K' i = M i ∧ c' i = c i := by
    intro K' c' g i m
    have := g i (by omega)
    rwa [Function.update_of_ne (by omega),Function.update_of_ne (by omega)] at this
  refine ⟨⟨H.legal,H.less,H.rows,fun _ h => absurd h List.not_mem_nil⟩,by simp [I.len],?_,?_⟩
  · intro i li K' c' g d l
    rcases (Nat.lt_succ_iff_lt_or_eq.mp li) with q|rfl
    · rw [List.getElem?_append_left (by rw [I.len]; exact q)]
      exact I.starts i q K' c' (low K' c' g) d (by omega)
    · rw [← body_len (o:=j),I.fits.rows K' c' (low K' c' g) d (by omega)]
      have := I.len
      subst this
      exact List.getElem?_concat_length
  · rw [List.range_succ,List.map_append,List.map_singleton,I.items,Function.update_self,Function.update_self]
    congr 1
    swap
    · cases o <;> rfl
    refine List.map_congr_left fun i m => ?_
    have := List.mem_range.mp m
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

theorem FitsR.letter (sg : BOPath.Above.Product.Segment S) (hS : ∀ i > 3, S i = jump n P Q i) (h : 4 < j)
    {q : Mixed} (hq : q.legal) (I : FitsR S R G j N M c W ss l) : FitsR S R G j (N+1) (Function.update M N q) (Function.update c N none)
      (W ++ (jump n P Q (j+W.length) ++ place (j+W.length) (j+W.length+(jump n P Q (j+W.length)).length) (R q)))
      (ss ++ [j+W.length]) (l ++ [.letter (G q)]) := I.snoc (I.fits.letter sg hS h hq)

theorem FitsR.point {p : ℕ} (h : 4 < j) (I : FitsR S R G j N M c W ss l) (hp : ss[i]? = some p) :
    FitsR S R G j (N+1) (Function.update M N .seed) (Function.update c N (some i)) (W ++ [link p (j+W.length)]) (ss ++ [j+W.length]) (l ++ [.back i]) := by
  have la : i < N := by rw [← I.len]; exact (List.getElem?_eq_some_iff.mp hp).1
  refine I.snoc (o:=some i) (I.fits.snoc (q:=.seed) trivial (fun _ e => by cases e; exact la) fun K' c' g g1 g2 d l wl => ?_)
  have ea := Option.some.inj (hp.symm.trans (I.starts i la K' c' g d (by omega)))
  rw [show code d c' N = d+i by rw [code,g2],emit_point (by omega) (by omega),wl,addr,Nat.add_sub_cancel_left,
    ← List.map_take,List.take_range,min_eq_left la.le,← ea]

noncomputable abbrev rk (n : ℕ) (p : Mixed) : O := p.rank (stage εF n)

/-- The rank of a move: `F_n[p,q](o+y)`, where y is the amount of the word. -/
theorem move_rank {p q : Mixed} {d : ℕ} {kids : Fin d → Mixed} {w : List ℕ} (h : (Mixed.move p q d kids w).legal) (hρ : ∀ i (l : i < d), ρ i = rk n (kids ⟨i,l⟩)) :
    rk n (.move p q d kids w) = level (rk n p) (stage εF n) (rk n q) (offset (level (rk n p) (stage εF n) (rk n q)) (rk n p) + amount ρ d w) := by
  have g := support epsilon_jump n
  rw [rk,Mixed.move_eq (Mixed.exact g q h.2.1) (fun i => Mixed.exact g _ (h.2.2.1 i)),sectionAfter]
  congr 2
  unfold amount
  congr 1
  funext i
  simp only [rates,Function.comp_apply,PointerCover.Stack.Diagram.fill]
  split
  next l => rw [hρ i l]; rfl
  next => rfl

theorem least_offset (n : ℕ) (p q : O) : IsLeast {o | p < level p (stage εF n) q o} (offset (level p (stage εF n) q) p) :=
  offset_spec (BOPath.Above.Product.level_normal (support epsilon_jump n).normal (support epsilon_jump n).eps p q) p

theorem wrank_of (p : Mixed) : ∀ n, p.legal → WRank n (p.rows (st n)) (rk n p) := by
  induction p with
  | seed => exact fun n _ => .start n
  | raise t ih => intro n l; rw [Mixed.rows,lifted_up,rk,Mixed.rank_raise,← stage_succ]; exact .up (ih (n+1) l)
  | move p q d kids w a b k =>
    rintro n ll
    obtain ⟨lp,lq,lk,lw⟩ := ll
    have hS : ∀ i > 3, inscribe (atBlock (p.rows (st n))) (q.rows (st n)) (st n) i = jump n (p.rows (st n)) (q.rows (st n)) i :=
      fun i h => jump_eq h n _ _
    let K : ℕ → Tape := fun i => if h : i < d then (kids ⟨i,h⟩).rows (st n) else []
    let ρ : ℕ → O := fun i => if h : i < d then rk n (kids ⟨i,h⟩) else 0
    have hK : ∀ i < d, WRank n (K i) (ρ i) := by
      intro i l; simp only [K,ρ,dif_pos l]; exact k ⟨i,l⟩ n (lk _)
    have hs := next_gt (p.rows (st n))
    have hj : 4 < next (p.rows (st n) ++ jump n (p.rows (st n)) (q.rows (st n)) (next (p.rows (st n)))) := by
      have := jump_pos (next (p.rows (st n))) n (p.rows (st n)) (q.rows (st n))
      rw [next_eq,BOPath.Above.Product.slot_eq,List.length_append]; omega
    obtain ⟨ss,I,_⟩ := word_irank (jumps_at lp lq n) hS hj hK w lw
    have e := WRank.step (a n lp) (b n lq) I ((adds_iff lw).mpr rfl) (least_offset n _ _)
    rw [move_rank (ρ:=ρ) ⟨lp,lq,lk,lw⟩ (fun i l => dif_pos l)]
    rw [Mixed.rows,PointerCover.Stack.Diagram.following,PointerCover.Stack.Diagram.baseStep]
    rw [PointerCover.Stack.indexed,PointerCover.Stack.build,← next_eq,hS _ hs,← next_eq]
    have f : (fun i : Fin d => K i) = fun i => (kids i).rows (st n) := by funext i; simp only [K,dif_pos i.2]
    unfold lets at e
    rw [f] at e
    exact e

theorem wrank_block : WRank n U x → ∃ p : Mixed, p.legal ∧ p.rows (st n) = U ∧ x = rk n p := by
  intro h
  refine WRank.rec (motive_1 := fun n U x _ => ∃ p : Mixed, p.legal ∧ p.rows (st n) = U ∧ x = rk n p)
    (motive_2 := fun n P Q j W ss l _ => ∀ p q : Mixed, p.legal → q.legal → p.rows (st n) = P → q.rows (st n) = Q → 4 < j →
      ∃ N M c, FitsR (inscribe (atBlock P) Q (st n)) (fun p => p.rows (st n)) (rk n) j N M c W ss l)
    ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun n => ⟨.seed,trivial,rfl,rfl⟩
  · rintro n U x _ ⟨p,l,e,r⟩
    exact ⟨.raise p,l,by rw [Mixed.rows,lifted_up,e],by rw [r,rk,rk,Mixed.rank_raise,← stage_succ]⟩
  · rintro n P Q W ss l p' q' o y _ _ _ ad le ⟨p,lp,rfl,rfl⟩ ⟨q,lq,rfl,rfl⟩ I
    have hs := next_gt (p.rows (st n))
    have hj : 4 < next (p.rows (st n) ++ jump n (p.rows (st n)) (q.rows (st n)) (next (p.rows (st n)))) := by
      have := jump_pos (next (p.rows (st n))) n (p.rows (st n)) (q.rows (st n))
      rw [next_eq,BOPath.Above.Product.slot_eq,List.length_append]; omega
    obtain ⟨N,M,c,I⟩ := I p q lp lq rfl rfl hj
    have lw : Allowed (lower N ((List.range N).map (code N c))) := by
      intro i l
      have l' : i < N := by simpa [lower] using l
      simp only [lower,List.getElem_map,List.getElem_range,low,code]
      cases e : c i with
      | none => exact .inl (if_pos l')
      | some a =>
        have := I.fits.less i l' a e
        refine .inr ?_
        dsimp only
        rw [if_neg (by omega)]; omega
    have ll : (Mixed.move p q N (fun i => M i) ((List.range N).map (code N c))).legal := ⟨lp,lq,fun i => I.fits.legal i,lw⟩
    refine ⟨_,ll,?_,?_⟩
    · rw [Mixed.rows,PointerCover.Stack.Diagram.following,PointerCover.Stack.Diagram.baseStep]
      rw [PointerCover.Stack.indexed,PointerCover.Stack.build,← next_eq,jump_eq hs,← next_eq]
      congr 1
      exact I.fits.rows M c (fun _ _ => ⟨rfl,rfl⟩) N le_rfl
    · have il : l = itemsOf N (fun i => rk n (M i)) ((List.range N).map (code N c)) := by
        rw [I.items,itemsOf,List.map_map]
        refine List.map_congr_left fun i m => ?_
        have := List.mem_range.mp m
        simp only [Function.comp_apply,code]
        cases c i with
        | none => simp [this]
        | some a => simp
      rw [il,adds_iff lw] at ad
      rw [move_rank (ρ:=fun i => rk n (M i)) ll (fun _ _ => rfl),← ad,le.unique (least_offset n _ _)]
  · exact fun n P Q j p q _ _ _ _ _ => ⟨_,_,_,FitsR.nil⟩
  · rintro n P Q j W X ss l r _ _ I ⟨t,lr,rfl,rfl⟩ p q lp lq rfl rfl hj
    obtain ⟨N,M,c,I⟩ := I p q lp lq rfl rfl hj
    exact ⟨_,_,_,I.letter (jumps_at lp lq n) (fun i h => jump_eq h n _ _) hj lr⟩
  · rintro n P Q j i a W ss l _ ha I p q lp lq e1 e2 hj
    obtain ⟨N,M,c,I⟩ := I p q lp lq e1 e2 hj
    exact ⟨_,_,_,I.point hj ha⟩

/-- **The rank by the rules is the value that `describe` computes.** -/
theorem written_rank : WRank 0 U x ↔ ∃ u, describe (epsStep 5) (stem ++ U) = some u ∧ x = u.val εF := by
  rw [stem_eq]
  constructor
  · intro h
    obtain ⟨p,l,rfl,rfl⟩ := wrank_block h
    exact ⟨_,Mixed.Normal.describe_out epsilon_jump l,(Mixed.Normal.form_data epsilon_jump p).2.2.symm⟩
  · rintro ⟨u,h,rfl⟩
    obtain ⟨p,k,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨l,e⟩ := Mixed.Parse.decoded epsilon_jump.toSegment k
    obtain rfl := List.append_cancel_left (show _ ++ p.rows (st 0) = _ from e)
    rw [(Mixed.Normal.form_data epsilon_jump p).2.2]
    exact wrank_of p 0 l

/-- **On the written blocks the rules give the rank of section 1**, and only on them. -/
theorem wrank_iff : WRank 0 U x ↔ Written 0 U ∧ PlainRank (stem ++ U) x := by
  rw [written_rank,written_iff]
  constructor
  · rintro ⟨u,h,rfl⟩
    have d := Mixed.Normal.describe_in epsilon_jump h
    exact ⟨by rw [h]; rfl,(plainRank_iff (valid_iff.mpr d.1)).mpr d.2.1⟩
  · rintro ⟨h,r⟩
    obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp h
    have d := Mixed.Normal.describe_in epsilon_jump h
    exact ⟨u,h,Raw.hasRankRaw_unique ((plainRank_iff (valid_iff.mpr d.1)).mp r) d.2.1⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.adds_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.adds_closed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.written_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.wrank_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.adds_first
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.adds_example
