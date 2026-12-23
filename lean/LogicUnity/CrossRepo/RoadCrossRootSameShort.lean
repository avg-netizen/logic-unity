import LogicUnity.CrossRepo.RoadCrossRootSameTwo

/-!
# CROSS-ROOT: the shortest list of rows with a given rank

`canon n r` writes the counts `cvN n r` out again as a list of rows. It has the exponent of `r`, is a sublist of `r`, is
sorted, and is the only shortest list with this exponent. `rows_short` states this for the ranks of tapes.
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
/-- The list of rows with the given counts, from the start `i` outwards. -/
def blk : ℕ → List ℕ → List ℕ
  | _, [] => []
  | i, c::cs => List.replicate c i ++ blk (i+1) cs

/-- The reduced list of rows. -/
def canon (n : ℕ) (r : List ℕ) : List ℕ := blk 0 (cvN n r)

theorem blk_append : ∀ (i : ℕ) (a b : List ℕ), blk i (a ++ b) = blk i a ++ blk (i+a.length) b
  | i, [], b => rfl
  | i, c::a, b => by
    rw [List.cons_append,blk,blk,blk_append (i+1) a b,List.append_assoc,List.length_cons,
      show i+1+a.length = i+(a.length+1) by omega]

theorem blk_map : ∀ (i : ℕ) (cs : List ℕ), blk (i+1) cs = (blk i cs).map (·+1)
  | _, [] => rfl
  | i, c::cs => by rw [blk,blk,List.map_append,List.map_replicate,blk_map (i+1) cs]

theorem blk_mem : ∀ {i : ℕ} {cs : List ℕ} {t : ℕ}, t ∈ blk i cs → i ≤ t ∧ t < i+cs.length
  | _, [], _, h => by cases h
  | i, c::cs, t, h => by
    rw [blk] at h
    rw [List.length_cons]
    rcases List.mem_append.mp h with h|h
    · have := List.eq_of_mem_replicate h; omega
    · have := blk_mem h; omega

theorem blk_sorted : ∀ (i : ℕ) (cs : List ℕ), (blk i cs).Pairwise (· ≤ ·)
  | _, [] => List.Pairwise.nil
  | i, c::cs => by
    rw [blk,List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (.inr le_rfl),blk_sorted (i+1) cs,fun a ha b hb => ?_⟩
    have := List.eq_of_mem_replicate ha
    have := blk_mem hb
    omega

theorem split_map : ∀ l : List ℕ, splitR (l.map (·+1)) = (0,l)
  | [] => rfl
  | t::l => by rw [List.map_cons,splitR,split_map l,if_pos rfl]

theorem split_blk (l : List ℕ) : ∀ c : ℕ, splitR (List.replicate c 0 ++ l.map (·+1)) = (c,l)
  | 0 => by rw [List.replicate_zero,List.nil_append,split_map]
  | c+1 => by rw [List.replicate_succ,List.cons_append,splitR,split_blk l c]

/-- The counts of a list written out from counts. -/
theorem cvE_blk : ∀ (n : ℕ) (cs : List ℕ), cs.length = n+1 → cvE n (blk 0 cs) = cs
  | 0, [c], _ => by rw [blk,blk_map,cvE,split_blk]
  | n+1, c::cs, h => by
    rw [blk,blk_map,cvE,split_blk,cvE_blk n cs (by simpa using h)]
  | 0, [], h => by cases h
  | 0, _::_::_, h => by simp at h
  | _+1, [], h => by cases h

theorem cvN_blk (n : ℕ) (cs : List ℕ) (h : cs.length = n+2) : cvN n (blk 0 cs) = cs := by
  rcases List.eq_nil_or_concat cs with rfl|⟨es,u,rfl⟩
  · cases h
  rw [List.concat_eq_append] at h ⊢
  have le : es.length = n+1 := by simpa using h
  have e : blk 0 (es ++ [u]) = blk 0 es ++ List.replicate u (n+1) := by
    rw [blk_append,blk,blk,List.append_nil,le,Nat.zero_add]
  have q : blk 0 es = [] ∨ ∃ k t, t ≤ n ∧ blk 0 es = k ++ [t] := by
    rcases List.eq_nil_or_concat (blk 0 es) with q|⟨k,t,q⟩
    · exact .inl q
    · rw [List.concat_eq_append] at q
      have m : t ∈ blk 0 es := by rw [q]; exact List.mem_append_right _ (List.mem_singleton_self _)
      have := blk_mem m
      exact .inr ⟨k,t,by omega,q⟩
  rw [e,cvN,outS_eq q u,cvE_blk n es le]

theorem cvN_canon (n : ℕ) (r : List ℕ) : cvN n (canon n r) = cvN n r := cvN_blk n _ (cvN_len n r)

theorem canon_canon (n : ℕ) (r : List ℕ) : canon n (canon n r) = canon n r := by
  rw [canon,cvN_canon]; rfl

theorem split_sub : ∀ l : List ℕ, (List.replicate (splitR l).1 0 ++ (splitR l).2.map (·+1)).Sublist l
  | [] => List.Sublist.refl _
  | 0::l => by
    rw [splitR]
    change (List.replicate ((splitR l).1+1) 0 ++ _).Sublist _
    rw [List.replicate_succ,List.cons_append]
    exact (split_sub l).cons_cons 0
  | (t+1)::l => by
    have q := split_sub l
    rw [splitR]
    split
    next z =>
      rw [z] at q
      exact List.Sublist.cons_cons (t+1) q
    · exact q.cons _

theorem cvE_sub : ∀ (n i : ℕ) (l : List ℕ), (blk i (cvE n l)).Sublist (l.map (·+i))
  | n, i, l => by
    have q := (split_sub l).map (·+i)
    rw [List.map_append,List.map_replicate,Nat.zero_add,List.map_map] at q
    cases n with
    | zero =>
      rw [cvE,blk,blk]
      exact (List.Sublist.append_left (List.nil_sublist _) _).trans q
    | succ n =>
      rw [cvE,blk]
      refine (List.Sublist.append_left (cvE_sub n (i+1) (splitR l).2) _).trans ?_
      have e : (splitR l).2.map (·+(i+1)) = (splitR l).2.map ((·+i) ∘ (·+1)) :=
        List.map_congr_left fun a _ => by simp only [Function.comp]; omega
      rw [e]; exact q

theorem outS_back (n : ℕ) (r : List ℕ) : r = (outS n r).1 ++ List.replicate (outS n r).2 (n+1) := by
  have e : r.reverse.takeWhile (· == n+1) = List.replicate (outS n r).2 (n+1) :=
    List.eq_replicate_iff.mpr ⟨rfl,fun b hb => by simpa using List.mem_takeWhile_imp hb⟩
  have q := congrArg List.reverse (List.takeWhile_append_dropWhile (p:=(· == n+1)) (l:=r.reverse))
  rw [List.reverse_append,List.reverse_reverse,e,List.reverse_replicate] at q
  exact q.symm

/-- **The reduced list arises by deleting rows.** -/
theorem canon_sub (n : ℕ) (r : List ℕ) : (canon n r).Sublist r := by
  have q := cvE_sub n 0 (outS n r).1
  rw [show ((·+0) : ℕ → ℕ) = id from rfl,List.map_id] at q
  have e : canon n r = blk 0 (cvE n (outS n r).1) ++ List.replicate (outS n r).2 (n+1) := by
    rw [canon,cvN,blk_append,blk,blk,List.append_nil,cvE_len,Nat.zero_add]
  rw [e]
  conv_rhs => rw [outS_back n r]
  exact List.Sublist.append_right q _

/-- Equal exponents are equal counts, and equal reduced lists. -/
theorem rowOrd_eq_iff (n z : ℕ) (r r' : List ℕ) : rowOrd n z r = rowOrd n z r' ↔ canon n r = canon n r' := by
  have irr : ∀ x : NONote, NONote.cmp x x ≠ .lt := fun x h => by
    have q := NONote.cmp_compares x x
    rw [h] at q
    exact absurd (show x.repr < x.repr from q) (lt_irrefl _)
  constructor
  · intro h
    have a : cvN n r = cvN n r' := by
      cases e : lexB (cvN n r) (cvN n r') with
      | true => exact absurd ((rowOrd_lt_iff n z r r').mpr e) (by rw [h]; exact irr _)
      | false =>
        rcases lexB_total (by rw [cvN_len,cvN_len]) e with e|e
        · exact e
        · exact absurd ((rowOrd_lt_iff n z r' r).mpr e) (by rw [h]; exact irr _)
    rw [canon,canon,a]
  · intro h
    have a : cvN n r = cvN n r' := by rw [← cvN_canon n r,h,cvN_canon]
    have q := NONote.cmp_compares (rowOrd n z r) (rowOrd n z r')
    cases e : NONote.cmp (rowOrd n z r) (rowOrd n z r') with
    | eq => rw [e] at q; exact q
    | lt =>
      have l := (rowOrd_lt_iff n z r r').mp e
      rw [a] at l
      exact absurd ((rowOrd_lt_iff n z r' r').mpr l) (irr _)
    | gt =>
      rw [e] at q
      have q : (rowOrd n z r').repr < (rowOrd n z r).repr := q
      have l : NONote.cmp (rowOrd n z r') (rowOrd n z r) = .lt := by
        have q' := NONote.cmp_compares (rowOrd n z r') (rowOrd n z r)
        cases e' : NONote.cmp (rowOrd n z r') (rowOrd n z r) with
        | lt => rfl
        | eq => rw [e'] at q'; have q' : rowOrd n z r' = rowOrd n z r := q'; rw [q'] at q; exact absurd q (lt_irrefl _)
        | gt =>
          rw [e'] at q'
          exact absurd (q.trans (show (rowOrd n z r).repr < (rowOrd n z r').repr from q')) (lt_irrefl _)
      have l := (rowOrd_lt_iff n z r' r).mp l
      rw [a] at l
      exact absurd ((rowOrd_lt_iff n z r' r').mpr l) (irr _)

theorem rowOrd_canon (n z : ℕ) (r : List ℕ) : rowOrd n z (canon n r) = rowOrd n z r :=
  (rowOrd_eq_iff n z _ _).mpr (canon_canon n r)

/-- **The only shortest list**: any list with the same exponent contains the reduced one, so it is at least as
long, and equal to it if it is not longer. -/
theorem canon_short {n z : ℕ} {r r' : List ℕ} (h : rowOrd n z r' = rowOrd n z r) :
    (canon n r).Sublist r' ∧ (canon n r).length ≤ r'.length ∧
      (r'.length ≤ (canon n r).length → r' = canon n r) := by
  have q := canon_sub n r'
  rw [(rowOrd_eq_iff n z r' r).mp h] at q
  exact ⟨q,q.length_le,fun l => (q.eq_of_length_le l).symm⟩

/-- A list is reduced exactly if it is sorted and has no target beyond the outermost start. -/
theorem canon_iff (n : ℕ) (r : List ℕ) : canon n r = r ↔ r.Pairwise (· ≤ ·) ∧ ∀ t ∈ r, t ≤ n+1 := by
  constructor
  · intro h
    rw [← h]
    refine ⟨blk_sorted 0 _,fun t m => ?_⟩
    have := blk_mem m
    rw [cvN_len] at this
    omega
  · rintro ⟨s,b⟩
    have key : ∀ (m i : ℕ) (r : List ℕ), r.Pairwise (· ≤ ·) → (∀ t ∈ r, i ≤ t ∧ t < i+m) →
        ∃ cs : List ℕ, cs.length = m ∧ blk i cs = r := by
      intro m
      induction m with
      | zero =>
        intro i r _ h
        cases r with
        | nil => exact ⟨[],rfl,rfl⟩
        | cons t r => have := h t List.mem_cons_self; omega
      | succ m ih =>
        intro i r s h
        induction r with
        | nil =>
          obtain ⟨cs,l,e⟩ := ih (i+1) [] List.Pairwise.nil (fun _ m => by cases m)
          exact ⟨0::cs,by rw [List.length_cons,l],by rw [blk,e]; rfl⟩
        | cons t r ihr =>
          have s' := List.pairwise_cons.mp s
          have ht := h t List.mem_cons_self
          by_cases e : t = i
          · subst e
            obtain ⟨cs,l,e⟩ := ihr s'.2 (fun u m => h u (List.mem_cons_of_mem _ m))
            cases cs with
            | nil => cases l
            | cons c cs =>
              exact ⟨(c+1)::cs,l,by rw [blk,List.replicate_succ,List.cons_append]; rw [blk] at e; rw [e]⟩
          · obtain ⟨cs,l,e⟩ := ih (i+1) (t::r) s (fun u m => by
              have hu := h u m
              rcases List.mem_cons.mp m with rfl|m
              · omega
              · have := s'.1 u m; omega)
            exact ⟨0::cs,by rw [List.length_cons,l],by rw [blk,e]; rfl⟩
    obtain ⟨cs,l,e⟩ := key (n+2) 0 r s (fun t m => by have := b t m; omega)
    rw [← e,canon,cvN_blk n cs l]

/-- **Ranks of tapes.** Over a described base and word, two lists of rows after a row to the cut give the same rank
exactly if their reduced lists agree. In particular the reduced list gives the rank of the given one. -/
theorem rows_short {B : Tr} {s : Sp} {w : Wd} {p : List Dir} {D : Desc} {k : SKey} {c : Cnf} {m : ℕ × ℕ}
    (hB : B.desc = some D) (hk : s.key = some k) (hd : w.dS p = some m) (hc : w.inc D k = some c)
    (ne : c.isEmpty ≠ true) : ∃ (L : ℕ → Lvl), (∀ j, w.mkpos p j = (opens m.1 L j).getD 0 0) ∧
      ∃ T : List ℕ → Pat, (∀ r, T r = B.rows ++ (w.den (slot B.rows) ++ poR (opens m.1 L (slot B.rows))
          ((0::r).map .inl) (slot B.rows+(w.den (slot B.rows)).length))) ∧
        ∀ r r' : List ℕ, (∀ t ∈ r, t ≤ m.1+1) → (∀ t ∈ r', t ≤ m.1+1) →
          ∃ a a' : O, Block (T r) a ∧ Block (T r') a' ∧ (a = a' ↔ canon m.1 r = canon m.1 r') := by
  obtain ⟨L,b,l,_,pe,all⟩ := rows_rank hB hk hd hc ne
  refine ⟨L,pe,_,fun _ => rfl,fun r r' h h' => ⟨_,_,all r h,all r' h',?_⟩⟩
  rw [← rowOrd_eq_iff m.1 m.2]
  constructor
  · intro e
    have q := NONote.cmp_compares (rowOrd m.1 m.2 r) (rowOrd m.1 m.2 r')
    cases x : NONote.cmp (rowOrd m.1 m.2 r) (rowOrd m.1 m.2 r') with
    | eq => rw [x] at q; exact q
    | lt => exact absurd e (ne_of_lt ((rows_lt_iff hk ne _ _).mpr x))
    | gt =>
      rw [x] at q
      have q : (rowOrd m.1 m.2 r').repr < (rowOrd m.1 m.2 r).repr := q
      refine absurd e (ne_of_gt ?_)
      rw [(s.jumps hk).2.normal.strictMono.lt_iff_lt,add_lt_add_iff_left,mul_lt_mul_iff_right₀ (val_pos_ne ne),
        opow_lt_opow_iff_right one_lt_omega0]
      exact q
  · intro e; rw [e]

/-- Examples. -/
theorem canon_ex : canon 2 [1,2,0,2,1,2,3] = [0,1,2,3] ∧ canon 2 [1,1,3] = [1,1,3] ∧ canon 2 [3,3,2] = [2] ∧
    canon 0 [1,0,1,1] = [0,1,1] := by decide

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
