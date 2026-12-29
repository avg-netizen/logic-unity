import LogicUnity.CrossRepo.DotRankLeftwardHeightBand
import LogicUnity.Lanes.AstraA2.Descent
import LogicUnity.CrossRepo.RoadRankCSix

/-! # Exact ranks at each positive matrix height

Double column positions, appending a singleton pointing to each original
column. The singletons provide arbitrary stacks of the last column.
Every copy brings the singletons along, without a new row of parents.
-/
namespace LogicUnity.CrossRepo.CodexMatrixDec
open ParentMatrix RoadMatrixCovers MatrixTape Relation Ordinal DotRankGoodMatrix
open LogicUnity.TrackA
open LogicUnity.TrackA.Raw hiding sh
open RawMacroLeaves RawBLPWellFormed
open PatMat (StdLt Mx Std)

def pairs (n : ℕ) : Mat → Mat
  | [] => []
  | L :: S => L.map (2 * ·) :: [2*n] :: pairs (n+1) S

@[simp] theorem pairs_len (n : ℕ) (S : Mat) : (pairs n S).length = 2*S.length := by
  induction S generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [pairs, ih]; omega

theorem pairs_append (n : ℕ) (S T : Mat) :
    pairs n (S ++ T) = pairs n S ++ pairs (n + S.length) T := by
  induction S generalizing n with
  | nil => simp [pairs]
  | cons _ _ ih => simp [pairs, ih, Nat.add_assoc, Nat.add_comm 1]

theorem pairs_get (n : ℕ) (S : Mat) (j : ℕ) (hj : j < S.length) :
    (pairs n S).getD (2*j) [] = (S.getD j []).map (2 * ·) ∧
    (pairs n S).getD (2*j+1) [] = [2*(n+j)] ∧
    (pairs n S).drop (2*j+1) = [2*(n+j)] :: pairs (n+j+1) (S.drop (j+1)) := by
  induction S generalizing n j with
  | nil => simp at hj
  | cons L S ih =>
    cases j with
    | zero => simp [pairs]
    | succ j =>
      have t := ih (n+1) j (by simpa using hj)
      simpa [pairs, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 1, List.getD_eq_getElem?_getD] using t

theorem pair_par (S : Mat) (k j : ℕ) (hj : j < S.length) :
    par (pairs 0 S) k (2*j) = (par S k j).map (2 * ·) := by
  rw [par, (pairs_get 0 S j hj).1, List.getElem?_map]; rfl

theorem good_pairs {S : Mat} (g : Good S) : Good (pairs 0 S) := by
  have up : ∀ {k p j}, Anc S k p j → Anc (pairs 0 S) k (2*p) (2*j) := by
    intro k p j hj
    induction hj with
    | single e => exact .single (by rw [pair_par _ _ _ (lt_of_par e), e]; rfl)
    | tail _ e ih => exact ih.tail (by rw [pair_par _ _ _ (lt_of_par e), e]; rfl)
  have split : ∀ i, i < (pairs 0 S).length → ∃ j < S.length, i = 2*j ∨ i = 2*j+1 :=
    fun i hi => ⟨i/2, by simp at hi; omega, by omega⟩
  constructor
  · intro k i p e
    obtain ⟨j,hj,rfl|rfl⟩ := split i (lt_of_par e)
    · rw [pair_par _ _ _ hj] at e
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp e
      have := g.left _ _ _ hq
      omega
    · rw [par, (pairs_get 0 S j hj).2.1] at e
      cases k <;> simp at e
      omega
  · intro k i p e
    obtain ⟨j,hj,rfl|rfl⟩ := split i (lt_of_par e)
    · rw [pair_par _ _ _ hj] at e
      obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp e
      exact up (g.nest _ _ _ hq)
    · rw [par, (pairs_get 0 S j hj).2.1] at e; simp at e

theorem pairs_bound {h : ℕ} (h1 : 1 ≤ h) {S : Mat} (b : ∀ L ∈ S, L.length ≤ h)
    (n : ℕ) : ∀ L ∈ pairs n S, L.length ≤ h := by
  induction S generalizing n with
  | nil => simp [pairs]
  | cons L S ih =>
    simp only [List.forall_mem_cons] at b
    simp only [pairs,List.forall_mem_cons,List.length_map,List.length_singleton]
    exact ⟨b.1,h1,ih b.2 _⟩

theorem pairs_shift (S : Mat) (n c d : ℕ) (h : c ≤ n) :
    (pairs n S).map (List.map (sh (2*c) (2*d))) =
    pairs (n+d) (S.map (List.map (sh c d))) := by
  induction S generalizing n with
  | nil => rfl
  | cons L S ih =>
    simp only [pairs, List.map_cons, List.map_map, List.map_nil, List.cons.injEq]
    refine ⟨List.map_congr_left fun i _ => ?_, ?_, ?_⟩
    · simp only [Function.comp, sh]; split_ifs <;> omega
    · rw [sh_ge (by omega)]; simp [Nat.mul_add]
    · rw [ih _ (by omega), show n+1+d = n+d+1 by omega]

theorem pairs_copy {S : Mat} {c : ℕ} (hc : c < S.length) (L : Col) (i : ℕ) :
    copyBlock (pairs 0 S) (L.map (2 * ·)) (2*c) i =
    pairs (S.length + i*(S.length-c)) (copyBlock S L c i) := by
  obtain ⟨get,_,drop⟩ := pairs_get 0 S c hc
  have a : i*(2*S.length-2*c) = 2*(i*(S.length-c)) := by
    rw [← Nat.mul_sub_left_distrib]; ring
  have b : (i+1)*(2*S.length-2*c) = 2*((i+1)*(S.length-c)) := by
    rw [← Nat.mul_sub_left_distrib]; ring
  have e : c + (i+1)*(S.length-c) = S.length + i*(S.length-c) := by
    rw [Nat.succ_mul]; omega
  simp only [copyBlock, pairs, pairs_len, get, drop, Nat.zero_add, a, b, List.length_map,
    List.map_cons, List.map_nil, List.map_append, ← List.map_dropLast, List.map_drop, List.map_map,
    List.cons.injEq, List.append_cancel_right_eq, eq_self, and_true]
  refine ⟨List.map_congr_left fun p _ => ?_, ?_, ?_⟩
  · simp only [Function.comp, sh]; split_ifs <;> omega
  · rw [sh_ge le_rfl]; rw [← Nat.mul_add,e]
  · rw [pairs_shift _ _ _ _ (by omega), show c+1+(i+1)*(S.length-c) = S.length+i*(S.length-c)+1 by omega, List.map_drop]

theorem pairs_expand {S : Mat} {c : ℕ} (hc : c < S.length) (L : Col) (n : ℕ) :
    pairs 0 (expandAt S L c n) =
    expandAt (pairs 0 S) (L.map (2 * ·)) (2*c) n := by
  induction n with
  | zero => simp [expandAt]
  | succ n ih =>
    rw [expandAt_succ, expandAt_succ, pairs_append, ih, Nat.zero_add, expandAt_length hc, pairs_copy hc]

/-- A stack with no height overhead. All copies have identical parents. -/
def copies (S : Mat) (L : Col) (k : ℕ) := S ++ List.replicate (k+1) L

theorem par_copies (S : Mat) (L : Col) {k i : ℕ} (hi : i ≤ k) (r : ℕ) :
    par (copies S L k) r (S.length+i) = L[r]? := by
  rw [copies,par_right]
  simp [par,List.getD_eq_getElem?_getD,show i < k+1 by omega]

theorem good_copies {S : Mat} {L : Col} (g : Good (S ++ [L])) (k : ℕ) : Good (copies S L k) := by
  have eqlow : ∀ r j, j < S.length → par (copies S L k) r j = par (S ++ [L]) r j := fun r j h => by
    rw [copies, par_left _ h, par_left _ h]
  have split : ∀ j, j < (copies S L k).length → j < S.length ∨ ∃ i ≤ k, j = S.length+i := fun j h => by
    simp [copies] at h
    rcases lt_or_ge j S.length with l | l
    · exact .inl l
    · exact .inr ⟨j-S.length, by omega, by omega⟩
  have eqtop : ∀ r, ∀ i ≤ k, par (copies S L k) r (S.length+i) = par (S ++ [L]) r S.length := fun r i hi => by
    rw [par_copies S L hi]
    simp [par]
  constructor
  · intro r j p e
    rcases split j (lt_of_par e) with h | ⟨i,hi,rfl⟩
    · rw [eqlow r j h] at e; exact g.left _ _ _ e
    · rw [eqtop r i hi] at e; have := g.left _ _ _ e; omega
  · intro r j p e
    have old : ∀ {p j}, Anc (S ++ [L]) r p j → j < S.length → Anc (copies S L k) r p j := fun h hj =>
      anc_agree g.left h fun i hi => eqlow r i (by omega)
    rcases split j (lt_of_par e) with h | ⟨i,hi,rfl⟩
    · rw [eqlow _ j h] at e; exact old (g.nest _ _ _ e) h
    · rw [eqtop _ i hi] at e
      cases g.nest _ _ _ e with
      | single e => exact .single ((eqtop r i hi).trans e)
      | tail a e => exact (old a (g.left _ _ _ e)).tail ((eqtop r i hi).trans e)

theorem use_one {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]]))
    (hl : 1 ≤ l.length) (cS : c < S.length) (k : ℕ) :
    ∃ X f, Call X (copies S (l ++ [c]) (k+1)) ∧
      Cover f (copies (S ++ block S l c) ((l ++ [c]).map (sh c (S.length - c))) k) X := by
  let D : Mat := List.replicate (k+1) (l ++ [c])
  let Z : Mat := block S l c ++ List.replicate (k+1) ((l ++ [c]).map (sh c (S.length-c)))
  have next : copies (S ++ block S l c) ((l ++ [c]).map (sh c (S.length-c))) k = S ++ Z := by
    simp only [copies,Z,List.append_assoc]
  have here : copies S (l ++ [c]) (k+1) = (S ++ D) ++ [l ++ [c]] := by
    simp only [copies, D, List.append_assoc]; rw [List.replicate_succ' (n := k+1)]
  have gn := good_copies ((block_step cS).good g) k
  refine ⟨expandAt (S ++ D) (l ++ [c]) c 1, sh S.length D.length, ?_, ?_⟩
  · rw [here]; exact .high _ _ _ (by simp; omega) (by simp)
  have key : sh c ((S ++ D).length-c) = sh S.length D.length ∘ sh c (S.length-c) := by
    funext p
    simp only [Function.comp, List.length_append,sh]
    split_ifs <;> omega
  have fix : (l ++ (S.getD c []).drop l.length).map (sh S.length D.length) =
      (l ++ (S.getD c []).drop l.length) := by
    conv_rhs => rw [← List.map_id (l ++ (S.getD c []).drop l.length)]
    refine List.map_congr_left fun p hp => sh_lt ?_
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp (List.mem_append_left [c] hp)
      exact g.left r S.length p (by
        have t := par_right S [l ++ [c]] r 0
        rw [Nat.add_zero] at t; rw [t]; simpa [par] using hr)
    · obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_drop hp)
      exact (good_left g).left r c p hr |>.trans cS
  have eq : copyBlock (S ++ D) (l ++ [c]) c 0 = Z.map (List.map (sh S.length D.length)) := by
    have get : (S ++ D).getD c [] = S.getD c [] := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left cS]
    have null : sh c (0 * ((S ++ D).length-c)) = id := by
      funext p; unfold sh; split_ifs <;> simp
    unfold copyBlock Z block
    rw [List.dropLast_concat, null, List.map_id, get, List.drop_append_of_le_length (by omega),
      List.length_append, List.length_singleton, Nat.add_sub_cancel, Nat.zero_add, Nat.one_mul,
      key]
    simp only [List.cons_append, List.map_cons, fix, List.cons.injEq, D,
      List.map_map, List.map_replicate]
    simp [Function.comp_def, List.map_map]
  rw [expandAt_succ, eq, next]
  have z : expandAt (S ++ D) (l ++ [c]) c 0 = S ++ D := by simp [expandAt]
  rw [z]
  refine cover_insert S D Z (by simp [Z]) ?_
  rw [← next]; exact gn.left

theorem use_many {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]]))
    (hl : 1 ≤ l.length) (cS : c < S.length) {t : Mat} (a : Acc Call t)
    (gt : Good t) {f : ℕ → ℕ} : ∀ n k, Cover f (copies S (l ++ [c]) (k+n)) t →
      ∃ t' f', ReflTransGen Call t' t ∧ Good t' ∧
        Cover f' (copies (expandAt S (l ++ [c]) c n) ((l ++ [c]).map (sh c (n * (S.length - c)))) k) t' := by
  intro n
  induction n with
  | zero =>
    intro k C
    have : (l ++ [c]).map (sh c (0 * (S.length - c))) = l ++ [c] := by
      conv_rhs => rw [← List.map_id (l ++ [c])]
      exact List.map_congr_left fun p _ => by unfold sh; split_ifs <;> simp
    exact ⟨t, f, .refl, gt, by rw [this]; simpa [expandAt] using C⟩
  | succ n ih =>
    intro k C
    obtain ⟨t1, f1, r, g1, D⟩ := ih (k + 1) (by rwa [show k + 1 + n = k + (n + 1) by omega])
    obtain ⟨e1, e2, e3⟩ := round_eq (l := l) cS n
    have gn := (rounds_step g n).1
    rw [rounds, e2] at gn
    have len := expandAt_length (L := l ++ [c]) cS n
    obtain ⟨X,f2,hX,D2⟩ := use_one gn (by simpa using hl) (by rw [len]; omega) k
    rw [← e1, ← e2, ← e3] at D2
    rw [← e2] at hX gn
    have a1 : Acc Call t1 := by
      rcases reflTransGen_iff_eq_or_transGen.1 r with rfl | r
      · exact a
      · exact acc_transGen_iff.1 (a.transGen.inv r)
    obtain ⟨t2, f3, r2, g2, D3⟩ := sim a1 (good_copies gn _) g1 D hX
    exact ⟨t2, _, r2.to_reflTransGen.trans r, g2, D2.trans D3⟩

theorem top_call (S : Mat) (L : Col) (n : ℕ) :
    Call (copies S L (2^(n+1)-1)) ((S ++ [L]) ++ [[S.length]]) := by
  have e : ∀ N, expandAt (S ++ [L]) [S.length] S.length N = copies S L N := by
    intro N
    induction N with
    | zero => simp [expandAt,copies]
    | succ N ih =>
      rw [expandAt_succ, ih, copies, copies, List.replicate_succ' (n := N+1), ← List.append_assoc]
      congr 1
      simp [copyBlock]
  rw [← e]
  exact .one _ _ _

theorem exposed {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]]))
    (gg : Good ((S ++ [l ++ [c]]) ++ [[S.length]])) {a : Ordinal.{0}}
    (r : Rank ((S ++ [l ++ [c]]) ++ [[S.length]]) a) (n : ℕ) :
    ∃ b < a, Rank (expandAt S (l ++ [c]) c n) b := by
  have big : n ≤ 2^(n+1)-1 := by
    have := Nat.lt_two_pow_self (n := n); rw [pow_succ]; omega
  have cS := control_lt g
  rcases Nat.eq_zero_or_pos l.length with z|pos
  · obtain rfl := List.length_eq_zero_iff.mp z
    obtain ⟨a',lt,r'⟩ := Rank.lt_prefix (callsEnd_good _ gg) gg r (S ++ [[] ++ [c]])
      (List.prefix_append ..) (by intro e; have := congrArg List.length e; simp at this)
    obtain ⟨a'',le,r''⟩ := r'.call (.one S c n)
    have gs := good_expandAt g (2^(n+1)-1)
    obtain ⟨b,hb,rb⟩ := Rank.le_prefix (callsEnd_good _ gs) gs r'' (expandAt_prefix big)
    exact ⟨b,hb.trans_lt (le.trans_lt lt),rb⟩
  · obtain ⟨a',le,r'⟩ := r.call (top_call S _ n)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' big
    rw [hk] at r'
    have gt := good_copies g (k+n)
    obtain ⟨t,f,reach,g',C⟩ := use_many g pos cS (callsEnd_good _ gt) gt n k (Cover.refl _)
    obtain ⟨a₁,h₁,r₁⟩ := r'.calls reach
    have gn := (rounds_step g n).1
    rw [rounds] at gn
    have gc := good_copies gn k
    obtain ⟨a₂,h₂,r₂⟩ := Rank.cover (callsEnd_good _ g').transGen g' r₁ _ f gc C
    obtain ⟨b,hb,rb⟩ := Rank.lt_prefix (callsEnd_good _ gc) gc r₂
      (expandAt S (l ++ [c]) c n) (List.prefix_append ..) (by
        intro e; have := congrArg List.length e; simp [copies] at this)
    exact ⟨b,hb.trans_le (h₂.trans (h₁.trans le)),rb⟩

theorem pairs_drop {P Q : Mat} (g : Good P) {a : Ordinal.{0}} (r : Rank (pairs 0 P) a)
    (h : Expands Q P) : ∃ b < a, Rank (pairs 0 Q) b := by
  obtain ⟨ne,n,rfl⟩ := h
  obtain ⟨S,L,rfl⟩ : ∃ S L, P = S ++ [L] := ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  have gg := good_pairs g
  rw [pairs_append,Nat.zero_add] at r gg
  rcases List.eq_nil_or_concat L with rfl|⟨l,c,rfl⟩
  · rw [expand_zero]
    apply Rank.lt_prefix (callsEnd_good _ gg) gg r _ (List.prefix_append ..)
    intro e; have := congrArg List.length e; simp at this
  rw [List.concat_eq_append] at *
  have cs := control_lt g
  rw [expand_append (c:=c) (by simp), pairs_expand cs]
  simp only [pairs, List.map_append, List.map_cons, List.map_nil] at gg r ⊢
  rw [← pairs_len 0 S] at gg r
  rw [show (pairs 0 S) ++ [(l.map (2 * ·)) ++ [2*c], [(pairs 0 S).length]] =
      ((pairs 0 S) ++ [(l.map (2 * ·)) ++ [2*c]]) ++ [[(pairs 0 S).length]] by simp] at gg r
  exact exposed (good_left gg) gg r n

theorem pairs_lower {P : Mat} (acc : Acc Expands P) :
    Good P → ∀ {a : Ordinal.{0}}, Rank (pairs 0 P) a → acc.rank ≤ a := by
  induction acc with
  | intro P h ih =>
    intro g a r
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨Q,e⟩ => Order.succ_le_of_lt ?_
    obtain ⟨b,lt,rb⟩ := pairs_drop g r e
    have gq : Good Q := by obtain ⟨_,n,rfl⟩ := e; exact good_expand g _
    exact (ih _ e gq rb).trans_lt lt

theorem height_exact {h : ℕ} (h1 : 1 ≤ h) :
    (⨆ n, spineRank h n) = type (StdLt h) := by
  refine le_antisymm (height_cofinal_upper h) (le_of_forall_lt fun o ho => ?_)
  obtain ⟨A,rfl⟩ := typein_surj (StdLt h) ho
  let P := RoadMatrixBridge.form A.1
  have g : Good P := RoadMatrixBridge.good_form _
  have gg := good_pairs g
  obtain ⟨a,ar⟩ := ranked_good_matrix _ gg
  have r := rank_matrix gg.left ar
  have lower := pairs_lower (RoadMatrixTapeTypes.acc_form A.1) g r
  rw [RoadMatrixTapeTypes.rank_form A] at lower
  have ub := left_rank_le_spine gg.left (pairs_bound h1 (form_bound A.1) 0) r
  exact (lower.trans ub).trans_lt ((spineRank_strict (h:=h) (n:=(pairs 0 P).length-1)
    (m:=(pairs 0 P).length+1) (by omega)).trans_le (Ordinal.le_iSup (spineRank h) _))

#print axioms pairs_drop
#print axioms pairs_lower
#print axioms height_exact

theorem sharp_witness (h : ℕ) :
    ∃ a, HasRankRaw (rankWitness (h+1)) a ∧ type (StdLt h) ≤ a ∧ a < type (StdLt (h+1)) := by
  let P := seed (h+1)
  have g : Good P := good_seed _
  have gg := good_pairs g
  obtain ⟨a,ar⟩ := ranked_good_matrix _ gg
  have r := rank_matrix gg.left ar
  have lower := pairs_lower (RoadMatrixTapeTypes.standard_acc P ⟨h+1,.refl⟩) g r
  dsimp [P] at lower
  rw [RoadMatrixTapeTypes.rank_seed] at lower
  have ub := left_rank_le_spine gg.left
    (pairs_bound (h:=h+1) (by omega) (S:=P) (by simp [P,seed]) 0) r
  have he : four (h+1) = spine (h+1) 3 := four_expands.trans (spine_expands _ _).symm
  refine ⟨spineRank (h+1) 3, ?_, lower.trans ub, ?_⟩
  · rw [rankWitness, he]
    exact spineRank_lay (by omega) 3
  · exact left_rank_below_standard_type (good_spine _ _).left
      (spine_bound _ _) (spineRank_matrix _ _)

theorem strict_levels (h : ℕ) : type (StdLt h) < type (StdLt (h+1)) := by
  obtain ⟨_,_,lo,hi⟩ := sharp_witness h
  exact lo.trans_lt hi

theorem width_cofinal {h : ℕ} (h1 : 1 ≤ h) (x : Ordinal.{0}) (hx : x < type (StdLt h)) :
    ∃ P a, Valid P ∧ (∀ r ∈ P, r.1.length ≤ max 6 (2*h+3)) ∧ HasRankRaw P a ∧
      x < a ∧ a < type (StdLt h) := by
  rw [← height_exact h1] at hx
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hx
  exact ⟨_,_, valid_tape (ok_lay h1 (spine_bound h n) (good_spine h n).left),
    left_layout_width _ _,spineRank_lay h1 n,hn,
    left_rank_below_standard_type (good_spine _ _).left (spine_bound _ _) (spineRank_matrix _ _)⟩

#print axioms sharp_witness
#print axioms strict_levels
#print axioms width_cofinal

open LogicUnity.Lanes.AstraA2

/-- The local stability test holds for every layout, even before assuming validity. -/
theorem stable_tape (W : Lay) : Stable (tape W) := by
  apply stable_of_local
  intro r hr hs
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp hr
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have b1 : (tape W).getD (2 - 1) ([], 0) = ([0, 1, 2, 3], 1) := rfl
  by_cases i2 : i < 2
  · rw [tape, List.getElem?_append_left (by simpa [base] using i2)] at h
    interval_cases i <;> simp [base] at h <;> subst r <;> simp [suitable] at hs
  obtain ⟨j, k, hj, hk, e⟩ := wid_find W (i - 2) (by simp at hi; omega)
  have g := tape_get W hj hk
  have ei : pos W j + k - 1 = i := by unfold pos; omega
  rw [ei, h] at g
  obtain rfl := Option.some.inj g
  have g0 := tape_get W hj (k := 0) (by omega)
  have z : ((tape W).getD (pos W j - 1) ([], 0)) = ([0, pos W j, pos W j + 1], 1) := by
    rw [List.getD_eq_getElem?_getD, show pos W j - 1 = pos W j + 0 - 1 by omega, g0]; simp [mk]
  unfold mk at hs ⊢
  split
  · simp_all [suitable]
  · rename_i k0
    simp only [if_neg k0] at hs
    split
    · rename_i k1
      simp only [if_pos k1] at hs
      split
      · right
        change 2 - 1 < (tape W).length ∧ fromEnd ((tape W).getD (2-1) ([],0)).1 3 ≤ 1
        rw [b1]
        exact ⟨by simp; omega, by decide⟩
      · rename_i _ hc
        simp [hc,suitable] at hs
    · rename_i k1
      simp only [if_neg k1] at hs
      split
      · rename_i hc
        simp [hc,suitable] at hs
      · rename_i c _
        right
        simp only
        rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
        simp only [List.getElem_range',List.length_range',Nat.sub_self,Nat.mul_zero,Nat.add_zero,z]
        exact ⟨by omega, Nat.zero_le _⟩

theorem stable_width {h : ℕ} (h1 : 1 ≤ h) :
    type (StdLt h) ≤ RoadRankC.narrowSup (max 6 (2*h+3)) := by
  rw [← height_exact h1]
  refine Ordinal.iSup_le fun n => le_csSup ⟨_, RoadRankC.narrow_upper _⟩ ?_
  exact ⟨_, valid_tape (ok_lay h1 (spine_bound h n) (good_spine h n).left),
    stable_tape _,left_layout_width _ _,spineRank_lay h1 n⟩

theorem stable_all : type PatMat.HunAll ≤ BOPath.Projection.stableSup := by
  rw [PatMat.type_all]
  apply Ordinal.iSup_le
  intro h
  exact (strict_levels h).le.trans ((stable_width (h:=h+1) (by omega)).trans (RoadRankC.narrow_le _))

#print axioms stable_tape
#print axioms stable_width
#print axioms stable_all


/-- The fixed height bound is sharp for the literal raw ranks of leftward layouts. -/
theorem exact_layout_bound {h : ℕ} (h1 : 1 ≤ h) {b : Ordinal.{0}} :
    (∀ P : Mat, Leftward P → (∀ C ∈ P, C.length ≤ h) →
       ∀ a, HasRankRaw (tape (lay h P)) a → a ≤ b) ↔ type (StdLt h) ≤ b := by
  rw [fixed_height_exact h1, height_exact h1]

theorem witness_strict :
    ∃ r : ℕ → Ordinal.{0}, StrictMono r ∧
      ∀ n, HasRankRaw (rankWitness (n+1)) (r n) ∧
        type (StdLt n) ≤ r n ∧ r n < type (StdLt (n+1)) := by
  choose r hr using sharp_witness
  exact ⟨r,strictMono_nat_of_lt_succ fun n => (hr n).2.2.trans_le (hr (n+1)).2.1,hr⟩

#print axioms exact_layout_bound
#print axioms witness_strict

end LogicUnity.CrossRepo.CodexMatrixDec

