import LogicUnity.CrossRepo.RoadCrossRootUniqCut

/-!
# CROSS-ROOT: the tape of an expression without small digits is a literal mixed tape

`blkW w` is `blkE w` with the plain blocks `cutW`. If no digit of `w` lies below the seed (`Printable`),
its rows are the rows of a legal `Mixed` diagram (`blkW_mixed`), so the literal reader of leaves reads it.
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
variable {T : ℕ → Pat} {G : O → O} {U V X P : Pat} {a x y : O} {c : Cnf} {w : Expr} {D E : Desc} {i j d n : ℕ}

mutual
/-- A body with the value of the expression as its rank, small blocks in plain form. -/
def blkW : Expr → Pat
  | .seed => factorRows
  | .move i u v s => blkWS (stp i (blkW u) (blkW v))
      (blkW u ++ stp i (blkW u) (blkW v) (slot (blkW u))) s
/-- Append one letter for each digit. -/
def blkWS (T : ℕ → Pat) (U : Pat) : Cnf → Pat
  | [] => U
  | (none,e)::t => blkWS T (U ++ Product.placed T (cutW e.1) (slot U)) t
  | (some w,e)::t => blkWS T (U ++ Product.placed T (product (blkW w) (cutW e.1)) (slot U)) t
end

mutual
theorem blkW_block : ∀ w : Expr, Block (blkW w) (w.val εF) ∧ 0 < (blkW w).length
  | .seed => by
    rw [blkW,Expr.val]
    exact ⟨factor_block,by simp [factorRows]⟩
  | .move i u v s => by
    obtain ⟨bu,lu⟩ := blkW_block u
    obtain ⟨bv,_⟩ := blkW_block v
    have j := linked_level bu bv (support epsilon_jump i)
    have b := j.step bu (u.val_eps epsilon_jump) lu
    rw [next_offset j.normal] at b
    rw [blkW,Expr.val]
    exact blkWS_block s j b (by rw [List.length_append]; omega)
theorem blkWS_block : ∀ (c : Cnf) {T : ℕ → Pat} {G : O → O} {U : Pat} {a : O}, Jumps T G →
    Block U (G a) → 0 < U.length →
    Block (blkWS T U c) (G (a + cnfVal εF c)) ∧ 0 < (blkWS T U c).length
  | [], T, G, U, a, j, h, l => by
    rw [blkWS,cnfVal,add_zero]
    exact ⟨h,l⟩
  | (none,e)::t, T, G, U, a, j, h, l => by
    have b := j.advances.index (cutW_block e.1 e.2) h l
    rw [blkWS,cnfVal,← add_assoc]
    exact blkWS_block t j b (by rw [List.length_append]; omega)
  | (some w,e)::t, T, G, U, a, j, h, l => by
    have p := (blkW_block w).1.mul (cutW_block e.1 e.2)
    have q : w.val εF*(ω:O)^e.1.repr = (ω:O)^(w.val εF+e.repr) := by
      rw [opow_add,w.val_eps epsilon_jump]; rfl
    rw [q] at p
    have b := j.advances.index p h l
    rw [blkWS,cnfVal,← add_assoc]
    exact blkWS_block t j b (by rw [List.length_append]; omega)
end

/-! ## One digit as a piece of a pointer word -/

theorem placed_product {T : ℕ → Pat} (A B : Pat) {j : ℕ} (hj : 3 < j) (hT : 0 < (T j).length) :
    Product.placed T (product A B) j = Product.placed (Product.placed T A) B j := by
  have e : jump (j-3) (j-4+(T j).length) ∘ sh 4 A.length = jump (j-3) (j-4+(T j).length+A.length) := by
    funext x
    simp only [Function.comp_apply,jump,sh]
    split_ifs <;> omega
  have f : ∀ r : Row × ℕ, mapRow (jump (j-3) (j-4+(T j).length)) (mapRow (sh 4 A.length) r) =
      mapRow (jump (j-3) (j-4+((T j).length+A.length))) r := by
    intro r
    simp only [mapRow,List.map_map,e,Nat.add_assoc]
  simp only [Product.placed,product,relabel,Above.liftAt,List.map_append,List.map_map,
    List.length_append,List.length_map,List.append_assoc]
  congr 2
  exact List.map_congr_left fun r _ => f r

/-- The links of a small block, for a letter at position `m` of the word. -/
def lk (d m p : ℕ) : ℕ := if p = 3 then d+m else d+m+(p-3)

theorem width_links (D : ℕ → Pat) (d : ℕ) : ∀ s : Word, (∀ p ∈ s, d ≤ p) → width D d s = s.length
  | [], _ => rfl
  | p::s, h => by
    have q := width_links D d s fun p m => h p (List.mem_cons_of_mem _ m)
    have e : PointerCover.Stack.cost D d p = 1 := by
      unfold PointerCover.Stack.cost; rw [if_neg (not_lt.mpr (h p List.mem_cons_self))]
    simp only [PointerCover.Stack.width,List.map_cons,List.sum_cons,List.length_cons] at q ⊢
    omega

theorem write_links (D : ℕ → Pat) (o k : ℕ) (hk : k < d) (s : Word) : ∀ (x y : Word) (N : ℕ),
    Bdd (4+y.length) x → (∀ p ∈ y, 3 ≤ p) → N = o + width D d s + (D k).length + y.length →
    write o D d (s ++ k :: y.map (lk d s.length)) (x.map (lk d s.length)) =
      nodes N (x.map fun p => if p = 3 then o + width D d s
        else o + width D d s + (D k).length + (p-4))
  | [], _, _, _, _, _ => rfl
  | p::x, y, N, b, hy, e => by
    have b0 := b 0 (by simp)
    simp only [List.getElem_cons_zero,Nat.add_zero] at b0
    have lky : ∀ z : Word, (∀ p ∈ z, 3 ≤ p) → width D d (z.map (lk d s.length)) = z.length := by
      intro z hz
      rw [width_links D d _ ?_,List.length_map]
      intro q m
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
      unfold lk; split_ifs <;> omega
    have ck : ∀ z : Word, (∀ p ∈ z, 3 ≤ p) → width D d (s ++ k :: z.map (lk d s.length)) =
        width D d s + (D k).length + z.length := by
      intro z hz
      rw [width_cat,show k :: z.map (lk d s.length) = [k] ++ z.map (lk d s.length) from rfl,
        width_cat,lky z hz]
      have : width D d [k] = (D k).length := by
        simp [PointerCover.Stack.width,PointerCover.Stack.cost,hk]
      omega
    have wy := ck y hy
    have r := write_links D o k hk s x (y++[p]) (N+1) (by
        intro i l
        have := b (i+1) (by simpa using l)
        simp only [List.getElem_cons_succ] at this
        rw [List.length_append,List.length_singleton]
        omega) (by
        intro q m
        rcases List.mem_append.mp m with m|m
        · exact hy q m
        · obtain rfl := List.mem_singleton.mp m; exact b0.1) (by
        rw [List.length_append,List.length_singleton]; omega)
    have e2 : (s ++ k :: y.map (lk d s.length)) ++ [lk d s.length p] =
        s ++ k :: (y++[p]).map (lk d s.length) := by simp
    rw [List.map_cons,write,e2,r,List.map_cons,nodes]
    have ge : ¬ lk d s.length p < d := by unfold lk; split_ifs <;> omega
    rw [emit,if_neg ge,wy]
    have ad : addr o D d (s ++ k :: y.map (lk d s.length)) (lk d s.length p) =
        if p = 3 then o + width D d s else o + width D d s + (D k).length + (p-4) := by
      unfold addr
      by_cases h : p = 3
      · rw [if_pos h,lk,if_pos h,Nat.add_sub_cancel_left,List.take_left]
      · have q : d + s.length + (p-3) - d = s.length + ((p-4)+1) := by omega
        rw [if_neg h,show lk d s.length p = d + s.length + (p-3) from if_neg h,q,List.take_length_add_append,List.take_succ_cons,← List.map_take,
          ck _ (fun r m => hy r (List.mem_of_mem_take m)),List.length_take]
        omega
    rw [ad]
    have : o + (width D d s + (D k).length + y.length) = N := by omega
    rw [this]
    rfl

/-- One digit, written after a word. -/
theorem digit_write {D : ℕ → Pat} {A : Pat} {o k : ℕ} (hk : k < d) (s : Word) (x : Word) (b : Bdd 4 x)
    (sg : Segment T) (ho : 4 < o) (hD : D k = Product.placed T A o) :
    write o D d s (k :: x.map (lk d s.length)) =
      Product.placed T (product A (nodes 4 x)) (o + width D d s) := by
  have sp := sg.placed A
  have sh0 : Above.liftAt o (width D d s) (D k) = Product.placed T A (o + width D d s) := by
    rw [hD]; exact sp.shift _ ho _ ho le_rfl _
  have ln : (D k).length = (Product.placed T A (o + width D d s)).length := by
    rw [← sh0,Above.lift_len]
  have r := write_links D o k hk s x [] _ (by simpa using b) (fun _ m => absurd m List.not_mem_nil) rfl
  have pT := sg.pos (show 4 < o + width D d s by omega)
  rw [write,emit,if_pos hk,sh0,placed_product _ _ (by omega) pT]
  simp only [List.map_nil,List.length_nil,Nat.add_zero] at r
  rw [r,Product.placed]
  congr 1
  rw [relabel,ln]
  set J := o + width D d s with hJ
  set M := (Product.placed T A J).length with hM
  have hJ4 : 4 < J := by omega
  have hM0 : 0 < M := by rw [hM,Product.placed,List.length_append]; exact Nat.add_pos_left pT _
  rw [nodes_map (n':=J+M)]
  · congr 1
    refine (List.map_congr_left fun p m => ?_)
    obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp m
    have := b i l
    simp only [jump,sh]; split_ifs <;> omega
  · simp [jump,sh]
  · simp [jump,sh]
  · simp [jump,sh]
  · intro k _; simp only [jump,sh]; split_ifs <;> omega
  · intro q m
    obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp m
    have := b i l
    refine ⟨by omega,?_⟩
    simp only [jump,sh]; split_ifs <;> omega

theorem digit_allowed {s : Word} {k : ℕ} (hk : k < d) {x : Word} (b : Bdd 4 x) (h : Allowed (lower d s)) :
    Allowed (lower d (s ++ k :: x.map (lk d s.length))) := by
  intro j fit
  simp only [Words.lower,List.length_map,List.length_append,List.length_cons] at fit
  simp only [Words.lower,List.getElem_map]
  by_cases l : j < s.length
  · rw [List.getElem_append_left l]
    have := h j (by simpa [Words.lower] using l)
    simpa [Words.lower] using this
  rw [List.getElem_append_right (not_lt.mp l)]
  rcases Nat.eq_zero_or_pos (j-s.length) with z|z
  · left
    simp only [z,List.getElem_cons_zero,low,if_pos hk]
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_lt z
    have hi : j - s.length = i+1 := by omega
    right
    simp only [hi,List.getElem_cons_succ,List.getElem_map]
    have := b i (by omega)
    unfold low lk
    split_ifs <;> omega

/-- All digits, written after a word. -/
theorem digits_word (sg : Segment T) {D : ℕ → Pat} (hU : 0 < U.length) :
    ∀ (c : Cnf) (q : ℕ) (s : Word), PrintableSum i c → q + c.length ≤ d →
      (∀ k w e, c[k]? = some (some w,e) → D (q+k) = Product.placed T (blkW w) (slot U)) →
      Allowed (lower d s) → ∃ t, Allowed (lower d t) ∧
        blkWS T (PointerCover.Stack.build U D d s) c = PointerCover.Stack.build U D d t
  | [], _, s, _, _, _, a => ⟨s,a,by rw [blkWS]⟩
  | (none,_)::_, _, _, h, _, _, _ => h.elim
  | (some w,e)::c, q, s, h, l, hD, a => by
    obtain ⟨x,hx,bx⟩ := cutW_word e.1
    rw [List.length_cons] at l
    have kd : q < d := by omega
    have w0 := digit_write kd s x bx sg (slot_gt hU) (hD 0 w e rfl)
    obtain ⟨t,at',ht⟩ := digits_word sg hU c (q+1) _ h.2 (by omega)
      (fun k w' e' hk => by rw [show q+1+k = q+(k+1) by omega]; exact hD (k+1) w' e' hk)
      (digit_allowed kd bx a)
    refine ⟨t,at',?_⟩
    rw [blkWS,← ht,build_cat,w0,build_slot,hx]

theorem rows_raise (p : Mixed) : ∀ (k : ℕ) (T : ℕ → Pat),
    (Mixed.raise^[k] p).rows T = p.rows (lifted T k)
  | 0, _ => rfl
  | k+1, T => by
    rw [Function.iterate_succ_apply',Mixed.rows,rows_raise p k]
    rfl

theorem legal_raise {p : Mixed} (h : p.legal) : ∀ k : ℕ, (Mixed.raise^[k] p).legal
  | 0 => h
  | k+1 => by rw [Function.iterate_succ_apply']; exact legal_raise h k

theorem lifted_lifted (T : ℕ → Pat) (i k : ℕ) : lifted (lifted T i) k = lifted T (k+i) :=
  (Function.iterate_add_apply _ _ _ _).symm

mutual
/-- **An expression without digits below the seed has a literal tape**: `blkW w` is the row list of
a legal mixed diagram at the stage of `w`. -/
theorem blkW_mixed : ∀ (w : Expr) {i : ℕ}, Printable i w →
    ∃ p : Mixed, p.legal ∧ p.rows (lifted epsStep i) = blkW w
  | .seed, _, _ => ⟨.seed,trivial,by rw [blkW]; rfl⟩
  | .move m u v c, i, h => by
    obtain ⟨le,hu,hv,hc⟩ := h
    obtain ⟨pu,lu,ru⟩ := blkW_mixed u hu
    obtain ⟨pv,lv,rv⟩ := blkW_mixed v hv
    have kd := blkWS_mixed c hc
    choose kids lk rk using kd
    let D : ℕ → Pat := Diagram.fill [] fun k : Fin c.length => (kids k).rows (lifted epsStep m)
    have sg : Segment (stp m (blkW u) (blkW v)) :=
      (linked_level (blkW_block u).1 (blkW_block v).1 (support epsilon_jump m)).toSegment
    obtain ⟨t,at',ht⟩ := digits_word (d:=c.length) (i:=m) (U:=blkW u ++ stp m (blkW u) (blkW v) (slot (blkW u)))
      sg (D:=fun p => Product.placed (stp m (blkW u) (blkW v)) (D p)
        (slot (blkW u ++ stp m (blkW u) (blkW v) (slot (blkW u)))))
      (by rw [List.length_append]; exact Nat.add_pos_left (blkW_block u).2 _) c 0 [] hc (by omega)
      (fun k w e hk => by
        obtain ⟨l,q⟩ := List.getElem?_eq_some_iff.mp hk
        dsimp only [D]
        rw [Nat.zero_add,Diagram.fill,dif_pos l,rk ⟨k,l⟩ w e q])
      (fun j f => absurd f (Nat.not_lt_zero _))
    rw [build_zero] at ht
    refine ⟨Mixed.raise^[m-i] (.move pu pv c.length kids t),legal_raise (p:=.move pu pv c.length kids t) ⟨lu,lv,lk,at'⟩ _,?_⟩
    rw [rows_raise,lifted_lifted,Nat.sub_add_cancel le,Mixed.rows,ru,rv,blkW,ht]
    rfl
theorem blkWS_mixed : ∀ (c : Cnf) {i : ℕ}, PrintableSum i c → ∀ k : Fin c.length,
    ∃ p : Mixed, p.legal ∧ ∀ w e, c[k.1] = (some w,e) → p.rows (lifted epsStep i) = blkW w
  | [], _, _, k => k.elim0
  | (none,_)::_, _, h, _ => h.elim
  | (some w,e)::c, i, h, ⟨0,_⟩ => by
    obtain ⟨p,l,r⟩ := blkW_mixed w h.1
    refine ⟨p,l,fun w' e' q => ?_⟩
    obtain ⟨q,_⟩ := Prod.mk.inj q
    obtain rfl := Option.some.inj q
    exact r
  | (some w,e)::c, i, h, ⟨k+1,l⟩ => blkWS_mixed c h.2 ⟨k,Nat.lt_of_succ_lt_succ l⟩
end

/-- The leaf reader returns on it, at every budget. -/
theorem leafG_blkW {w : Expr} (h : Printable 0 w) (n : ℕ) : (leafG n (blkW w)).isSome = true := by
  obtain ⟨p,l,r⟩ := blkW_mixed w h
  have d := describe_out epsilon_jump l
  have e : p.tape epsStep = stem ++ blkW w := by rw [← r]; rfl
  rw [e] at d
  rw [leafG,d]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
