import LogicUnity.CrossRepo.RoadCrossRootFastMove
import LogicUnity.CrossRepo.RoadCrossRootFastLeafs

/-!
# CROSS-ROOT: every tape in the cone of a chain root is lawful

`famF_lawful`: the chain roots. `reach_lawful`: their cones. `next X`: the tapes `X.take l ++ [r]`
with a row `r` of one of the seven shapes; there are at most `(X.length+3)^3` of them, and every
lawful tape that agrees with `X` except for its last row is one of them (`mem_next`).
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw RawBLPWellFormed
open RawCallOrder RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Product BOPath.Successor
open PointerCover.Stack hiding K
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Kd

variable {g h : ℕ → Kd} {n m a b d l j : ℕ}

/-! ## The chain roots -/

/-- The shapes of the chain roots. -/
def rootKd (n : ℕ) : Kd :=
  if n ≤ 2 then B else if n = 3 then R else if n = 4 then N 3 else if n = 5 then K 4
  else if n = 6 then F 5 else if n = 7 then K 6 else if n = 8 then N 6 else if n = 9 then K 4
  else if n % 2 = 0 then N 9 else if n % 6 = 5 then F 9 else S 9 (n-2)

theorem rk_even (l : 10 ≤ n) (e : n % 2 = 0) : rootKd n = N 9 := by
  unfold rootKd; repeat rw [if_neg (by omega)]
  rw [if_pos e]
theorem rk_F (l : 10 ≤ n) (e : n % 6 = 5) : rootKd n = F 9 := by
  unfold rootKd; repeat rw [if_neg (by omega)]
  rw [if_pos e]
theorem rk_S (l : 10 ≤ n) (e : n % 2 = 1) (e' : n % 6 ≠ 5) : rootKd n = S 9 (n-2) := by
  unfold rootKd; repeat rw [if_neg (by omega)]

theorem rk_late (l : 10 ≤ n) : rootKd n = N 9 ∨ rootKd n = F 9 ∨
    (rootKd n = S 9 (n-2) ∧ 13 ≤ n ∧ n % 2 = 1) := by
  by_cases e : n % 2 = 0
  · exact .inl (rk_even l e)
  by_cases e' : n % 6 = 5
  · exact .inr (.inl (rk_F l e'))
  · exact .inr (.inr ⟨rk_S l (by omega) e',by omega,by omega⟩)

theorem rk_pt (l : 10 ≤ n) : 9 ≤ pt rootKd n := by
  rcases rk_late l with e|e|⟨e,_,_⟩
  · rw [pt_N e]
  · rw [pt_F e]
  · rw [pt_S e]; omega

theorem root_law (p : 1 ≤ n) : Law rootKd n := by
  have k9 : rootKd 9 = K 4 := rfl
  have k4 : rootKd 4 = N 3 := rfl
  have key9 : Key rootKd 9 := ⟨4,k9,by simp [k4]⟩
  have ov : Over rootKd 9 n := fun i a _ => rk_pt (by omega)
  by_cases l : n < 10
  · have k1 : rootKd 1 = B := rfl
    have k2 : rootKd 2 = B := rfl
    have k3 : rootKd 3 = R := rfl
    have k5 : rootKd 5 = K 4 := rfl
    have k6 : rootKd 6 = F 5 := rfl
    have k7 : rootKd 7 = K 6 := rfl
    have k8 : rootKd 8 = N 6 := rfl
    interval_cases n
    · exact (law_B k1).mpr (by omega)
    · exact (law_B k2).mpr (by omega)
    · exact (law_R k3).mpr (by omega)
    · exact (law_N k4).mpr ⟨by omega,by omega,by simp [k3],by simp [k3],by simp [k3],
        fun i a b => by omega⟩
    · exact (law_K k5).mpr ⟨by omega,by omega,by rw [k4]; trivial,fun i a b => by omega,
        by simp [k4],fun h => absurd h (by omega)⟩
    · exact (law_F k6).mpr ⟨by omega,by omega,⟨4,k5,by simp [k4]⟩,fun i a b => by omega⟩
    · exact (law_K k7).mpr ⟨by omega,by omega,by rw [k6]; trivial,fun i a b => by omega,
        fun _ _ => rfl,fun h => absurd h (by omega)⟩
    · refine (law_N k8).mpr ⟨by omega,by omega,by simp [k6],by simp [k6],by simp [k6],
        fun i a b => ?_⟩
      obtain rfl : i = 7 := by omega
      exact .inl (by rw [pt_K k7])
    · refine (law_K k9).mpr ⟨by omega,by omega,by rw [k4]; trivial,fun i a b => ?_,
        by simp [k4],fun _ => by simp [k5]⟩
      obtain rfl|rfl|rfl|rfl : i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      · rw [pt_K k5]
      · rw [pt_F k6]; omega
      · rw [pt_K k7]; omega
      · rw [pt_N k8]; omega
  rcases rk_late (show 10 ≤ n by omega) with e|e|⟨e,n13,od⟩
  · refine (law_N e).mpr ⟨by omega,by omega,by simp [k9],fun b f x => ?_,by simp [k9],
      fun i a b => .inl (ov i a b)⟩
    rw [k9] at f; cases f; simp [k4]
  · exact (law_F e).mpr ⟨by omega,by omega,key9,ov⟩
  · have e1 : rootKd (n-1) = N 9 := rk_even (by omega) (by omega)
    have two : (rootKd (n-2) = F 9 ∨ rootKd (n-2) = S 9 (n-4) ∧ rootKd (n-4) = F 9) := by
      by_cases c : (n-2) % 6 = 5
      · exact .inl (rk_F (by omega) c)
      · refine .inr ⟨by rw [rk_S (by omega) (by omega) c]; congr 1,rk_F ?_ ?_⟩
        · by_contra q
          have : n = 13 := by omega
          subst this; exact c rfl
        · have : n % 6 ≠ 5 := fun q => by
            rw [rk_F (by omega) q] at e; cases e
          omega
    have T : Top rootKd (n-2) 9 := by
      rcases two with q|⟨q,q'⟩
      · exact .here q
      · exact .step (by rw [q]; rfl) (.here q')
    have Q : Sp rootKd (n-2) 9 := by
      rcases two with q|⟨q,q'⟩
      · exact .cup q
      · exact .node (by rw [q]; rfl) (.cup q')
    refine (law_S e).mpr ⟨by omega,by omega,by omega,key9,ov,T,?_,?_,fun t z _ _ => ?_,
      fun i a b => ?_⟩
    · rcases two with q|⟨q,_⟩ <;> simp [q]
    · intro b f; rcases two with q|⟨q,_⟩ <;> rw [q] at f <;> cases f
    · rw [show n-2+1 = n-1 by omega,e1]; simp
    · obtain rfl : i = n-1 := by omega
      exact .inr ⟨by rw [pt_N e1]; exact Q,by simp [e1]⟩

theorem lift_add (T : ℕ → Pat) (j k : ℕ) (e : j+(T j).length = k) :
    largeRows T j = T j ++ [back j k,nodeRow j (k+1),readAt j k (k+2),nodeRow j (k+3),
      readAt j (k+2) (k+4),nodeRow j (k+5)] := by
  subst e
  unfold largeRows capStep movePosition BOPath.Above.Product.attach atBlock extendBy placed
    relabel pairAt arityPair
  simp [Nat.add_assoc]

theorem root_lift : ∀ i, stem ++ (factorRows ++ liftF i 9) = tape rootKd (10+6*i)
  | 0 => by decide
  | i+1 => by
    have ih := root_lift i
    have len : (liftF i 9).length = 2+6*i := by
      have := congrArg List.length ih
      rw [tape_length,List.length_append,List.length_append,show stem.length = 3 from rfl,
        show factorRows.length = 5 from rfl] at this
      omega
    rw [liftF]
    rw [lift_add _ 9 (11+6*i) (by rw [len]; omega),← List.append_assoc factorRows,
      ← List.append_assoc stem,ih,show 10+6*(i+1) = 10+6*i+1+1+1+1+1+1 by omega]
    have a1 : row rootKd (10+6*i+1) = back 9 (11+6*i) := by
      rw [row_F (rk_F (by omega) (by omega)),show 11+6*i = 10+6*i+1 by omega]; rfl
    have a2 : row rootKd (10+6*i+1+1) = nodeRow 9 (11+6*i+1) := by
      rw [row_N (rk_even (by omega) (by omega)),show 11+6*i = 10+6*i+1 by omega]; rfl
    have a3 : row rootKd (10+6*i+1+1+1) = readAt 9 (11+6*i) (11+6*i+2) := by
      rw [row_S (rk_S (by omega) (by omega) (by omega)),
        show 10+6*i+1+1+1-2 = 11+6*i by omega,show 10+6*i+1+1+1 = 11+6*i+2 by omega]; rfl
    have a4 : row rootKd (10+6*i+1+1+1+1) = nodeRow 9 (11+6*i+3) := by
      rw [row_N (rk_even (by omega) (by omega)),show 11+6*i = 10+6*i+1 by omega]; rfl
    have a5 : row rootKd (10+6*i+1+1+1+1+1) = readAt 9 (11+6*i+2) (11+6*i+4) := by
      rw [row_S (rk_S (by omega) (by omega) (by omega)),
        show 10+6*i+1+1+1+1+1-2 = 11+6*i+2 by omega,
        show 10+6*i+1+1+1+1+1 = 11+6*i+4 by omega]; rfl
    have a6 : row rootKd (10+6*i+1+1+1+1+1+1) = nodeRow 9 (11+6*i+5) := by
      rw [row_N (rk_even (by omega) (by omega)),show 11+6*i = 10+6*i+1 by omega]; rfl
    simp only [tape_succ,a1,a2,a3,a4,a5,a6,List.append_assoc,List.cons_append,List.nil_append]

theorem famF_tape (n : ℕ) : famF n = tape rootKd (16+6*n) := by
  rw [famF,ceilF,show slot factorRows = 9 from rfl,root_lift,
    show 10+6*(n+1) = 16+6*n by omega]

theorem famF_lawful (n : ℕ) : Lawful (famF n) := ⟨_,_,famF_tape n,fun _ a _ => root_law a⟩

/-! ## The cones -/

theorem reach_lawful {P Q : Pat} (r : BOPath.Root P) (H : Lawful P) (w : Reaches P Q) :
    Lawful Q := by
  refine Relation.ReflTransGen.head_induction_on w H fun {a c} e u ih => ?_
  obtain ⟨j,e⟩ := e
  exact step_lawful ih (r.reached u).valid.base_len e

/-- **Every tape in the cone of a chain root is lawful.** -/
theorem cone_lawful {n : ℕ} {Q : Pat} (w : Reaches (family epsStep n) Q) : Lawful Q := by
  refine reach_lawful (rootAt epsilon_jump n).1 ?_ w
  rw [← famF_eq]; exact famF_lawful n

/-- The rows in the cone of a chain root have at most seven entries, and steps at most three. -/
theorem lawful_narrow {P : Pat} (H : Lawful P) : ∀ r ∈ P, r.1.length ≤ 7 ∧ r.2 ≤ 3 := by
  obtain ⟨g,n,rfl,_⟩ := H
  intro r m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  unfold row
  split <;> first | (split <;> simp) | simp

/-! ## The next rows -/

/-- The third entry from the end of row `i` of `X`. -/
def ptX (X : Pat) (i : ℕ) : ℕ := fromEnd (X.getD (i-1) ([],0)).1 3

/-- A row from its shape and the references of the rows before it. -/
def mk (p : ℕ → ℕ) (n : ℕ) : Kd → Row × ℕ
  | B => if n = 1 then ([0,1,2],1) else ([0,1,2,3],1)
  | R => ([0,1,2,n,n+1],2)
  | N a => ([0,1,2,a,n,n+1],3)
  | K b => ([p b,b,n,n+1],1)
  | F z => ([p (p z),p z,z,n,n+1],2)
  | S t z => ([p (p t),p t,t,z,n,n+1],3)
  | V => ([p (p (p (n-2))),p (p (n-2)),p (n-2),n-2,n-1,n,n+1],3)

theorem row_mk (n : ℕ) : row g n = mk (pt g) n (g n) := by
  unfold row mk; cases g n <;> rfl

/-- The shapes with references up to `l`. -/
def shapes (l : ℕ) : List Kd :=
  [B,R,V] ++ (List.range (l+1)).map N ++ (List.range (l+1)).map K ++ (List.range (l+1)).map F ++
    (List.range (l+1)).flatMap fun t => (List.range (l+1)).map (S t)

theorem shapes_length (l : ℕ) : (shapes l).length ≤ (l+3)^2 := by
  have e : (shapes l).length = 3+3*(l+1)+(l+1)*(l+1) := by
    simp [shapes,List.length_flatMap]; ring
  rw [e]; nlinarith

/-- The tapes with the first `l` rows of `X` and one more row. -/
def nextAt (X : Pat) (l : ℕ) : List Pat :=
  (shapes l).map fun k => X.take l ++ [mk (ptX X) (l+1) k]
/-- Tapes that agree with `X` except for their last row, which has one of the seven shapes. The lawful ones are all among them (`mem_next`). -/
def next (X : Pat) : List Pat := (List.range (X.length+1)).flatMap (nextAt X)

theorem nextAt_length (X : Pat) (l : ℕ) : (nextAt X l).length ≤ (l+3)^2 := by
  rw [nextAt,List.length_map]; exact shapes_length l

theorem flat_length {α β : Type} (f : α → List β) (C : ℕ) : ∀ xs : List α,
    (∀ x ∈ xs, (f x).length ≤ C) → (xs.flatMap f).length ≤ xs.length*C
  | [],_ => by simp
  | x::xs,H => by
    have a := H x List.mem_cons_self
    have b := flat_length f C xs fun y m => H y (List.mem_cons_of_mem _ m)
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

theorem next_length (X : Pat) : (next X).length ≤ (X.length+3)^3 := by
  refine (flat_length _ ((X.length+3)^2) _ fun l m => ?_).trans ?_
  · have := List.mem_range.mp m
    exact (nextAt_length X l).trans (Nat.pow_le_pow_left (by omega) 2)
  · rw [List.length_range,pow_succ' (X.length+3) 2]
    exact Nat.mul_le_mul_right _ (by omega)

theorem law_shapes (L : Law g (l+1)) : g (l+1) ∈ shapes l := by
  have r : ∀ {i}, i < l+1 → i ∈ List.range (l+1) := fun h => List.mem_range.mpr h
  unfold shapes
  cases e : g (l+1) with
  | B => simp
  | R => simp
  | V => simp
  | N a => have := (law_N e).mp L; simp; omega
  | K a => have := (law_K e).mp L; simp; omega
  | F a => have := (law_F e).mp L; simp; omega
  | S a b => have := (law_S e).mp L; simp; omega

/-- **A lawful tape that agrees with `X` before its last row is in the list.** -/
theorem mem_nextAt {P X : Pat} (H : Lawful P) (e : P.length = l+1) (t : P.take l = X.take l) :
    P ∈ nextAt X l := by
  obtain ⟨g,n,rfl,G⟩ := H
  rw [tape_length] at e
  subst e
  rw [tape_take (by omega)] at t
  have L := G (l+1) (by omega) (by omega)
  have G' : Good g (l+1) := G.mono (by omega)
  have p : ∀ i, 1 ≤ i → i ≤ l → ptX X i = pt g i := fun i a b => by
    have : X.getD (i-1) ([],0) = (X.take l).getD (i-1) ([],0) := by
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take,if_pos (by omega)]
    rw [ptX,this,← t,tape_getD (by omega),show i-1+1 = i by omega]
    exact row_end (G' i a (by omega)) a
  have lt : ∀ i, 1 ≤ i → i ≤ l → pt g i < i := fun i a b => pt_lt (G' i a (by omega)) a
  refine List.mem_map.mpr ⟨g (l+1),law_shapes L,?_⟩
  rw [← t,tape_succ,row_mk]
  congr 2
  have key : ∀ t, 3 ≤ t → t ≤ l → Key g t → 3 ≤ pt g t := by
    rintro t a b ⟨y,k,_⟩
    rw [pt_K k]; exact ((law_K k).mp (G' t (by omega) (by omega))).1
  cases e : g (l+1) with
  | B | R | N _ => rfl
  | K b =>
    have := (law_K e).mp L
    simp only [mk]; rw [p b (by omega) (by omega)]
  | F z =>
    obtain ⟨z3,zn,kz,_⟩ := (law_F e).mp L
    have := key z z3 (by omega) kz; have := lt z (by omega) (by omega)
    simp only [mk]; rw [p z (by omega) (by omega),p (pt g z) (by omega) (by omega)]
  | S t z =>
    obtain ⟨t3,tz,zn,kt,_⟩ := (law_S e).mp L
    have := key t t3 (by omega) kt; have := lt t (by omega) (by omega)
    simp only [mk]; rw [p t (by omega) (by omega),p (pt g t) (by omega) (by omega)]
  | V =>
    obtain ⟨v1,t,_,v3⟩ := (law_V e).mp L
    obtain ⟨t3,tz,kt,_⟩ := (law_F v3).mp (G' _ (by omega) (by omega))
    have := key t t3 (by omega) kt; have := lt t (by omega) (by omega)
    simp only [mk]
    rw [p (l+1-2) (by omega) (by omega),pt_F v3,p t (by omega) (by omega),
      p (pt g t) (by omega) (by omega)]

theorem mem_next {P X : Pat} (H : Lawful P) (ne : P ≠ []) (t : P.length ≤ lcp P X+1) :
    P ∈ next X := by
  have q : 0 < P.length := List.length_pos_iff.mpr ne
  have a := lcp_le_right P X
  refine List.mem_flatMap.mpr ⟨P.length-1,List.mem_range.mpr (by omega),
    mem_nextAt H (by omega) ?_⟩
  have := congrArg (List.take (P.length-1)) (lcp_take P X)
  rwa [List.take_take,List.take_take,Nat.min_eq_left (by omega)] at this

/-- Tapes that agree with `X` except for their last two rows, which have one of the seven shapes. The lawful ones are all among them (`mem_next2`). -/
def next2 (X : Pat) : List Pat := next X ++ (next X).flatMap fun Q => nextAt Q Q.length

theorem next_len {P X : Pat} (h : P ∈ next X) : P.length ≤ X.length+1 := by
  obtain ⟨l,m,h⟩ := List.mem_flatMap.mp h
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp m
  simp only [List.length_append,List.length_take,List.length_singleton]
  omega

theorem next2_length (X : Pat) : (next2 X).length ≤ 2*(X.length+4)^5 := by
  have a := next_length X
  have b := flat_length (fun Q : Pat => nextAt Q Q.length) ((X.length+4)^2) (next X) fun Q m =>
    (nextAt_length Q _).trans (Nat.pow_le_pow_left (by have := next_len m; omega) 2)
  have c : (X.length+3)^3 ≤ (X.length+4)^3 := Nat.pow_le_pow_left (by omega) 3
  have d := Nat.mul_le_mul_right ((X.length+4)^2) (a.trans c)
  have e : (X.length+4)^3*(X.length+4)^2 = (X.length+4)^5 := by ring
  have f : (X.length+4)^3 ≤ (X.length+4)^5 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [next2,List.length_append]
  omega

theorem mem_next2 {P X : Pat} (H : Lawful P) (two : 2 ≤ P.length) (t : P.length ≤ lcp P X+2) :
    P ∈ next2 X := by
  by_cases c : P.length ≤ lcp P X+1
  · exact List.mem_append_left _ (mem_next H (by rintro rfl; simp at two) c)
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨P.take (lcp P X+1),
    mem_next (H.take _) ?_ ?_,?_⟩)
  · intro e
    have := congrArg List.length e
    rw [List.length_take,List.length_nil] at this; omega
  · rw [lcp_cut P X (by omega),List.length_take]; omega
  · have e : (P.take (lcp P X+1)).length = lcp P X+1 := by rw [List.length_take]; omega
    refine mem_nextAt H (by rw [e]; omega) ?_
    rw [List.take_length,e]

/-- Different tapes of a list are at most as many as the list has places. -/
theorem nodup_le {α : Type} {ps qs : List α} (nd : ps.Nodup) (H : ∀ p ∈ ps, p ∈ qs) :
    ps.length ≤ qs.length := (List.subperm_of_subset nd H).length_le

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.cone_lawful
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.step_lawful
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.lawful_narrow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.mem_next
