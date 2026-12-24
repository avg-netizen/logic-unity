import LogicUnity.CrossRepo.RoadCrossRootFastShift

/-!
# CROSS-ROOT: tapes with lawful row shapes are closed under the raw step

`tape g n` writes the first `n` shapes as rows. `copy_step`: from a copy with its entry map to the
result of the raw step. That the raw step keeps lawful tapes lawful is `step_lawful` in `RoadCrossRootFastMove`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA.Raw
open Kd

variable {g h : ℕ → Kd} {n m a b d q r s t y z st en x l j : ℕ}

/-- Row `n`. -/
def row (g : ℕ → Kd) (n : ℕ) : Row × ℕ :=
  match g n with
  | B => if n = 1 then ([0,1,2],1) else ([0,1,2,3],1)
  | R => ([0,1,2,n,n+1],2)
  | N a => ([0,1,2,a,n,n+1],3)
  | K b => ([pt g b,b,n,n+1],1)
  | F z => ([pt g (pt g z),pt g z,z,n,n+1],2)
  | S t z => ([pt g (pt g t),pt g t,t,z,n,n+1],3)
  | V => ([pt g (pt g (pt g (n-2))),pt g (pt g (n-2)),pt g (n-2),n-2,n-1,n,n+1],3)

theorem row_R (e : g n = R) : row g n = ([0,1,2,n,n+1],2) := by unfold row; rw [e]
theorem row_N (e : g n = N a) : row g n = ([0,1,2,a,n,n+1],3) := by unfold row; rw [e]
theorem row_K (e : g n = K b) : row g n = ([pt g b,b,n,n+1],1) := by unfold row; rw [e]
theorem row_F (e : g n = F z) : row g n = ([pt g (pt g z),pt g z,z,n,n+1],2) := by
  unfold row; rw [e]
theorem row_S (e : g n = S t z) : row g n = ([pt g (pt g t),pt g t,t,z,n,n+1],3) := by
  unfold row; rw [e]
theorem row_V (e : g n = V) : row g n =
    ([pt g (pt g (pt g (n-2))),pt g (pt g (n-2)),pt g (n-2),n-2,n-1,n,n+1],3) := by
  unfold row; rw [e]

/-- The first `n` rows. -/
def tape (g : ℕ → Kd) (n : ℕ) : Pat := (List.range n).map fun i => row g (i+1)

@[simp] theorem tape_length : (tape g n).length = n := by simp [tape]

theorem tape_succ : tape g (n+1) = tape g n ++ [row g (n+1)] := by
  simp [tape,List.range_succ]

theorem tape_get (l : m < n) : (tape g n)[m]? = some (row g (m+1)) := by simp [tape,l]

theorem tape_getD (l : m < n) : (tape g n).getD m ([],0) = row g (m+1) := by
  rw [List.getD_eq_getElem?_getD,tape_get l]; rfl

theorem tape_take (l : m ≤ n) : (tape g n).take m = tape g m := by
  simp [tape,← List.map_take,List.take_range,Nat.min_eq_left l]

theorem tape_dropLast : (tape g (n+1)).dropLast = tape g n := by
  rw [tape_succ,List.dropLast_concat]

theorem tape_congr (E : ∀ i, 1 ≤ i → i ≤ n → row h i = row g i) : tape h n = tape g n := by
  refine List.map_congr_left fun i m => ?_
  have := List.mem_range.mp m
  exact E _ (by omega) (by omega)

/-- The third entry from the end of row `n` is `pt g n`. -/
theorem row_end (L : Law g n) (p : 1 ≤ n) : fromEnd (row g n).1 3 = pt g n := by
  cases e : g n with
  | B =>
    have := (law_B e).mp L
    obtain rfl|rfl : n = 1 ∨ n = 2 := by omega
    · unfold row pt; rw [e]; rfl
    · unfold row pt; rw [e]; rfl
  | R => rw [row_R e,pt_R e]; rfl
  | N a => rw [row_N e,pt_N e]; rfl
  | K a => rw [row_K e,pt_K e]; rfl
  | F a => rw [row_F e,pt_F e]; rfl
  | S a b => rw [row_S e,pt_S e]; rfl
  | V => rw [row_V e,pt_V e]; rfl

/-- Rows depend on earlier shapes only. -/
theorem row_congr (G : Good g n) (E : ∀ i ≤ n, h i = g i) (L : Law g n) (p : 1 ≤ n) :
    row h n = row g n := by
  have P : ∀ i ≤ n, pt h i = pt g i := fun i l => pt_congr (E i l)
  have lt : ∀ i, 1 ≤ i → i < n → pt g i < n := fun i a b => (pt_lt (G i a b) a).trans b
  have En := E n le_rfl
  cases e : g n with
  | B => unfold row; rw [En,e]
  | R => rw [row_R e,row_R (En.trans e)]
  | N a => rw [row_N e,row_N (En.trans e)]
  | K b =>
    have := (law_K e).mp L
    rw [row_K e,row_K (En.trans e),P b (by omega)]
  | F z =>
    have := (law_F e).mp L
    rw [row_F e,row_F (En.trans e),P z (by omega),P _ (lt z (by omega) (by omega)).le]
  | S t z =>
    have := (law_S e).mp L
    rw [row_S e,row_S (En.trans e),P t (by omega),P _ (lt t (by omega) (by omega)).le]
  | V =>
    obtain ⟨_,t,_,k⟩ := (law_V e).mp L
    have := (law_F k).mp (G (n-2) (by omega) (by omega))
    rw [row_V e,row_V (En.trans e),P (n-2) (by omega),P _ (lt (n-2) (by omega) (by omega)).le,
      pt_F k,P _ (lt t (by omega) (by omega)).le]

theorem tape_old (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) : tape h n = tape g n :=
  tape_congr fun i a b => row_congr (G.mono (by omega)) (fun j l => E j (by omega))
    (G i a (by omega)) a

/-! ## Completion does nothing on lawful rows -/

theorem comp_nil (p : Pat) (i : ℕ) : comp p i [] = p := by simp [comp]

theorem no_gap (p : Pat) {lo x : ℕ} (l : lo < x) (two : 2 ≤ x)
    (e : fromEnd (p.getD (x-1) ([],0)).1 3 = lo) : ((chainXs p lo x x).drop 1).dropLast = [] := by
  obtain ⟨k,rfl⟩ : ∃ k, x = k+2 := ⟨x-2,by omega⟩
  rw [chainXs,if_pos l,e,chainXs,if_neg (lt_irrefl _)]
  rfl

theorem full_id (G : Good g (n+1)) (l : m < n) (su : suitable (row g (m+1)).1 = true) :
    fullcomp (tape g n) (m+1) = tape g n := by
  have L := G (m+1) (by omega) (by omega)
  have key : ∀ x, 2 ≤ x → x ≤ n → pt g x < x →
      ((chainXs (tape g n) (pt g x) x x).drop 1).dropLast = [] := fun x a b c => by
    refine no_gap _ c a ?_
    rw [tape_getD (by omega),show x-1+1 = x by omega]
    exact row_end (G x (by omega) (by omega)) (by omega)
  unfold fullcomp
  rw [Nat.add_sub_cancel,tape_get l]
  dsimp only
  have done : ∀ T : List ℕ, T = [] → comp (tape g n) (m+1) T = tape g n := by
    rintro _ rfl; exact comp_nil _ _
  cases e : g (m+1) with
  | B =>
    unfold row at su; rw [e] at su; dsimp only at su
    split at su <;> exact absurd su (by decide)
  | N a => rw [row_N e] at su; exact absurd su (by simp [suitable])
  | K b => rw [row_K e] at su; exact absurd su (by simp [suitable])
  | S t z => rw [row_S e] at su; exact absurd su (by simp [suitable])
  | R =>
    have x := (law_R e).mp L
    rw [row_R e]
    refine done _ ?_
    have b2 : pt g 2 = 1 := by
      have L2 := G 2 (by omega) (by omega)
      cases k : g 2 with
      | B => unfold pt; rw [k]
      | R => have := (law_R k).mp L2; omega
      | N _ => have := (law_N k).mp L2; omega
      | K _ => have := (law_K k).mp L2; omega
      | F _ => have := (law_F k).mp L2; omega
      | S _ _ => have := (law_S k).mp L2; omega
      | V => have := (law_V k).mp L2; omega
    have := key 2 le_rfl (by omega) (by omega)
    rw [b2] at this
    exact this
  | F z =>
    have x := (law_F e).mp L
    rw [row_F e]
    exact done _ (key z (by omega) (by omega) (pt_lt (G z (by omega) (by omega)) (by omega)))
  | V =>
    have x := (law_V e).mp L
    rw [row_V e]
    exact done _ (key (m+1-2) (by omega) (by omega) (pt_lt (G _ (by omega) (by omega)) (by omega)))

theorem fold_id (G : Good g (n+1)) : ∀ ks : List ℕ,
    (∀ k ∈ ks, k < n ∧ suitable (row g (k+1)).1 = true) →
    ks.foldl (fun acc k => fullcomp acc (k+1)) (tape g n) = tape g n
  | [],_ => rfl
  | k::ks,H => by
    have := H k List.mem_cons_self
    rw [List.foldl_cons,full_id G this.1 this.2]
    exact fold_id G ks fun k m => H k (List.mem_cons_of_mem _ m)

theorem M_eq {p : Pat} (G : Good g (n+1)) (e : copied p = some (tape g n)) :
    TrackA.Raw.M p = some (tape g n) := by
  unfold TrackA.Raw.M
  rw [e,Option.map_some]
  congr 1
  refine fold_id G _ fun k m => ?_
  rw [List.mem_filter,List.mem_reverse,List.mem_range,tape_length] at m
  exact ⟨m.1,by have := m.2; rwa [tape_getD m.1] at this⟩

/-! ## The copy of a tape -/

theorem block_eq (hst : 1 ≤ st) (u : en ≤ n) :
    ((tape g n).drop (st-1)).take (en-st) =
      (List.range (en-st)).map fun i => row g (st+i) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take]
  by_cases c : i < en-st
  · rw [if_pos c,List.getElem?_drop,tape_get (by omega),List.getElem?_map,List.getElem?_range c,
      show st-1+i+1 = st+i by omega]; rfl
  · rw [if_neg c,List.getElem?_eq_none (by simp; omega)]

theorem optMap_map {α β γ : Type} (f : α → Option β) (u : γ → α) (v : γ → β) (xs : List γ)
    (H : ∀ x ∈ xs, f (u x) = some (v x)) : optMap f (xs.map u) = some (xs.map v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,optMap,H x List.mem_cons_self,ih fun y m => H y (List.mem_cons_of_mem _ m)]
    rfl

/-- The copy of a tape whose last row is `(t,l)`, from the images of the rows. -/
theorem copied_tape {t : Row} (n2 : 2 ≤ n) (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length)
    (e1 : fromEnd t (l+2) = st) (e2 : fromEnd t (l+1) = en) (hst : 1 ≤ st) (se : st ≤ en)
    (u : en ≤ n+1) (sh : st+d = n+1) (old : ∀ i, 1 ≤ i → i ≤ n → row h i = row g i)
    (new : ∀ i, st ≤ i → i < en → optMap (apEntry t l) (row g i).1 = some (row h (i+d)).1 ∧
      (row h (i+d)).2 = (row g i).2) :
    copied (tape g (n+1)) = some (tape h (n+(en-st))) := by
  rw [tape_succ,e,copied_concat (by rw [tape_length]; omega)]
  unfold copiedWith
  rw [if_neg (by omega),e1,e2,← e,← tape_succ,block_eq hst u,
    optMap_map _ _ (fun i => row h (st+i+d)) _ ?_,Option.map_some,tape_dropLast]
  · congr 1
    rw [← tape_congr old]
    unfold tape
    rw [List.range_add,List.map_append,List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]
    rw [show st+i+d = n+i+1 by omega]
  · intro i m
    have := List.mem_range.mp m
    obtain ⟨a,b⟩ := new (st+i) (by omega) (by omega)
    show Option.map _ _ = _
    unfold ap
    rw [if_neg (by omega),a,Option.map_some,← b]

/-- What the entry map of a control row does. `x` bounds the entries that stay. -/
structure Moves (g h : ℕ → Kd) (f : ℕ → Option ℕ) (x st en n d : ℕ) : Prop where
  three : 3 ≤ x
  low : ∀ e < x, f e = some e
  high : ∀ e, st ≤ e → e ≤ en → f e = some (e+d)
  one : f (pt g st) = some (pt h n)
  two : ∀ y, g st = K y → f (pt g (pt g st)) = some (pt h (pt h n))
  deep : ∀ t, t < st → Top g st t → t < x

theorem optMap_two {f : ℕ → Option ℕ} {a b a' b' : ℕ} (h1 : f a = some a') (h2 : f b = some b') :
    optMap f [a,b] = some [a',b'] := by simp [optMap,h1,h2]
theorem optMap_cons {f : ℕ → Option ℕ} {a a' : ℕ} {as bs : List ℕ} (h1 : f a = some a')
    (h2 : optMap f as = some bs) : optMap f (a::as) = some (a'::bs) := by simp [optMap,h1,h2]

section
variable {f : ℕ → Option ℕ} (G : Good g n) (C : Copy g h st en n d) (A : Moves g h f x st en n d)
include G C A

theorem move_one (l : st ≤ q) (u : q < en) : f (pt g q) = some (pt h (q+d)) := by
  rcases l.eq_or_lt with rfl|l
  · rw [C.shift]; exact A.one
  · have := C.three; have := C.en_le
    have := pt_lt (G q (by omega) (by omega)) (by omega)
    rw [copy_pt G C l u]; exact A.high _ (C.above q l (by omega)) (by omega)

theorem move_two (e : g q = K y) (l : st ≤ q) (u : q < en) :
    f (pt g (pt g q)) = some (pt h (pt h (q+d))) := by
  rcases l.eq_or_lt with rfl|l
  · rw [C.shift]; exact A.two y e
  · have := C.three; have := C.en_le
    have := pt_lt (G q (by omega) (by omega)) (by omega)
    rw [copy_pt G C l u]; exact move_one G C A (C.above q l (by omega)) (by omega)

/-- The entry map takes row `m` to row `m+d`. -/
theorem move_row (l : st < m) (u : m < en) :
    optMap f (row g m).1 = some (row h (m+d)).1 ∧ (row h (m+d)).2 = (row g m).2 := by
  have p3 := C.three; have pn := C.en_le; have sh := C.shift; have x3 := A.three
  have L := G m (by omega) (by omega)
  have o := C.above m l (by omega)
  have E := C.new m l u
  have m1 : f m = some (m+d) := A.high m l.le u.le
  have m2 : f (m+1) = some (m+d+1) := by rw [A.high (m+1) (by omega) u]; congr 1; omega
  have c0 := A.low 0 (by omega)
  have c1 := A.low 1 (by omega)
  have c2 := A.low 2 (by omega)
  cases e : g m with
  | B => have := (law_B e).mp L; omega
  | R => rw [pt_R e] at o; omega
  | N a =>
    rw [pt_N e] at o
    have := ((law_N e).mp L).2.1
    rw [row_N e,row_N (a := a+d) (by rw [E,e,Kd.up,up_ge o])]
    exact ⟨optMap_cons c0 (optMap_cons c1 (optMap_cons c2 (optMap_cons (A.high a o (by omega))
      (optMap_two m1 m2)))),rfl⟩
  | K b =>
    rw [pt_K e] at o
    have := ((law_K e).mp L).2.1
    rw [row_K e,row_K (b := b+d) (by rw [E,e,Kd.up,up_ge o])]
    exact ⟨optMap_cons (move_one G C A o (by omega)) (optMap_cons (A.high b o (by omega))
      (optMap_two m1 m2)),rfl⟩
  | F z =>
    rw [pt_F e] at o
    obtain ⟨_,z2,⟨y,k,_⟩,_⟩ := (law_F e).mp L
    rw [row_F e,row_F (z := z+d) (by rw [E,e,Kd.up,up_ge o])]
    exact ⟨optMap_cons (move_two G C A k o (by omega)) (optMap_cons (move_one G C A o (by omega))
      (optMap_cons (A.high z o (by omega)) (optMap_two m1 m2))),rfl⟩
  | S t z =>
    rw [pt_S e] at o
    obtain ⟨t1,t2,z2,⟨y,k,_⟩,_,T,_⟩ := (law_S e).mp L
    rw [row_S e,row_S (t := up st d t) (z := z+d) (by rw [E,e,Kd.up,up_ge o])]
    by_cases w : t < st
    · have T' : Top g st t := by
        have key : ∀ {q s}, Top g q s → s = t → st ≤ q → q < m → Top g st t := by
          intro q s K
          induction K with
          | @here q s f =>
            rintro rfl q1 q2
            rcases q1.eq_or_lt with rfl|q1
            · exact .here f
            · have := C.above q q1 (by omega)
              rw [pt_F f] at this; omega
          | @step q r s f K' ih =>
            intro tx q1 q2
            rcases q1.eq_or_lt with rfl|q1
            · exact tx ▸ .step f K'
            · have o' := C.above q q1 (by omega)
              have := pt_lt (G q (by omega) (by omega)) (by omega)
              rw [pt_link f] at o' this
              exact ih tx o' (by omega)
        exact key T rfl o z2
      have tx := A.deep t w T'
      have Lt := G t (by omega) (by omega)
      have p1 := pt_lt Lt (by omega)
      have p2 : 3 ≤ pt g t := by rw [pt_K k]; exact ((law_K k).mp Lt).1
      have p3 := pt_lt (G (pt g t) (by omega) (by omega)) (by omega)
      rw [up_lt w,pt_congr (C.old t (by omega)),pt_congr (C.old (pt g t) (by omega))]
      exact ⟨optMap_cons (A.low _ (by omega)) (optMap_cons (A.low _ (by omega))
        (optMap_cons (A.low _ tx) (optMap_cons (A.high z o (by omega)) (optMap_two m1 m2)))),rfl⟩
    · rw [up_ge (by omega)]
      exact ⟨optMap_cons (move_two G C A k (by omega) (by omega))
        (optMap_cons (move_one G C A (by omega) (by omega)) (optMap_cons
          (A.high t (by omega) (by omega)) (optMap_cons (A.high z o (by omega))
            (optMap_two m1 m2)))),rfl⟩
  | V =>
    obtain ⟨x1,t,x2,x3'⟩ := (law_V e).mp L
    have a1 : m ≠ st+1 := by rintro rfl; exact C.noV (by omega) e
    have a2 : m ≠ st+2 := by rintro rfl; exact C.noF (by omega) t (by simpa using x3')
    have o1 := C.above (m-2) (by omega) (by omega)
    obtain ⟨_,t2,⟨y,k,_⟩,_⟩ := (law_F x3').mp (G (m-2) (by omega) (by omega))
    rw [pt_F x3'] at o1
    have q0 : pt h (m+d-2) = pt g (m-2) + d := by
      rw [show m+d-2 = (m-2)+d by omega]; exact copy_pt G C (by omega) (by omega)
    rw [row_V e,row_V (by rw [E,e]; rfl),q0,pt_F x3']
    refine ⟨optMap_cons (move_two G C A k o1 (by omega)) (optMap_cons
      (move_one G C A o1 (by omega)) (optMap_cons (A.high t o1 (by omega)) (optMap_cons ?_
        (optMap_cons ?_ (optMap_two m1 m2))))),rfl⟩
    · rw [A.high (m-2) (by omega) (by omega)]; congr 1; omega
    · rw [A.high (m-1) (by omega) (by omega)]; congr 1; omega
end

/-- The copied tape: old shapes, the first new shape `k`, then shifted shapes. -/
def glue (g : ℕ → Kd) (st d n : ℕ) (k : Kd) (i : ℕ) : Kd :=
  if i < n then g i else if i = n then k else (g (i-d)).up st d
theorem glue_old {k : Kd} (l : m < n) : glue g st d n k m = g m := if_pos l
theorem glue_at {k : Kd} : glue g st d n k n = k := by simp [glue]
theorem glue_new {k : Kd} (sh : st+d = n) (l : st < m) :
    glue g st d n k (m+d) = (g m).up st d := by
  unfold glue; rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]

/-- A tape is lawful. -/
def Lawful (P : Pat) : Prop := ∃ g n, P = tape g n ∧ Good g (n+1)

/-- From a copy with its entry map to the result of the transient step. -/
theorem copy_step {t : Row} {k : Kd} (n2 : 2 ≤ n) (G : Good g (n+1))
    (e : row g (n+1) = (t,l)) (len : l+2 ≤ t.length)
    (e1 : fromEnd t (l+2) = st) (e2 : fromEnd t (l+1) = en) (se : st < en)
    (C : Copy g (glue g st d (n+1) k) st en (n+1) d)
    (A : Moves g (glue g st d (n+1) k) (apEntry t l) x st en (n+1) d)
    (first : optMap (apEntry t l) (row g st).1 = some (row (glue g st d (n+1) k) (n+1)).1 ∧
      (row (glue g st d (n+1) k) (n+1)).2 = (row g st).2) :
    ∃ Q, copied (tape g (n+1)) = some Q ∧ TrackA.Raw.M (tape g (n+1)) = some Q ∧ Lawful Q := by
  have p3 := C.three; have pn := C.en_le; have sh := C.shift
  have H := copy_good G C
  have c := copied_tape (h := glue g st d (n+1) k) n2 e len e1 e2 (by omega) se.le pn sh
    (fun i a b => row_congr (G.mono (by omega)) (fun j l => C.old j (by omega))
      (G i a (by omega)) a) (fun i a b => by
        rcases a.eq_or_lt with rfl|a
        · rw [sh]; exact first
        · exact move_row G C A a b)
  have H' : Good (glue g st d (n+1) k) (n+(en-st)+1) := H.mono (by omega)
  exact ⟨_,c,M_eq H' c,_,_,rfl,H'⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
