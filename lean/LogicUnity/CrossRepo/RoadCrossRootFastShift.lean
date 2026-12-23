import LogicUnity.CrossRepo.RoadCrossRootFastShape

/-!
# CROSS-ROOT: the laws of the row shapes are kept by copies

`copy_good`: a transient copy, whose first row is given separately. `open_good`: one round of the
opening of a limit row, which copies all rows from `a` on.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open Kd

variable {g h : ℕ → Kd} {n m a b d q r s t y z st en : ℕ}

/-- The reference of a shifted row. -/
theorem pt_up (L : Law g m) (e : h (m+d) = (g m).up a d) (pa : 3 ≤ a) (l : a ≤ m)
    (v : g m = V → a < m) : pt h (m+d) = up a d (pt g m) := by
  cases k : g m with
  | B => have := (law_B k).mp L; omega
  | V =>
    rw [k] at e
    have := v k
    rw [pt_V e,pt_V k,up_ge (by omega)]; omega
  | R => rw [k] at e; rw [pt_R e,pt_R k,up_lt (by omega)]
  | N x => rw [k] at e; rw [pt_N e,pt_N k]
  | K x => rw [k] at e; rw [pt_K e,pt_K k]
  | F x => rw [k] at e; rw [pt_F e,pt_F k]
  | S x y => rw [k] at e; rw [pt_S e,pt_S k]

/-! ## Transient copies -/

/-- What the first row of a copy must keep. -/
structure Heads (g h : ℕ → Kd) (st en n : ℕ) : Prop where
  law : Law h n
  nfs : Nfs (g st) → Nfs (h n)
  key : Key g st → Key h n
  top : ∀ t, t < st → Top g st t → Top h n t
  notV : h n ≠ V
  notF : ∀ z, h n ≠ F z
  isK : ∀ b, h n = K b → ∃ y, g st = K y

structure Copy (g h : ℕ → Kd) (st en n d : ℕ) : Prop where
  three : 3 ≤ st
  lt : st < n
  en_le : en ≤ n
  shift : st+d = n
  old : ∀ i < n, h i = g i
  new : ∀ i, st < i → i < en → h (i+d) = (g i).up st d
  above : Over g st n
  noF : st+1 < en → ∀ z, g st ≠ F z
  noV : st+1 < en → g (st+1) ≠ V
  first : Law h n
  heads : st+1 < en → Heads g h st en n

section
variable (G : Good g n) (C : Copy g h st en n d)
include G C

theorem copy_pt (l : st < m) (u : m < en) : pt h (m+d) = pt g m + d := by
  have := C.three; have := C.en_le
  rw [pt_up (G m (by omega) (by omega)) (C.new m l u) C.three l.le (fun _ => l),
    up_ge (C.above m l (by omega))]

theorem copy_sp (k : Sp g q s) (l : st < q) (u : q < en) (w : st ≤ s) : Sp h (q+d) (s+d) := by
  have := C.three; have := C.en_le
  induction k with
  | self => exact .self _
  | cup e => exact .cup (by rw [C.new _ l u,e,Kd.up,up_ge w])
  | @node q r s e k ih =>
    have L := G q (by omega) (by omega)
    have x := pt_lt L (by omega)
    have x3 := link_ge L (thru_link e)
    have o := C.above q l (by omega)
    rw [pt_link (thru_link e)] at x o
    refine .node (r := r+d) (by rw [C.new _ l u,thru_up _ e,up_ge o]) ?_
    rcases o.eq_or_lt with rfl|o
    · have := Sp.le G k (by omega) x3
      obtain rfl : s = st := by omega
      exact .self _
    · exact ih o (by omega) w

theorem copy_top (k : Top g q t) (l : st < q) (u : q < en) : Top h (q+d) (up st d t) := by
  have := C.three; have := C.en_le
  induction k with
  | here e => exact .here (by rw [C.new _ l u,e,Kd.up])
  | @step q r t e k ih =>
    have L := G q (by omega) (by omega)
    have x := pt_lt L (by omega)
    have x3 := link_ge L e
    have o := C.above q l (by omega)
    rw [pt_link e] at x o
    refine .step (r := r+d) (by rw [C.new _ l u,link_up _ e,up_ge o]) ?_
    rcases o.eq_or_lt with rfl|o
    · have := k.lt G (by omega) x3
      rw [up_lt this,C.shift]
      exact (C.heads (by omega)).top _ this k
    · exact ih o (by omega)

theorem copy_over (o : Over g b m) (l : st ≤ b) (u : m ≤ en) : Over h (b+d) (m+d) := by
  intro i x y
  obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,by omega⟩
  rw [copy_pt G C (by omega) (by omega)]
  have := o j (by omega) (by omega)
  omega

theorem copy_key (k : Key g t) (l : st ≤ t) (u : t < en) (w : st+1 < en) : Key h (t+d) := by
  have := C.three; have := C.en_le
  rcases l.eq_or_lt with rfl|l
  · rw [C.shift]; exact (C.heads w).key k
  obtain ⟨y,e,f⟩ := k
  have x := ((law_K e).mp (G t (by omega) (by omega))).2.1
  have o := C.above t l (by omega)
  rw [pt_K e] at o
  refine ⟨y+d,by rw [C.new _ l u,e,Kd.up,up_ge o],fun z => ?_⟩
  rcases o.eq_or_lt with rfl|o
  · rw [C.shift]; exact (C.heads w).notF z
  · rw [C.new _ o (by omega)]
    cases k : g y <;> simp only [Kd.up,ne_eq,reduceCtorEq,not_false_eq_true]
    exact (f _ k).elim

theorem copy_free (k : Free g a m) (l : st ≤ a) (am : a < m) (u : m < en) :
    Free h (a+d) (m+d) := by
  have := C.three; have := C.en_le
  have H := C.heads (by omega)
  refine ⟨?_,fun b e z => ?_,fun t z e x => ?_,fun i x y => ?_⟩
  · rcases l.eq_or_lt with rfl|l
    · rw [C.shift]; exact H.notV
    · rw [C.new _ l (by omega)]
      have := k.notV
      cases e : g a <;> simp_all [Kd.up]
  · have K' : Key g a → h b ≠ F z := fun w => by
      obtain ⟨y,e',f⟩ := copy_key G C w l (by omega) (by omega)
      rw [e] at e'; cases e'; exact f z
    rcases l.eq_or_lt with rfl|l
    · rw [C.shift] at e
      obtain ⟨y,e'⟩ := H.isK b e
      exact K' ⟨y,e',k.key y e'⟩
    · rw [C.new _ l (by omega)] at e
      cases e' : g a with
      | K y => exact K' ⟨y,e',k.key y e'⟩
      | _ => rw [e'] at e; cases e
  · rw [show a+d+1 = (a+1)+d by omega,C.new _ (by omega) (by omega)]
    have : g (a+1) ≠ V := by
      rcases l.eq_or_lt with rfl|l
      · exact C.noV (by omega)
      · rw [C.new _ l (by omega)] at e
        cases e' : g a with
        | S t' z' => exact k.gap t' z' e' (by omega)
        | _ => rw [e'] at e; cases e
    cases e : g (a+1) <;> simp_all [Kd.up]
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,by omega⟩
    rw [copy_pt G C (by omega) (by omega)]
    have o := C.above j (by omega) (by omega)
    rcases k.low j (by omega) (by omega) with w|⟨w,nk⟩
    · exact .inl (by omega)
    · rcases l.eq_or_lt with rfl|l
      · exact .inl (by omega)
      · refine .inr ⟨copy_sp G C w l (by omega) o,fun b => ?_⟩
        rw [C.new _ (by omega) (by omega)]
        cases e : g j <;> simp only [Kd.up,ne_eq,reduceCtorEq,not_false_eq_true]
        exact (nk _ e).elim

/-- The later rows of a transient copy are lawful. -/
theorem copy_law (l : st < m) (u : m < en) : Law h (m+d) := by
  have p3 := C.three; have pn := C.en_le; have sh := C.shift
  have H := C.heads (by omega)
  have L := G m (by omega) (by omega)
  have o := C.above m l (by omega)
  have E := C.new m l u
  have nF := C.noF (by omega)
  cases e : g m with
  | B => have := (law_B e).mp L; omega
  | R => rw [pt_R e] at o; omega
  | N x =>
    obtain ⟨_,x2,x3⟩ := (law_N e).mp L
    rw [pt_N e] at o
    exact (law_N (a := x+d) (by rw [E,e,Kd.up,up_ge o])).mpr
      ⟨by omega,by omega,copy_free G C x3 o x2 u⟩
  | K x =>
    obtain ⟨_,x2,x3,x4,x5,x6⟩ := (law_K e).mp L
    rw [pt_K e] at o
    refine (law_K (b := x+d) (by rw [E,e,Kd.up,up_ge o])).mpr
      ⟨by omega,by omega,?_,copy_over G C x4 o u.le,fun z k => ?_,fun k => ?_⟩
    · rcases o.eq_or_lt with rfl|o
      · rw [sh]; exact H.nfs x3
      · rw [C.new _ o (by omega)]
        revert x3; cases g x <;> exact id
    · rcases o.eq_or_lt with rfl|o
      · rw [sh] at k; exact (H.notF z k).elim
      · rw [C.new _ o (by omega)] at k
        cases e' : g x with
        | F z' => have := x5 z' e'; omega
        | _ => rw [e'] at k; cases k
    · rw [show x+d+1 = (x+1)+d by omega,C.new _ (by omega) (by omega)]
      have := x6 (by omega)
      cases e : g (x+1) <;> simp_all [Kd.up]
  | F x =>
    obtain ⟨_,x2,x3,x4⟩ := (law_F e).mp L
    rw [pt_F e] at o
    exact (law_F (z := x+d) (by rw [E,e,Kd.up,up_ge o])).mpr
      ⟨by omega,by omega,copy_key G C x3 o (by omega) (by omega),copy_over G C x4 o u.le⟩
  | S x y =>
    obtain ⟨x1,x2,x3,x4,x5,x6,x7⟩ := (law_S e).mp L
    rw [pt_S e] at o
    have T : Top h (y+d) (up st d x) := by
      rcases o.eq_or_lt with rfl|o
      · rw [up_lt x2,sh]; exact H.top _ x2 x6
      · exact copy_top G C x6 o (by omega)
    refine (law_S (t := up st d x) (z := y+d) (by rw [E,e,Kd.up,up_ge o])).mpr ?_
    by_cases w : x < st
    · rw [up_lt w] at T ⊢
      refine ⟨x1,by omega,by omega,x4.congr G C.old (by omega) (by omega),fun i i1 i2 => ?_,T,
        copy_free G C x7 o x3 u⟩
      rcases Nat.lt_or_ge i n with j|j
      · rw [pt_congr (C.old i j)]
        rcases Nat.lt_or_ge i m with j'|j'
        · exact x5 i i1 j'
        · have := C.above i (by omega) j; omega
      · obtain ⟨k,rfl⟩ : ∃ k, i = k+d := ⟨i-d,by omega⟩
        by_cases ks : st < k
        · rw [copy_pt G C ks (by omega)]
          have := C.above k ks (by omega); omega
        · obtain rfl : k = st := by omega
          have : Top g k x := by
            clear T
            have key : ∀ {q t}, Top g q t → t = x → k ≤ q → q < m → Top g k x := by
              intro q t K
              induction K with
              | @here q t f =>
                rintro rfl q1 q2
                rcases q1.eq_or_lt with rfl|q1
                · exact .here f
                · have := C.above q q1 (by omega)
                  rw [pt_F f] at this; omega
              | @step q r t f K' ih =>
                intro tx q1 q2
                rcases q1.eq_or_lt with rfl|q1
                · exact tx ▸ .step f K'
                · have o' := C.above q q1 (by omega)
                  have := pt_lt (G q (by omega) (by omega)) (by omega)
                  rw [pt_link f] at o' this
                  exact ih tx o' (by omega)
            exact key x6 rfl o (by omega)
          have T := H.top x w this
          rw [sh]
          cases T with
          | here f => rw [pt_F f]
          | step f T =>
            have Gh : Good h n := G.congr C.old
            have := pt_lt H.law (by omega)
            rw [pt_link f] at this ⊢
            exact (T.lt Gh this (link_ge H.law f)).le
    · rw [up_ge (by omega)] at T ⊢
      exact ⟨by omega,by omega,by omega,copy_key G C x4 (by omega) (by omega) (by omega),
        copy_over G C x5 (by omega) u.le,T,copy_free G C x7 o x3 u⟩
  | V =>
    obtain ⟨x1,t,x2,x3⟩ := (law_V e).mp L
    have a1 : m ≠ st+1 := by rintro rfl; exact C.noV (by omega) e
    have a2 : m ≠ st+2 := by rintro rfl; exact nF t (by simpa using x3)
    have o1 := C.above (m-2) (by omega) (by omega)
    rw [pt_F x3] at o1
    refine (law_V (by rw [E,e]; rfl)).mpr ⟨by omega,t+d,?_,?_⟩
    · rw [show m+d-1 = (m-1)+d by omega,C.new _ (by omega) (by omega),x2,Kd.up,up_ge o1,
        up_ge (by omega),show m-2+d = m+d-2 by omega]
    · rw [show m+d-2 = (m-2)+d by omega,C.new _ (by omega) (by omega),x3,Kd.up,up_ge o1]

/-- **A transient copy keeps the laws.** -/
theorem copy_good : Good h (n+(en-st)) := by
  have p3 := C.three; have pn := C.en_le; have sh := C.shift
  intro i a b
  rcases Nat.lt_trichotomy i n with l|rfl|l
  · exact G.congr C.old i a l
  · exact C.first
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,by omega⟩
    exact copy_law G C (by omega) (by omega)
end

/-! ## Openings -/

/-- As `Free`, and rows equal to row `a` are allowed. -/
structure Wide (g : ℕ → Kd) (a n : ℕ) : Prop where
  notV : g a ≠ V
  key : ∀ b, g a = K b → ∀ z, g b ≠ F z
  gap : ∀ t z, g a = S t z → a+1 < n → g (a+1) ≠ V
  low : ∀ i, a < i → i < n → a ≤ pt g i ∨ (Sp g a (pt g i) ∧ ∀ b, g i ≠ K b) ∨ g i = g a

theorem Free.wide (k : Free g a n) : Wide g a n :=
  ⟨k.notV,k.key,k.gap,fun i x y => (k.low i x y).imp_right .inl⟩

theorem Wide.mono (k : Wide g a n) (l : m ≤ n) : Wide g a m :=
  ⟨k.notV,k.key,fun t z e x => k.gap t z e (by omega),fun i x y => k.low i x (by omega)⟩

/-- The spine from `a`, seen from a row before `a`. -/
theorem Wide.range (G : Good g (a+1)) (W : Wide g a m) (p : 3 ≤ a) (nk : ∀ b, g a ≠ K b)
    (nr : g a ≠ R) (k : Sp g a q) {i : ℕ} (x : a ≤ i) (y : i < m) (c : q < a) :
    q ≤ pt g i ∨ (Sp g q (pt g i) ∧ ∀ b, g i ≠ K b) := by
  have low : ∀ s, Sp g a s → (∀ b, g i ≠ K b) → pt g i = s →
      q ≤ pt g i ∨ (Sp g q (pt g i) ∧ ∀ b, g i ≠ K b) := fun s w n e => by
    rw [e]; exact (Sp.linear G k w (by omega) p).imp id fun v => ⟨v,n⟩
  have self : ∀ j, g j = g a → j = i → q ≤ pt g i ∨ (Sp g q (pt g i) ∧ ∀ b, g i ≠ K b) := by
    rintro j e rfl
    refine low _ ?_ (by rw [e]; exact nk) rfl
    have L := G a (by omega) (by omega)
    cases f : g a with
    | B => have := (law_B f).mp L; omega
    | R => exact (nr f).elim
    | K b => exact (nk b f).elim
    | V => exact (W.notV f).elim
    | N u => rw [pt_N (e.trans f)]; exact .node (by rw [f]; rfl) (.self _)
    | F u => rw [pt_F (e.trans f)]; exact .cup f
    | S u v => rw [pt_S (e.trans f)]; exact .node (by rw [f]; rfl) (.self _)
  rcases x.eq_or_lt with rfl|x
  · exact self a rfl rfl
  rcases W.low i x y with w|w|w
  · exact .inl (by omega)
  · exact low _ w.1 w.2 rfl
  · exact self i w rfl

/-- A copy of row `a` itself. -/
theorem again (G : Good g (a+1)) (W : Wide g a m) (p : 3 ≤ a) (l : a < m) (e : g m = g a) :
    Law g m := by
  have L := G a (by omega) (by omega)
  cases f : g a with
  | B => exact absurd ((law_B f).mp L) (by omega)
  | R => exact (law_R (e.trans f)).mpr (by omega)
  | V => exact (W.notV f).elim
  | N u =>
    obtain ⟨x1,x2,x3⟩ := (law_N f).mp L
    refine (law_N (e.trans f)).mpr ⟨x1,by omega,x3.notV,x3.key,fun t z k _ => ?_,fun i i1 i2 => ?_⟩
    · rcases Nat.lt_or_ge (u+1) a with c|c
      · exact x3.gap t z k c
      · rw [show u+1 = a by omega,f]; simp
    · rcases Nat.lt_or_ge i a with c|c
      · exact x3.low i i1 c
      · exact W.range G p (by simp [f]) (by simp [f]) (.node (by rw [f]; rfl) (.self _)) c i2 x2
  | K u =>
    obtain ⟨x1,x2,x3,x4,x5,x6⟩ := (law_K f).mp L
    refine (law_K (e.trans f)).mpr ⟨x1,by omega,x3,fun i i1 i2 => ?_,
      fun z k => (W.key u f z k).elim,fun _ => ?_⟩
    · rcases Nat.lt_trichotomy i a with c|rfl|c
      · exact x4 i i1 c
      · rw [pt_K f]
      · rcases W.low i c i2 with w|w|w
        · omega
        · obtain ⟨w,_⟩ := w
          cases w with
          | self => omega
          | cup k => rw [f] at k; cases k
          | node k _ => rw [f] at k; cases k
        · rw [pt_K (w.trans f)]
    · rcases Nat.lt_or_ge (u+1) a with c|c
      · exact x6 c
      · rw [show u+1 = a by omega,f]; simp
  | F u =>
    obtain ⟨x1,x2,x3,x4⟩ := (law_F f).mp L
    refine (law_F (e.trans f)).mpr ⟨x1,by omega,x3,fun i i1 i2 => ?_⟩
    rcases Nat.lt_or_ge i a with c|c
    · exact x4 i i1 c
    · rcases W.range G p (by simp [f]) (by simp [f]) (.cup f) c i2 x2 with w|⟨w,_⟩
      · exact w
      · obtain ⟨y,k,_⟩ := x3
        cases w with
        | self => omega
        | cup k' => rw [k] at k'; cases k'
        | node k' _ => rw [k] at k'; cases k'
  | S u v =>
    obtain ⟨x1,x2,x3,x4,x5,x6,x7⟩ := (law_S f).mp L
    have R : ∀ i, a ≤ i → i < m → v ≤ pt g i ∨ (Sp g v (pt g i) ∧ ∀ b, g i ≠ K b) :=
      fun i c i2 => W.range G p (by simp [f]) (by simp [f]) (.node (by rw [f]; rfl) (.self _)) c i2 x3
    refine (law_S (e.trans f)).mpr ⟨x1,x2,by omega,x4,fun i i1 i2 => ?_,x6,
      x7.notV,x7.key,fun t z k _ => ?_,fun i i1 i2 => ?_⟩
    · rcases Nat.lt_or_ge i a with c|c
      · exact x5 i i1 c
      · rcases R i c i2 with w|⟨w,_⟩
        · omega
        · exact x6.spine G w (by omega) (by omega)
    · rcases Nat.lt_or_ge (v+1) a with c|c
      · exact x7.gap t z k c
      · rw [show v+1 = a by omega,f]; simp
    · rcases Nat.lt_or_ge i a with c|c
      · exact x7.low i i1 c
      · exact R i c i2

/-- A copy of a later row that refers to the spine of `a`. -/
theorem low_again (G : Good g n) (W : Wide g a m) (p : 3 ≤ a) {j : ℕ} (l : a < j) (jn : j < n)
    (jm : j < m) (e : g m = g j) (c : pt g j < a) (k : Sp g a (pt g j)) (nk : ∀ b, g j ≠ K b) :
    Law g m := by
  have L := G j (by omega) jn
  have Ga : Good g (a+1) := G.mono (by omega)
  have ns : ∀ q, Sp g a q → q < a → (∀ b, g a ≠ K b) ∧ g a ≠ R := by
    intro q w x
    cases w with
    | self => omega
    | cup k => rw [k]; simp
    | node k _ => refine ⟨fun b f => ?_,fun f => ?_⟩ <;> rw [f] at k <;> cases k
  obtain ⟨a1,a2⟩ := ns _ k c
  have R : ∀ i, j ≤ i → i < m →
      pt g j ≤ pt g i ∨ (Sp g (pt g j) (pt g i) ∧ ∀ b, g i ≠ K b) :=
    fun i i1 i2 => W.range Ga p a1 a2 k (by omega) i2 c
  cases f : g j with
  | B => exact absurd ((law_B f).mp L) (by omega)
  | R => exact (law_R (e.trans f)).mpr (by omega)
  | V => rw [pt_V f] at c; omega
  | K b => exact (nk b f).elim
  | N u =>
    obtain ⟨x1,x2,x3⟩ := (law_N f).mp L
    rw [pt_N f] at R c
    refine (law_N (e.trans f)).mpr ⟨x1,by omega,x3.notV,x3.key,
      fun t z k _ => x3.gap t z k (by omega),fun i i1 i2 => ?_⟩
    rcases Nat.lt_or_ge i j with c|c
    · exact x3.low i i1 c
    · exact R i c i2
  | F u =>
    obtain ⟨x1,x2,x3,x4⟩ := (law_F f).mp L
    rw [pt_F f] at R c
    refine (law_F (e.trans f)).mpr ⟨x1,by omega,x3,fun i i1 i2 => ?_⟩
    rcases Nat.lt_or_ge i j with c|c
    · exact x4 i i1 c
    · rcases R i c i2 with w|⟨w,_⟩
      · exact w
      · obtain ⟨y,k,_⟩ := x3
        cases w with
        | self => omega
        | cup k' => rw [k] at k'; cases k'
        | node k' _ => rw [k] at k'; cases k'
  | S u v =>
    obtain ⟨x1,x2,x3,x4,x5,x6,x7⟩ := (law_S f).mp L
    rw [pt_S f] at R c
    refine (law_S (e.trans f)).mpr ⟨x1,x2,by omega,x4,fun i i1 i2 => ?_,x6,
      x7.notV,x7.key,fun t z k _ => x7.gap t z k (by omega),fun i i1 i2 => ?_⟩
    · rcases Nat.lt_or_ge i j with c|c
      · exact x5 i i1 c
      · rcases R i c i2 with w|⟨w,_⟩
        · omega
        · exact x6.spine G w (by omega) (by omega)
    · rcases Nat.lt_or_ge i j with c|c
      · exact x7.low i i1 c
      · exact R i c i2

/-- If a chain from `a` or later meets `F t` with `t < a`, then the spine of `a` stays at or
above `t`, and so does the reference of `a`. -/
theorem Wide.above (G : Good g n) (W : Wide g a n) (p : 3 ≤ a) (kt : ∃ y, g t = K y)
    (k : Top g q t) (l : a ≤ q) (u : q < n) (c : t < a) :
    (∀ s, Sp g a s → t ≤ s) ∧ t ≤ pt g a := by
  have an : a < n := by omega
  have La := G a (by omega) an
  -- the case of a chain through `a` itself
  have self : Top g a t → (∀ s, Sp g a s → t ≤ s) ∧ t ≤ pt g a := fun k =>
    ⟨fun s w => k.spine G w an p,by
      cases k with
      | here e => rw [pt_F e]
      | step e k =>
        have := pt_lt La (by omega)
        rw [pt_link e] at this ⊢
        exact (k.lt G (by omega) (link_ge La e)).le⟩
  have low : ∀ r, Sp g a r → r < a → (r = t ∨ Top g r t) →
      (∀ s, Sp g a s → t ≤ s) ∧ t ≤ pt g a := fun r w x o => by
    have all : ∀ s, Sp g a s → t ≤ s := fun s v => by
      rcases Sp.linear G w v an p with y|y
      · rcases o with rfl|o
        · exact y
        · exact ((o.lt G (by omega) (Sp.ge G w an p)).le).trans y
      · rcases o with rfl|o
        · obtain ⟨b,k⟩ := kt
          cases y with
          | self => exact le_rfl
          | cup k' => rw [k] at k'; cases k'
          | node k' _ => rw [k] at k'; cases k'
        · exact o.spine G y (by omega) (Sp.ge G w an p)
    refine ⟨all,all _ ?_⟩
    cases w with
    | self => omega
    | cup k => rw [pt_F k]; exact .cup k
    | node k _ => rw [pt_link (thru_link k)]; exact .node k (.self _)
  induction k with
  | @here q t e =>
    rcases l.eq_or_lt with rfl|l
    · exact self (.here e)
    rcases W.low q l u with w|⟨w,_⟩|w
    · rw [pt_F e] at w; omega
    · rw [pt_F e] at w; exact low _ w c (.inl rfl)
    · exact self (.here (w ▸ e))
  | @step q r t e k ih =>
    rcases l.eq_or_lt with rfl|l
    · exact self (.step e k)
    have L := G q (by omega) u
    have x := pt_lt L (by omega)
    rw [pt_link e] at x
    by_cases y : a ≤ r
    · exact ih kt y (by omega) c self low
    rcases W.low q l u with w|⟨w,_⟩|w
    · rw [pt_link e] at w; omega
    · rw [pt_link e] at w; exact low _ w (by omega) (.inr k)
    · exact self (.step (w ▸ e) k)

structure Round (g h : ℕ → Kd) (a n d : ℕ) : Prop where
  three : 3 ≤ a
  lt : a < n
  shift : a+d = n
  old : ∀ i < n, h i = g i
  new : ∀ i, a ≤ i → i < n → h (i+d) = (g i).up a d
  wide : Wide g a n

section
variable (G : Good g n) (C : Round g h a n d)
include G C

theorem round_pt (l : a ≤ m) (u : m < n) : pt h (m+d) = up a d (pt g m) := by
  have := C.three
  refine pt_up (G m (by omega) u) (C.new m l u) C.three l fun e => ?_
  rcases l.eq_or_lt with rfl|l
  · exact (C.wide.notV e).elim
  · exact l

theorem round_same (e : g m = g a) (l : a ≤ m) (u : m < n) : h (m+d) = g a := by
  have p := C.three
  have L := G a (by omega) C.lt
  rw [C.new m l u,e]
  cases f : g a with
  | B | R | V => rfl
  | N x => rw [Kd.up,up_lt ((law_N f).mp L).2.1]
  | K x => rw [Kd.up,up_lt ((law_K f).mp L).2.1]
  | F x => rw [Kd.up,up_lt ((law_F f).mp L).2.1]
  | S x y => have := (law_S f).mp L; rw [Kd.up,up_lt (by omega),up_lt (by omega)]

theorem round_sp (k : Sp g q s) (l : q < n) (p : 3 ≤ q) : Sp h (up a d q) (up a d s) := by
  have := C.three
  induction k with
  | self => exact .self _
  | @cup q z e =>
    by_cases w : a ≤ q
    · rw [up_ge w]; exact .cup (by rw [C.new _ w l,e]; rfl)
    · have := ((law_F e).mp (G q (by omega) l)).2.1
      rw [up_lt (by omega),up_lt (by omega)]; exact .cup (by rw [C.old _ l,e])
  | @node q r s e _ ih =>
    have L := G q (by omega) l
    have x := pt_lt L (by omega)
    have x3 := link_ge L (thru_link e)
    rw [pt_link (thru_link e)] at x
    have ih := ih (by omega) x3
    by_cases w : a ≤ q
    · rw [up_ge w]; exact .node (by rw [C.new _ w l]; exact thru_up _ e d) ih
    · rw [up_lt (r := r) (by omega)] at ih
      rw [up_lt (r := q) (by omega)]; exact .node (by rw [C.old _ l,e]) ih

theorem round_top (k : Top g q t) (l : q < n) (p : 3 ≤ q) : Top h (up a d q) (up a d t) := by
  have := C.three
  induction k with
  | @here q z e =>
    by_cases w : a ≤ q
    · rw [up_ge w]; exact .here (by rw [C.new _ w l,e]; rfl)
    · have := ((law_F e).mp (G q (by omega) l)).2.1
      rw [up_lt (by omega),up_lt (by omega)]; exact .here (by rw [C.old _ l,e])
  | @step q r s e _ ih =>
    have L := G q (by omega) l
    have x := pt_lt L (by omega)
    have x3 := link_ge L e
    rw [pt_link e] at x
    have ih := ih (by omega) x3
    by_cases w : a ≤ q
    · rw [up_ge w]; exact .step (by rw [C.new _ w l]; exact link_up _ e d) ih
    · rw [up_lt (r := r) (by omega)] at ih
      rw [up_lt (r := q) (by omega)]; exact .step (by rw [C.old _ l,e]) ih

/-- The rows after `a` still refer to `a` or later, to the spine of `a`, or repeat row `a`. -/
theorem round_wide : Wide h a (n+d) := by
  have p := C.three; have la := C.lt; have sh := C.shift
  have W := C.wide
  have L := G a (by omega) la
  refine ⟨by rw [C.old _ la]; exact W.notV,fun b e z => ?_,fun t z e x => ?_,fun i x y => ?_⟩
  · rw [C.old _ la] at e
    have := ((law_K e).mp L).2.1
    rw [C.old _ (by omega)]; exact W.key b e z
  · rw [C.old _ la] at e
    rcases Nat.lt_or_ge (a+1) n with c|c
    · rw [C.old _ c]; exact W.gap t z e c
    · rw [show a+1 = a+d by omega,round_same G C rfl le_rfl la,e]; simp
  · rcases Nat.lt_or_ge i n with c|c
    · rw [pt_congr (C.old i c),C.old i c,C.old a la]
      exact (W.low i x c).imp_right fun w => w.imp_left fun w =>
        ⟨w.1.congr G C.old la p,w.2⟩
    · obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,by omega⟩
      rw [round_pt G C (by omega) (by omega),C.old a la]
      rcases (show a ≤ j by omega).eq_or_lt with rfl|c
      · exact .inr (.inr (round_same G C rfl le_rfl la))
      rcases W.low j c (by omega) with w|w|w
      · exact .inl (by rw [up_ge w]; omega)
      · by_cases v : a ≤ pt g j
        · exact .inl (by rw [up_ge v]; omega)
        · rw [up_lt (by omega)]
          refine .inr (.inl ⟨w.1.congr G C.old la p,fun b => ?_⟩)
          rw [C.new j (by omega) (by omega)]
          cases e : g j <;> simp only [Kd.up,ne_eq,reduceCtorEq,not_false_eq_true]
          exact (w.2 _ e).elim
      · exact .inr (.inr (round_same G C w c.le (by omega)))

theorem round_key (k : Key g t) (u : t < n) (p : 3 ≤ t) : Key h (up a d t) := by
  by_cases l : a ≤ t
  · obtain ⟨y,e,f⟩ := k
    have x := ((law_K e).mp (G t (by omega) u)).2.1
    rw [up_ge l]
    refine ⟨up a d y,by rw [C.new _ l u,e,Kd.up],fun z => ?_⟩
    by_cases o : a ≤ y
    · rw [up_ge o,C.new _ o (by omega)]
      cases k : g y <;> simp only [Kd.up,ne_eq,reduceCtorEq,not_false_eq_true]
      exact (f _ k).elim
    · rw [up_lt (by omega),C.old _ (by omega)]; exact f z
  · rw [up_lt (by omega)]
    exact k.congr G C.old u (by omega)

theorem round_over (o : Over g b m) (l : a ≤ b) (u : m ≤ n) : Over h (b+d) (m+d) := by
  intro i x y
  obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,by omega⟩
  have := o j (by omega) (by omega)
  rw [round_pt G C (by omega) (by omega),up_ge (by omega)]
  omega

theorem round_free (k : Free g q m) (l : a ≤ q) (qm : q < m) (u : m < n) :
    Free h (q+d) (m+d) := by
  have p := C.three
  have key : ∀ y, g q = K y → Key h (q+d) := fun y e => by
    have := round_key G C ⟨y,e,k.key y e⟩ (by omega) (by omega)
    rwa [up_ge l] at this
  refine ⟨?_,fun b e z => ?_,fun t z e x => ?_,fun i x y => ?_⟩
  · rw [C.new _ l (by omega)]
    have := k.notV
    cases e : g q <;> simp_all [Kd.up]
  · cases e' : g q with
    | K y => obtain ⟨y',f,f'⟩ := key y e'; rw [e] at f; cases f; exact f' z
    | _ => rw [C.new _ l (by omega),e'] at e; cases e
  · rw [show q+d+1 = (q+1)+d by omega,C.new _ (by omega) (by omega)]
    have : g (q+1) ≠ V := by
      cases e' : g q with
      | S t' z' => exact k.gap t' z' e' (by omega)
      | _ => rw [C.new _ l (by omega),e'] at e; cases e
    cases e : g (q+1) <;> simp_all [Kd.up]
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,by omega⟩
    rw [round_pt G C (by omega) (by omega)]
    rcases k.low j (by omega) (by omega) with w|⟨w,nk⟩
    · exact .inl (by rw [up_ge (by omega)]; omega)
    · refine .inr ⟨?_,fun b => ?_⟩
      · have := round_sp G C w (by omega) (by omega)
        rwa [up_ge l] at this
      · rw [C.new _ (by omega) (by omega)]
        cases e : g j <;> simp only [Kd.up,ne_eq,reduceCtorEq,not_false_eq_true]
        exact (nk _ e).elim

theorem round_law (l : a ≤ m) (u : m < n) : Law h (m+d) := by
  have p := C.three; have la := C.lt; have sh := C.shift
  have W := C.wide
  have L := G m (by omega) u
  have Gh : Good h n := G.congr C.old
  have Wh := (round_wide G C).mono (show m+d ≤ n+d by omega)
  have same : g m = g a → Law h (m+d) := fun e =>
    again (Gh.mono (by omega)) Wh p (by omega) (by rw [round_same G C e l u,C.old a la])
  rcases l.eq_or_lt with rfl|l
  · exact same rfl
  by_cases hi : pt g m < a
  · rcases W.low m l u with w|w|w
    · omega
    · refine low_again Gh Wh p l u (by omega) ?_ ?_ ?_ ?_
      · rw [C.old m u,C.new m l.le u]
        cases f : g m with
        | B | R | V => rfl
        | N x => rw [pt_N f] at hi; rw [Kd.up,up_lt hi]
        | K x => rw [pt_K f] at hi; rw [Kd.up,up_lt hi]
        | F x => rw [pt_F f] at hi; rw [Kd.up,up_lt hi]
        | S x y =>
          have := (law_S f).mp L
          rw [pt_S f] at hi; rw [Kd.up,up_lt hi,up_lt (by omega)]
      · rw [pt_congr (C.old m u)]; exact hi
      · rw [pt_congr (C.old m u)]; exact w.1.congr G C.old la p
      · rw [C.old m u]; exact w.2
    · exact same w
  have o : a ≤ pt g m := by omega
  have E := C.new m l.le u
  cases e : g m with
  | B => have := (law_B e).mp L; omega
  | R => rw [pt_R e] at o; omega
  | N x =>
    obtain ⟨_,x2,x3⟩ := (law_N e).mp L
    rw [pt_N e] at o
    exact (law_N (a := x+d) (by rw [E,e,Kd.up,up_ge o])).mpr
      ⟨by omega,by omega,round_free G C x3 o x2 u⟩
  | K x =>
    obtain ⟨_,x2,x3,x4,x5,x6⟩ := (law_K e).mp L
    rw [pt_K e] at o
    refine (law_K (b := x+d) (by rw [E,e,Kd.up,up_ge o])).mpr
      ⟨by omega,by omega,?_,round_over G C x4 o u.le,fun z k => ?_,fun k => ?_⟩
    · rw [C.new _ o (by omega)]
      revert x3; cases g x <;> exact id
    · rw [C.new _ o (by omega)] at k
      cases e' : g x with
      | F z' => have := x5 z' e'; omega
      | _ => rw [e'] at k; cases k
    · rw [show x+d+1 = (x+1)+d by omega,C.new _ (by omega) (by omega)]
      have := x6 (by omega)
      cases e : g (x+1) <;> simp_all [Kd.up]
  | F x =>
    obtain ⟨_,x2,x3,x4⟩ := (law_F e).mp L
    rw [pt_F e] at o
    have := round_key G C x3 (by omega) (by omega)
    rw [up_ge o] at this
    exact (law_F (z := x+d) (by rw [E,e,Kd.up,up_ge o])).mpr
      ⟨by omega,by omega,this,round_over G C x4 o u.le⟩
  | S x y =>
    obtain ⟨x1,x2,x3,x4,x5,x6,x7⟩ := (law_S e).mp L
    rw [pt_S e] at o
    have T := round_top G C x6 (by omega) (by omega)
    have Q := round_key G C x4 (by omega) x1
    rw [up_ge o] at T
    refine (law_S (t := up a d x) (z := y+d) (by rw [E,e,Kd.up,up_ge o])).mpr ?_
    by_cases w : x < a
    · rw [up_lt w] at T Q ⊢
      refine ⟨x1,by omega,by omega,Q,fun i i1 i2 => ?_,T,round_free G C x7 o x3 u⟩
      obtain ⟨v1,v2⟩ := W.above G p (by obtain ⟨y,f,_⟩ := x4; exact ⟨y,f⟩) x6 o (by omega) w
      rcases Nat.lt_trichotomy i a with j|rfl|j
      · rw [pt_congr (C.old i (by omega))]; exact x5 i i1 (by omega)
      · rw [pt_congr (C.old i (by omega))]; exact v2
      · rcases Wh.low i j i2 with k|⟨k,_⟩|k
        · omega
        · have Ga : Good g (a+1) := G.mono (by omega)
          have k' : Sp g a (pt h i) := k.congr Gh (fun i l => (C.old i l).symm) la p
          exact v1 _ k'
        · have : pt h i = pt g a := by
            have L := G a (by omega) la
            rw [C.old a la] at k
            cases f : g a with
            | B => have := (law_B f).mp L; omega
            | V => exact (W.notV f).elim
            | R => rw [pt_R (k.trans f),pt_R f]
            | N _ => rw [pt_N (k.trans f),pt_N f]
            | K _ => rw [pt_K (k.trans f),pt_K f]
            | F _ => rw [pt_F (k.trans f),pt_F f]
            | S _ _ => rw [pt_S (k.trans f),pt_S f]
          omega
    · rw [up_ge (by omega)] at T Q ⊢
      exact ⟨by omega,by omega,by omega,Q,round_over G C x5 (by omega) u.le,T,
        round_free G C x7 o x3 u⟩
  | V =>
    obtain ⟨x1,t,x2,x3⟩ := (law_V e).mp L
    have a1 : m ≠ a+1 := by
      rintro rfl; exact W.gap t (a+1-2) (by simpa using x2) u e
    refine (law_V (by rw [E,e]; rfl)).mpr ⟨by omega,up a d t,?_,?_⟩
    · rw [show m+d-1 = (m-1)+d by omega,C.new _ (by omega) (by omega),x2,Kd.up,
        up_ge (r := m-2) (by omega),show m-2+d = m+d-2 by omega]
    · rw [show m+d-2 = (m-2)+d by omega,C.new _ (by omega) (by omega),x3,Kd.up]

/-- **One round of an opening keeps the laws.** -/
theorem open_good : Good h (n+d) := by
  have p := C.three; have la := C.lt; have sh := C.shift
  intro i x y
  rcases Nat.lt_or_ge i n with l|l
  · exact G.congr C.old i x l
  · obtain ⟨j,rfl⟩ : ∃ j, i = j+d := ⟨i-d,by omega⟩
    exact round_law G C (by omega) (by omega)
end

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
