import LogicUnity.TrackA.RawBLP

/-!
# CROSS-ROOT: the shapes of the rows in the cone of a chain root

Every row of a tape reached from a chain root has one of seven shapes, and its entries are
determined by one or two references to earlier rows. This module has the shapes as data and the
laws that such a sequence of shapes satisfies. They are stated with functions `ℕ → Kd`; row
numbers begin at `1`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

/-- The shapes. `B`: the two base rows. `R`: `[0,1,2,n,n+1]/2`. `N a`: `[0,1,2,a,n,n+1]/3`.
`K b`: `[·,b,n,n+1]/1`. `F z`: `[·,·,z,n,n+1]/2`. `S t z`: `[·,·,t,z,n,n+1]/3`.
`V`: `[·,·,·,n-2,n-1,n,n+1]/3`. -/
inductive Kd
  | B | R | N (a : ℕ) | K (b : ℕ) | F (z : ℕ) | S (t z : ℕ) | V
  deriving DecidableEq, Repr
open Kd

/-- The third entry from the end of row `n`. -/
def pt (g : ℕ → Kd) (n : ℕ) : ℕ :=
  match g n with
  | B => n-1 | R => 2 | N a => a | K b => b | F z => z | S _ z => z | V => n-1

/-- The reference that a chain follows. -/
def link : Kd → Option ℕ
  | N a => some a | K b => some b | F z => some z | S _ z => some z | _ => none

/-- The reference that `Sp` follows: through `N` and `S` only. -/
def thru : Kd → Option ℕ
  | N a => some a | S _ z => some z | _ => none

/-- `Sp g q s`: `s` is met from `q` through rows `N`, `S`, ending at the latest at the first row
`K`, or just after the first row `F`. -/
inductive Sp (g : ℕ → Kd) : ℕ → ℕ → Prop
  | self (q : ℕ) : Sp g q q
  | cup {q z : ℕ} : g q = F z → Sp g q z
  | node {q r s : ℕ} : thru (g q) = some r → Sp g r s → Sp g q s

/-- `Top g q t`: the chain from `q` meets a row `F t`. -/
inductive Top (g : ℕ → Kd) : ℕ → ℕ → Prop
  | here {q t : ℕ} : g q = F t → Top g q t
  | step {q r t : ℕ} : link (g q) = some r → Top g r t → Top g q t

/-- What row `n` may do with a reference to `a`. -/
structure Free (g : ℕ → Kd) (a n : ℕ) : Prop where
  notV : g a ≠ V
  key : ∀ b, g a = K b → ∀ z, g b ≠ F z
  gap : ∀ t z, g a = S t z → a+1 < n → g (a+1) ≠ V
  low : ∀ i, a < i → i < n → a ≤ pt g i ∨ (Sp g a (pt g i) ∧ ∀ b, g i ≠ K b)

/-- All rows strictly between `b` and `n` refer to `b` or later. -/
def Over (g : ℕ → Kd) (b n : ℕ) : Prop := ∀ i, b < i → i < n → b ≤ pt g i

/-- Row `t` is a `K` over a row that is `N` or `S`. -/
def Key (g : ℕ → Kd) (t : ℕ) : Prop := ∃ y, g t = K y ∧ ∀ x, g y ≠ F x

/-- `N`, `F` or `S`. -/
def Nfs : Kd → Prop
  | N _ => True | F _ => True | S _ _ => True | _ => False

/-- The law of row `n`. -/
def Law (g : ℕ → Kd) (n : ℕ) : Prop :=
  match g n with
  | B => n ≤ 2
  | R => 3 ≤ n
  | N a => 3 ≤ a ∧ a < n ∧ Free g a n
  | K b => 3 ≤ b ∧ b < n ∧ Nfs (g b) ∧ Over g b n ∧ (∀ z, g b = F z → n = b+1) ∧
      (b+1 < n → g (b+1) ≠ V)
  | F z => 3 ≤ z ∧ z < n ∧ Key g z ∧ Over g z n
  | S t z => 3 ≤ t ∧ t < z ∧ z < n ∧ Key g t ∧ Over g t n ∧ Top g z t ∧ Free g z n
  | V => 5 ≤ n ∧ ∃ t, g (n-1) = S t (n-2) ∧ g (n-2) = F t

/-- All rows below `n` are lawful. -/
def Good (g : ℕ → Kd) (n : ℕ) : Prop := ∀ i, 1 ≤ i → i < n → Law g i

variable {g h : ℕ → Kd} {n m a b q r s t y z : ℕ}

theorem law_B (e : g n = B) : Law g n ↔ n ≤ 2 := by unfold Law; rw [e]
theorem law_R (e : g n = R) : Law g n ↔ 3 ≤ n := by unfold Law; rw [e]
theorem law_N (e : g n = N a) : Law g n ↔ 3 ≤ a ∧ a < n ∧ Free g a n := by unfold Law; rw [e]
theorem law_K (e : g n = K b) : Law g n ↔ 3 ≤ b ∧ b < n ∧ Nfs (g b) ∧ Over g b n ∧
    (∀ z, g b = F z → n = b+1) ∧ (b+1 < n → g (b+1) ≠ V) := by unfold Law; rw [e]
theorem law_F (e : g n = F z) : Law g n ↔ 3 ≤ z ∧ z < n ∧ Key g z ∧ Over g z n := by
  unfold Law; rw [e]
theorem law_S (e : g n = S t z) : Law g n ↔ 3 ≤ t ∧ t < z ∧ z < n ∧ Key g t ∧ Over g t n ∧
    Top g z t ∧ Free g z n := by unfold Law; rw [e]
theorem law_V (e : g n = V) : Law g n ↔ 5 ≤ n ∧ ∃ t, g (n-1) = S t (n-2) ∧ g (n-2) = F t := by
  unfold Law; rw [e]

theorem pt_N (e : g n = N a) : pt g n = a := by unfold pt; rw [e]
theorem pt_K (e : g n = K b) : pt g n = b := by unfold pt; rw [e]
theorem pt_F (e : g n = F z) : pt g n = z := by unfold pt; rw [e]
theorem pt_S (e : g n = S t z) : pt g n = z := by unfold pt; rw [e]
theorem pt_V (e : g n = V) : pt g n = n-1 := by unfold pt; rw [e]
theorem pt_R (e : g n = R) : pt g n = 2 := by unfold pt; rw [e]
theorem pt_link (e : link (g n) = some r) : pt g n = r := by
  unfold link at e; unfold pt; split at e <;> simp_all

/-- Every row refers to an earlier one. -/
theorem pt_lt (l : Law g n) (p : 1 ≤ n) : pt g n < n := by
  cases e : g n with
  | B => unfold pt; rw [e]; dsimp only; omega
  | R => rw [pt_R e]; exact (law_R e).mp l
  | N a => rw [pt_N e]; exact ((law_N e).mp l).2.1
  | K b => rw [pt_K e]; exact ((law_K e).mp l).2.1
  | F z => rw [pt_F e]; exact ((law_F e).mp l).2.1
  | S t z => rw [pt_S e]; exact ((law_S e).mp l).2.2.1
  | V => rw [pt_V e]; omega

/-- A linked row refers to row `3` or later. -/
theorem link_ge (l : Law g n) (e : link (g n) = some r) : 3 ≤ r := by
  cases k : g n with
  | B | R | V => rw [k] at e; cases e
  | N a => rw [k] at e; cases e; exact ((law_N k).mp l).1
  | K b => rw [k] at e; cases e; exact ((law_K k).mp l).1
  | F z => rw [k] at e; cases e; exact ((law_F k).mp l).1
  | S t z => rw [k] at e; cases e; have := (law_S k).mp l; omega

theorem thru_link (e : thru (g n) = some r) : link (g n) = some r := by
  unfold thru at e; unfold link; split at e <;> simp_all

/-! ## Chains -/

theorem Sp.le (G : Good g n) (h : Sp g q s) (l : q < n) (p : 3 ≤ q) : s ≤ q := by
  induction h with
  | self => exact le_rfl
  | cup e => exact ((law_F e).mp (G _ (by omega) l)).2.1.le
  | node e _ ih =>
    have L := G _ (by omega) l
    have a := pt_lt L (by omega)
    rw [pt_link (thru_link e)] at a
    have := ih (by omega) (link_ge L (thru_link e))
    omega

theorem Sp.ge (G : Good g n) (h : Sp g q s) (l : q < n) (p : 3 ≤ q) : 3 ≤ s := by
  induction h with
  | self => exact p
  | cup e => exact ((law_F e).mp (G _ (by omega) l)).1
  | node e _ ih =>
    have L := G _ (by omega) l
    have a := pt_lt L (by omega)
    rw [pt_link (thru_link e)] at a
    exact ih (by omega) (link_ge L (thru_link e))

theorem Top.lt (G : Good g n) (h : Top g q t) (l : q < n) (p : 3 ≤ q) : t < q := by
  induction h with
  | here e => exact ((law_F e).mp (G _ (by omega) l)).2.1
  | step e _ ih =>
    have L := G _ (by omega) l
    have a := pt_lt L (by omega)
    rw [pt_link e] at a
    have := ih (by omega) (link_ge L e)
    omega

theorem Top.trans (h : Top g q t) (k : Top g t s) : Top g q s := by
  induction h with
  | here e => exact .step (by rw [e]; rfl) k
  | step e _ ih => exact .step e (ih k)

/-- Two ends of one spine: the later one sees the earlier one. -/
theorem Sp.linear (G : Good g n) (h : Sp g q s) (k : Sp g q r) (l : q < n) (p : 3 ≤ q) :
    s ≤ r ∨ Sp g s r := by
  induction h with
  | self => exact .inr k
  | @cup q z e =>
    cases k with
    | self => exact .inl (Sp.le G (.cup e) l p)
    | cup e' => rw [e] at e'; cases e'; exact .inr (.self _)
    | node e' _ => rw [e] at e'; cases e'
  | @node q r' s e k' ih =>
    have L := G _ (by omega) l
    have a := pt_lt L (by omega)
    rw [pt_link (thru_link e)] at a
    have b := link_ge L (thru_link e)
    cases k with
    | self => exact .inl (by have := Sp.le G k' (by omega) b; omega)
    | cup e' => rw [e'] at e; cases e
    | node e' k => rw [e] at e'; cases e'; exact ih k (by omega) b

/-- The spine of a row whose chain meets `F t` stays at or above `t`. -/
theorem Top.spine (G : Good g n) (h : Top g q t) (k : Sp g q s) (l : q < n) (p : 3 ≤ q) :
    t ≤ s := by
  induction h with
  | here e =>
    cases k with
    | self => exact ((law_F e).mp (G _ (by omega) l)).2.1.le
    | cup e' => rw [e] at e'; cases e'; exact le_rfl
    | node e' _ => rw [e] at e'; cases e'
  | @step q r t e k' ih =>
    have L := G _ (by omega) l
    have a := pt_lt L (by omega)
    rw [pt_link e] at a
    have b := link_ge L e
    have c := k'.lt G (by omega) b
    cases k with
    | self => omega
    | cup e' => rw [e'] at e; cases e; omega
    | node e' k => rw [thru_link e'] at e; cases e; exact ih k (by omega) b

/-! ## The laws look back only -/

theorem Sp.congr (G : Good g n) (E : ∀ i < n, h i = g i) (k : Sp g q s) (l : q < n) (p : 3 ≤ q) :
    Sp h q s := by
  induction k with
  | self => exact .self _
  | cup e => exact .cup (by rw [E _ l,e])
  | node e _ ih =>
    have L := G _ (by omega) l
    have a := pt_lt L (by omega)
    rw [pt_link (thru_link e)] at a
    exact .node (by rw [E _ l,e]) (ih (by omega) (link_ge L (thru_link e)))

theorem Top.congr (G : Good g n) (E : ∀ i < n, h i = g i) (k : Top g q s) (l : q < n)
    (p : 3 ≤ q) : Top h q s := by
  induction k with
  | here e => exact .here (by rw [E _ l,e])
  | step e _ ih =>
    have L := G _ (by omega) l
    have a := pt_lt L (by omega)
    rw [pt_link e] at a
    exact .step (by rw [E _ l,e]) (ih (by omega) (link_ge L e))

theorem pt_congr (e : h n = g n) : pt h n = pt g n := by unfold pt; rw [e]

theorem Over.congr (E : ∀ i < n, h i = g i) (k : Over g b m) (l : m ≤ n) : Over h b m :=
  fun i x y => by rw [pt_congr (E i (by omega))]; exact k i x y

theorem Key.congr (G : Good g n) (E : ∀ i < n, h i = g i) (k : Key g t) (l : t < n) (p : 1 ≤ t) :
    Key h t := by
  obtain ⟨y,e,f⟩ := k
  have := ((law_K e).mp (G t p l)).2.1
  exact ⟨y,by rw [E _ l,e],fun x => by rw [E _ (by omega)]; exact f x⟩

theorem Free.congr (G : Good g n) (E : ∀ i < n, h i = g i) (k : Free g a m) (l : m ≤ n)
    (la : a < n) (p : 3 ≤ a) : Free h a m := by
  refine ⟨by rw [E _ la]; exact k.notV,fun b e z => ?_,fun t z e x => ?_,fun i x y => ?_⟩
  · rw [E _ la] at e
    have := ((law_K e).mp (G a (by omega) la)).2.1
    rw [E _ (by omega)]; exact k.key b e z
  · rw [E _ la] at e; rw [E _ (by omega)]; exact k.gap t z e x
  · rw [pt_congr (E i (by omega)),E i (by omega)]
    exact (k.low i x y).imp id fun w => ⟨w.1.congr G E la p,w.2⟩

/-- The law of row `n` depends on the rows up to `n`. -/
theorem Law.congr (G : Good g n) (E : ∀ i ≤ n, h i = g i) (k : Law g n) (p : 1 ≤ n) : Law h n := by
  have E' : ∀ i < n, h i = g i := fun i l => E i l.le
  have En := E n le_rfl
  cases e : g n with
  | B => exact (law_B (by rw [En,e])).mpr ((law_B e).mp k)
  | R => exact (law_R (by rw [En,e])).mpr ((law_R e).mp k)
  | N a =>
    obtain ⟨x,y,z⟩ := (law_N e).mp k
    exact (law_N (by rw [En,e])).mpr ⟨x,y,z.congr G E' le_rfl y x⟩
  | K b =>
    obtain ⟨x,y,z,u,v,w⟩ := (law_K e).mp k
    refine (law_K (by rw [En,e])).mpr ⟨x,y,by rw [E' _ y]; exact z,u.congr E' le_rfl,
      fun z' => by rw [E' _ y]; exact v z',fun l => by rw [E' _ l]; exact w l⟩
  | F z =>
    obtain ⟨x,y,u,v⟩ := (law_F e).mp k
    exact (law_F (by rw [En,e])).mpr ⟨x,y,u.congr G E' y (by omega),v.congr E' le_rfl⟩
  | S t z =>
    obtain ⟨x,y,u,v,w,a,b⟩ := (law_S e).mp k
    exact (law_S (by rw [En,e])).mpr ⟨x,y,u,v.congr G E' (by omega) (by omega),w.congr E' le_rfl,
      a.congr G E' u (by omega),b.congr G E' le_rfl u (by omega)⟩
  | V =>
    obtain ⟨x,t,u,v⟩ := (law_V e).mp k
    exact (law_V (by rw [En,e])).mpr ⟨x,t,by rw [E' _ (by omega),u],by rw [E' _ (by omega),v]⟩

theorem Good.congr (G : Good g n) (E : ∀ i < n, h i = g i) : Good h n := fun i p l =>
  Law.congr (fun j a b => G j a (by omega)) (fun j x => E j (by omega)) (G i p l) p

theorem Good.mono (G : Good g n) (l : m ≤ n) : Good g m := fun i a b => G i a (by omega)

theorem Good.snoc (G : Good g n) (l : Law g n) : Good g (n+1) := fun i a b => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp b with c|rfl
  · exact G i a c
  · exact l

/-! ## Shifts -/

/-- The shift of references: `a` and later rows move by `d`. -/
def up (a d x : ℕ) : ℕ := if x < a then x else x+d
theorem up_lt (l : r < a) : up a s r = r := if_pos l
theorem up_ge (l : a ≤ r) : up a s r = r+s := if_neg (by omega)

def Kd.up (a d : ℕ) : Kd → Kd
  | B => B | R => R | N x => N (Shape.up a d x) | K x => K (Shape.up a d x)
  | F x => F (Shape.up a d x) | S x y => S (Shape.up a d x) (Shape.up a d y) | V => V

theorem link_up (k : Kd) (e : link k = some r) (d : ℕ) :
    link (k.up a d) = some (up a d r) := by
  cases k <;> cases e <;> rfl
theorem thru_up (k : Kd) (e : thru k = some r) (d : ℕ) :
    thru (k.up a d) = some (up a d r) := by
  cases k <;> cases e <;> rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
