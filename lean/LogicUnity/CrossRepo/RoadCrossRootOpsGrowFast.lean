import LogicUnity.CrossRepo.RoadCrossRootOpsGrowSetup

/-!
# CROSS-ROOT: the number of names with `k` rows grows faster than every `a^k`

`numC k`: the number of names `u` with `rowsC u = k`.
* `row_shape`: a lawful row determines its shape. `name_of_nx`: a tape that can be extended in a chain cone is the least tape of a name.
* `Branch Q R L X`: every tape in state `Q` has `X` different extensions by `L` rows, all in state `R`. `branch_all`: with `m ≥ s+1+e` heads, `e²` more rows give `s^(0+1+…+(e-1))` tapes.
* `numC_mono`: `numC k ≤ numC (k+1)`. **`numC_many`**: `s^(s²) ≤ numC (217s²)` for `s ≥ 1`. **`numC_fast`**: for every `a` there is a `K` with `a^k < numC k` for all `k ≥ K`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Shape (Kd Good Law)
open Shape.Kd
variable {i j l m n p r t y z st a b c d e s L X L' X' : ℕ} {g h : ℕ → Kd} {k : Kd} {T : ℕ → ℕ}

/-! ## From tapes to names -/

/-- **A lawful row determines its shape.** -/
theorem row_shape (G : Shape.Good g (n+1)) (H : Shape.Good h (n+1)) (one : 1 ≤ n) (q : Shape.row g n = Shape.row h n) : g n = h n := by
  have key : ∀ {g : ℕ → Kd}, Shape.Good g (n+1) → ∀ t, 3 ≤ t → t < n → Shape.Key g t → 3 ≤ Shape.pt g (Shape.pt g t) := by
    rintro g G t a b ⟨y,k,_⟩
    obtain ⟨y1,y2,y3,_⟩ := (Shape.law_K k).mp (G t (by omega) (by omega))
    rw [Shape.pt_K k]; exact Shape.nfs_ge G y3 (by omega) (by omega)
  have B' : ∀ {g : ℕ → Kd}, Shape.Good g (n+1) → g n = B → n ≤ 2 := fun G e => (Shape.law_B e).mp (G n one (by omega))
  have notB : ∀ {g : ℕ → Kd}, Shape.Good g (n+1) → n ≤ 2 → g n = B := fun {g} G l => by
    have L := G n one (by omega)
    cases e : g n with
    | B => rfl
    | R => have := (Shape.law_R e).mp L; omega
    | N a => have := (Shape.law_N e).mp L; omega
    | K a => have := (Shape.law_K e).mp L; omega
    | F a => have := (Shape.law_F e).mp L; omega
    | S a b => have := (Shape.law_S e).mp L; omega
    | V => have := (Shape.law_V e).mp L; omega
  by_cases l : n ≤ 2
  · rw [notB G l,notB H l]
  have form : ∀ {g : ℕ → Kd}, Shape.Good g (n+1) → Shape.row g n = match g n with
      | B => ([],0) | R => ([0,1,2,n,n+1],2) | N a => ([0,1,2,a,n,n+1],3) | Kd.K b => ([Shape.pt g b,b,n,n+1],1)
      | F z => ([Shape.pt g (Shape.pt g z),Shape.pt g z,z,n,n+1],2) | S t z => ([Shape.pt g (Shape.pt g t),Shape.pt g t,t,z,n,n+1],3)
      | V => ([Shape.pt g (Shape.pt g (Shape.pt g (n-2))),Shape.pt g (Shape.pt g (n-2)),Shape.pt g (n-2),n-2,n-1,n,n+1],3) := fun {g} G => by
    cases e : g n with
    | B => exact absurd (B' G e) l
    | R => exact Shape.row_R e
    | N a => exact Shape.row_N e
    | K a => exact Shape.row_K e
    | F a => exact Shape.row_F e
    | S a b => exact Shape.row_S e
    | V => exact Shape.row_V e
  rw [form G,form H] at q
  have LG := G n one (by omega)
  have LH := H n one (by omega)
  cases e : g n <;> cases f : h n <;> rw [e,f] at q <;> simp only [Prod.mk.injEq,List.cons.injEq,and_true,reduceCtorEq,false_and,and_false] at q
  all_goals first
    | rfl
    | exact absurd (B' G e) l
    | exact absurd (B' H f) l
    | (congr 1 <;> omega)
    | skip
  all_goals
    exfalso
    first
    | (obtain ⟨t3,tz,zn,kt,_⟩ := (Shape.law_S e).mp LG; have := key G _ t3 (by omega) kt; omega)
    | (obtain ⟨t3,tz,zn,kt,_⟩ := (Shape.law_S f).mp LH; have := key H _ t3 (by omega) kt; omega)
    | (obtain ⟨t3,tz,kt,_⟩ := (Shape.law_F e).mp LG; have := key G _ t3 (by omega) kt; omega)
    | (obtain ⟨t3,tz,kt,_⟩ := (Shape.law_F f).mp LH; have := key H _ t3 (by omega) kt; omega)

theorem tape_shape (G : Shape.Good g (n+1)) (H : Shape.Good h (n+1)) (q : Shape.tape g n = Shape.tape h n) (a : 1 ≤ i) (b : i ≤ n) : g i = h i := by
  refine row_shape (G.mono (by omega)) (H.mono (by omega)) a ?_
  have := congrArg (fun P : Pat => P[i-1]?) q
  rw [Shape.tape_get (by omega),Shape.tape_get (by omega),show i-1+1 = i by omega] at this
  exact Option.some.inj this

/-- The rank of a tape of a chain cone is the ordinal of a name. -/
theorem name_of_cone {P : Pat} (w : Reaches (family epsStep i) P) : ∃ u : CNam, HasRankRaw P u.ord := by
  obtain ⟨x,r⟩ := ((rootAt epsilon_jump i).1.reached w).ranked
  have l : x ≤ ceilingAt (stage εF i) := (literal_rank_spectrum (rootAt epsilon_jump i).2).mp ⟨P,w,r⟩
  obtain ⟨u,e⟩ := CNam.ord_onto (x:=x) (by rw [PointerCover.Stack.height,Ordinal.lt_iSup_iff]; exact ⟨i+1,l.trans_lt (ceiling_strict epsilon_jump (Nat.lt_succ_self i))⟩)
  exact ⟨u,e ▸ r⟩
/-- **An early tape is the least tape of a name.** -/
theorem name_of_early {A : Pat} (h : Early A) : ∃ u : CNam, CNam.leastT u = A ∧ CNam.rowsC u = A.length := by
  obtain ⟨i,w⟩ := h.cone
  obtain ⟨u,r⟩ := name_of_cone w
  exact ⟨u,(CNam.leastT_unique h r).symm,CNam.rowsC_prefix h r⟩
theorem name_of_nx (n2 : 2 ≤ n) (h : Nx g n k) : ∃ u : CNam, CNam.leastT u = Shape.tape g n ∧ CNam.rowsC u = n := by
  obtain ⟨u,a,b⟩ := name_of_early (h.early n2)
  exact ⟨u,a,by rw [b,Shape.tape_length]⟩

/-! ## Branching -/

/-- Every tape in state `Q` has `X` different extensions by `L` rows in state `R`. -/
def Branch (Q R : (ℕ → Kd) → ℕ → Prop) (L X : ℕ) : Prop :=
  ∀ g n, Q g n → ∃ f : Fin X → ℕ → Kd, (∀ x, (∀ i ≤ n, f x i = g i) ∧ R (f x) (n+L)) ∧ ∀ x y, (∀ i ≤ n+L, f x i = f y i) → x = y

theorem Branch.comp {Q R W : (ℕ → Kd) → ℕ → Prop} (A : Branch Q R L X) (B : Branch R W L' X') : Branch Q W (L+L') (X*X') := by
  intro g n q
  obtain ⟨f,p,u⟩ := A g n q
  choose F P U using fun x => B (f x) (n+L) (p x).2
  refine ⟨fun x => F (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2,fun x => ⟨fun i l => ?_,?_⟩,fun x y e => ?_⟩
  · dsimp only; rw [(P _ _).1 i (by omega),(p _).1 i l]
  · rw [← Nat.add_assoc]; exact (P _ _).2
  · have e1 : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 := u _ _ fun i l => by
      have := e i (by omega); dsimp only at this; rwa [(P _ _).1 i l,(P _ _).1 i l] at this
    refine finProdFinEquiv.symm.injective (Prod.ext e1 (U (finProdFinEquiv.symm y).1 _ _ fun i l => ?_))
    have := e i (by omega); dsimp only at this; rw [e1] at this; exact this
theorem Branch.one {Q R : (ℕ → Kd) → ℕ → Prop} (A : ∀ g n, Q g n → ∃ h, (∀ i ≤ n, h i = g i) ∧ R h (n+L)) : Branch Q R L 1 := by
  intro g n q
  obtain ⟨h,a,b⟩ := A g n q
  exact ⟨fun _ => h,fun _ => ⟨a,b⟩,fun x y _ => Subsingleton.elim x y⟩

/-- `S (T i) z` can follow. -/
def Outer (T : ℕ → ℕ) (m z i : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop := 2 ≤ n ∧ HeadLab g T m n ∧ Nx g n (S (T i) z)
/-- Some row `p` is `S (T i) z`, and `S (T j) p` can follow. -/
def Inner (T : ℕ → ℕ) (m z i j : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop := 2 ≤ n ∧ HeadLab g T m n ∧ ∃ p ≤ n, g p = S (T i) z ∧ Nx g n (S (T j) p)

/-- After a row with a smaller label, the same label can refer to that row. -/
theorem Nx.pick (H : HeadLab g T m n) (n2 : 2 ≤ n) (a : 1 ≤ j) (l : j < i) (b : i ≤ m) (h1 : Nx g n (S (T i) z)) :
    Nx (ext g n (S (T j) z)) (n+1) (S (T j) (n+1)) := (h1.lower H n2 a l b).2.upK (by omega) ext_new

theorem HeadLab.ext (H : HeadLab g T m n) (one : 1 ≤ m) : HeadLab (ext g n k) T m (n+1) := H.congr one (fun _ l => ext_old l) (by omega)

theorem branch_in (a : 1 ≤ i) (b : i+1 ≤ m) : Branch (Outer T m z (i+1)) (Inner T m z i i) 1 1 := .one fun g n ⟨n2,H,q⟩ =>
  ⟨ext g n (S (T i) z),fun _ l => ext_old l,by omega,H.ext (by omega),n+1,le_rfl,ext_new,q.pick H n2 a (by omega) b⟩

theorem branch_out : Branch (Inner T m z i j) (Outer T m z i) 0 1 := .one fun g n ⟨n2,H,p,pn,e,q⟩ =>
  ⟨g,fun _ _ => rfl,n2,H,e ▸ (q.downS n2).back n2⟩

/-- **Two rows, of which the second has `s` choices.** -/
theorem branch_two (a : s < j) (b : j+1 ≤ m) : Branch (Inner T m z i (j+1)) (Inner T m z i j) 2 s := by
  rintro g n ⟨n2,H,p,pn,e,q⟩
  have q1 := q.pick H n2 (j:=j) (by omega) (by omega) b
  have H1 := H.ext (k:=S (T j) p) (by omega)
  refine ⟨fun x => ext (ext g n (S (T j) p)) (n+1) (S (T (x.1+1)) (n+1)),fun x => ⟨fun i l => by dsimp only; rw [ext_old (by omega),ext_old l],by omega,H1.ext (by omega),p,by omega,?_,?_⟩,fun x y h => ?_⟩
  · dsimp only; rw [ext_old (by omega),ext_old pn]; exact e
  · have := x.2
    have q2 := q1.pick H1 (by omega) (j:=x.1+1) (by omega) (by omega) (by omega)
    have q3 := (q2.downS (by omega)).back (by omega)
    rw [ext_new] at q3
    have q4 := (q3.downS (by omega)).back (by omega)
    rwa [ext_old le_rfl,ext_new] at q4
  · have := h (n+2) le_rfl
    dsimp only at this
    rw [ext_new,ext_new] at this
    have f : T (x.1+1) = T (y.1+1) := by injection this
    have hx := x.2; have hy := y.2
    rcases Nat.lt_trichotomy x.1 y.1 with c|c|c
    · have := H.lt (i:=x.1+1) (j:=y.1+1) (by omega) (by omega) (by omega); omega
    · exact Fin.ext c
    · have := H.lt (i:=y.1+1) (j:=x.1+1) (by omega) (by omega) (by omega); omega

theorem branch_inner : ∀ d, s+1+d ≤ m → Branch (Inner T m z i (s+1+d)) (Inner T m z i (s+1)) (2*d) (s^d)
  | 0, _ => .one fun g n q => ⟨g,fun _ _ => rfl,q⟩
  | d+1, l => by
    have := (branch_two (T:=T) (z:=z) (i:=i) (s:=s) (j:=s+1+d) (m:=m) (by omega) (by omega)).comp (branch_inner d (by omega))
    rwa [show 2+2*d = 2*(d+1) by ring,show s*s^d = s^(d+1) by ring] at this

theorem branch_outer (l : s+1+d+1 ≤ m) : Branch (Outer T m z (s+1+d+1)) (Outer T m z (s+1+d)) (2*d+1) (s^d) := by
  have := ((branch_in (T:=T) (z:=z) (i:=s+1+d) (by omega) l).comp (branch_inner d (by omega))).comp branch_out
  rwa [show 1+2*d+0 = 2*d+1 by ring,show 1*s^d*1 = s^d by ring] at this

/-- **With `m ≥ s+1+e` heads, `e²` rows more give `s^(0+1+…+(e-1))` tapes.** -/
theorem branch_all : ∀ e, s+1+e ≤ m → Branch (Outer T m z (s+1+e)) (Outer T m z (s+1)) (e^2) (s^(∑ d ∈ Finset.range e, d))
  | 0, _ => .one fun g n q => ⟨g,fun _ _ => rfl,q⟩
  | e+1, l => by
    have := (branch_outer (T:=T) (z:=z) (s:=s) (d:=e) (m:=m) l).comp (branch_all e (by omega))
    rwa [show 2*e+1+e^2 = (e+1)^2 by ring,← pow_add,Nat.add_comm e (Finset.sum _ _),← Finset.sum_range_succ] at this

/-! ## The number of names with `k` rows -/
namespace CNam
variable {u v : CNam}

/-- The number of names with `k` rows. -/
noncomputable def numC (k : ℕ) : ℕ := {u : CNam | rowsC u = k}.ncard

theorem numC_pos (h : 2 ≤ k') : 1 ≤ numC k' := (Set.ncard_pos (names_eq_fin k')).mpr (names_least k' h)
/-- **More rows, at least as many names.** -/
theorem numC_succ (k : ℕ) : numC k ≤ numC (k+1) :=
  Set.ncard_le_ncard_of_injOn (fun u => u+1) (fun u h => by show rowsC (u+1) = k+1; rw [rowsC_succ,show rowsC u = k from h])
    (fun u _ v _ h => ord_inj (one_inj (by have := congrArg ord h; simpa [ord_add,ord_one] using this))) (names_eq_fin _)
theorem numC_mono : Monotone numC := monotone_nat_of_le_succ numC_succ

/-- A family of different tapes that can be extended gives names. -/
theorem numC_ge {f : Fin X → ℕ → Kd} (n2 : 2 ≤ n) (F : ∀ x, ∃ k, Nx (f x) n k) (I : ∀ x y, (∀ i, 1 ≤ i → i ≤ n → f x i = f y i) → x = y) : X ≤ numC n := by
  choose k hk using F
  choose u e r using fun x => name_of_nx n2 (hk x)
  have inj : Function.Injective u := fun x y h => I x y fun i a b =>
    tape_shape ((hk x).inC n2).good ((hk y).inC n2).good (by rw [← e x,← e y,h]) a b
  have := Set.ncard_le_ncard (s:=Set.range u) (t:={u | rowsC u = n}) (by rintro _ ⟨x,rfl⟩; exact r x) (names_eq_fin n)
  rwa [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin] at this

/-- **At least `s^(s²)` names have `217s²` rows.** -/
theorem numC_many (s : ℕ) (one : 1 ≤ s) : s^(s^2) ≤ numC (217*s^2) := by
  obtain ⟨g,T,n,n2,le,H,q⟩ := setup (s+1+(2*s+1)) (by omega)
  obtain ⟨f,p,I⟩ := branch_all (T:=T) (z:=n) (s:=s) (m:=s+1+(2*s+1)) (2*s+1) le_rfl g n ⟨n2,H,q⟩
  have A := numC_ge (n:=n+(2*s+1)^2) (by omega) (fun x => ⟨_,(p x).2.2.2⟩) fun x y h => I x y fun i l => by
    rcases Nat.eq_zero_or_pos i with rfl|c
    · rw [(p x).1 0 (by omega),(p y).1 0 (by omega)]
    · exact h i c l
  have E : s^2 ≤ ∑ d ∈ Finset.range (2*s+1), d := by
    have := Finset.sum_range_id_mul_two (2*s+1)
    rw [Nat.add_sub_cancel] at this; nlinarith
  refine (Nat.pow_le_pow_right one E).trans (A.trans (numC_mono ?_))
  nlinarith

/-- From `s^(s²) ≤ f (C·s²)` to all exponential functions. -/
theorem beats_exp {f : ℕ → ℕ} {C : ℕ} (C0 : 1 ≤ C) (mono : Monotone f) (h : ∀ s, 1 ≤ s → s^(s^2) ≤ f (C*s^2)) (a : ℕ) : ∃ K, ∀ k, K ≤ k → a^k < f k := by
  -- with `s² ≤ k/C < (s+1)²` and `s ≥ (a+1)^(4C)+1`
  obtain ⟨b,hb⟩ : ∃ b, b = (a+1)^(4*C) := ⟨_,rfl⟩
  have b1 : 1 ≤ b := hb ▸ Nat.one_le_pow _ _ (by omega)
  refine ⟨C*(b+1)^2,fun k hk => ?_⟩
  obtain ⟨s,s1,s2⟩ : ∃ s, C*s^2 ≤ k ∧ k < C*(s+1)^2 := by
    refine ⟨Nat.sqrt (k/C),?_,?_⟩
    · exact (Nat.mul_le_mul_left C (Nat.sqrt_le' (k/C))).trans (Nat.mul_div_le k C)
    · have := Nat.lt_succ_sqrt' (k/C)
      rw [Nat.div_lt_iff_lt_mul (by omega)] at this
      rwa [Nat.mul_comm]
  have qs : b+1 ≤ s := by
    by_contra c
    have : C*(s+1)^2 ≤ C*(b+1)^2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) 2)
    omega
  have s0 : 1 ≤ s := by omega
  have ks : k ≤ 4*C*s^2 := by
    have : (s+1)^2 ≤ 4*s^2 := by nlinarith
    have := Nat.mul_le_mul_left C this
    rw [show 4*C*s^2 = C*(4*s^2) by ring]; omega
  calc a^k ≤ (a+1)^k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (a+1)^(4*C*s^2) := Nat.pow_le_pow_right (by omega) ks
    _ = b^(s^2) := by rw [hb,pow_mul]
    _ < s^(s^2) := Nat.pow_lt_pow_left (by omega) (by positivity)
    _ ≤ f (C*s^2) := h s s0
    _ ≤ f k := mono s1
/-- **`numC` grows faster than every exponential function.** -/
theorem numC_fast (a : ℕ) : ∃ K, ∀ k, K ≤ k → a^k < numC k := beats_exp (by omega) numC_mono numC_many a
end CNam
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.numC_many
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.numC_fast
