import LogicUnity.CrossRepo.RoadCrossRootOpsNestStep
import LogicUnity.CrossRepo.RoadCrossRootOpsNestWqo
/-!
# CROSS-ROOT: embeddings of the rows of tapes

`kdAt P i`: the shape of row `i`, read from the tape. `kno g i`: the kind and the level of a row, `(0,0)` for `R`, `(0,1)` for `N`, `(0,l+1)` for `S t z` with a label `t` of level `l`, `(1,0)` for `K` and `F`, `(2,0)` for `V`.
`NestEmb P Q`: there is a strictly increasing map `f` of the rows of `P` into the rows of `Q`, `2 ↦ 2`, such that
* row `f i` has the same `kno` as row `i`;
* the chain of references from row `f i` leads to `f (pt i)`, and all rows of the chain strictly between have at least the `kno` of row `i` (the gap condition).
Results: `NestEmb` is decidable (`decNestEmb`, a finite search). For tapes with the laws `NestL W`: `NestL.emb_iff` (it is the relation `RMap` on depth and number), `NestL.refl`, `NestL.trans`,
* **`NestL.not_lx`**: an embedding excludes that the second tape is smaller in the order of the rows;
* **`nestL_wqo`**: for each `W` it is a well-quasi-order.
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
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open Kd
open Nest (Cd Mat SL Lx RMap Gr Par Up)
variable {g h g' h' : ℕ → Kd} {f f' : ℕ → ℕ} {n m k a b c d q r s t y z x l j p i W : ℕ} {P Q : Pat}

/-! ## Kind and level -/

/-- Kind and level of a row. -/
def kno (g : ℕ → Kd) (i : ℕ) : ℕ × ℕ :=
  match g i with
  | B => (0,0) | R => (0,0) | N _ => (0,1) | S t _ => (0,lvl g t+1) | K _ => (1,0) | F _ => (1,0) | V => (2,0)
/-- The order of the kinds and levels. -/
def kle (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2
instance : DecidableRel kle := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem num_kno : num W g i = if (kno g i).1 = 0 then (kno g i).2 else W+1+(kno g i).1 := by
  unfold num kno; cases g i <;> rfl
theorem kno_sh : (kno g i).1 = 0 ∨ kno g i = (1,0) ∨ kno g i = (2,0) := by
  unfold kno; cases g i <;> simp
/-- The levels are at most `W`. -/
def Bd (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop := ∀ i, 3 ≤ i → i ≤ n → (kno g i).1 = 0 → (kno g i).2 ≤ W+1
theorem CoreL.bd (C : CoreL W g n) : Bd W g n := fun i a b e => by
  cases c : g i with
  | S t z => have := C.top (by omega) b c; rw [num_S c] at this; simpa [kno,c] using this
  | _ => simp [kno,c]
theorem NestL.bd (T : NestL W g n) : Bd W g n := by
  rcases T.tame with C|⟨m,_,_,_,rfl,C,_,_,_,v,_⟩
  · exact C.bd
  · intro i a b e
    rcases b.eq_or_lt with rfl|b
    · simp [kno,v] at e
    · exact C.bd i a (by omega) e
theorem num_eq_iff (a : (kno g i).1 = 0 → (kno g i).2 ≤ W+1) (b : (kno h j).1 = 0 → (kno h j).2 ≤ W+1) : num W g i = num W h j ↔ kno g i = kno h j := by
  constructor
  · intro e
    rw [num_kno,num_kno] at e
    rcases kno_sh (g:=g) (i:=i) with c|c|c <;> rcases kno_sh (g:=h) (i:=j) with c'|c'|c' <;>
      first | exact c.trans c'.symm | (simp only [c,c',Prod.mk.injEq] at *; simp at *; omega) | (have a := a c; have b := b c'; rw [c,c'] at e; simp at e; exact Prod.ext (c.trans c'.symm) e) |
        (have a := a c; rw [c,c'] at e; simp at e; omega) | (have b := b c'; rw [c,c'] at e; simp at e; omega) | (rw [c,c'] at e; simp at e) | rw [c,c']
  · intro e; rw [num_kno,num_kno,e]
theorem num_le_iff (a : (kno g i).1 = 0 → (kno g i).2 ≤ W+1) (b : (kno h j).1 = 0 → (kno h j).2 ≤ W+1) : num W g i ≤ num W h j ↔ kle (kno g i) (kno h j) := by
  rw [num_kno,num_kno]; unfold kle
  rcases kno_sh (g:=g) (i:=i) with c|c|c <;> rcases kno_sh (g:=h) (i:=j) with c'|c'|c' <;> simp only [c,c'] at * <;> simp at * <;> omega

/-! ## References and depth -/

/-- Every row after row 2 refers to an earlier row, and the rows between are deeper than that row. -/
def Dp (g : ℕ → Kd) (n : ℕ) : Prop := ∀ i, 3 ≤ i → i ≤ n → 2 ≤ pt g i ∧ pt g i < i ∧ ∀ r, pt g i < r → r ≤ i → dep g (pt g i) < dep g r

theorem CoreL.dp (C : CoreL W g n) : Dp g n := by
  have lt : ∀ i, 1 ≤ i → i ≤ n → pt g i < i := fun i a b => pt_lt (C.good i a (by omega)) a
  have lk : ∀ i, 3 ≤ i → i ≤ n → g i = R ∨ ∃ z, link (g i) = some z ∧ 3 ≤ z := fun i a b => by
    cases e : g i with
    | B => have := (law_B e).mp (C.good i (by omega) (by omega)); omega
    | R => exact .inl rfl
    | V => exact absurd e (C.noV i (by omega) b)
    | N z => exact .inr ⟨z,rfl,(ref_N C.good (by omega) b e).1⟩
    | K z => exact .inr ⟨z,rfl,(ref_K C.good (by omega) b e).1⟩
    | F z => exact .inr ⟨z,rfl,(ref_F C.good (by omega) b e).1⟩
    | S t z => exact .inr ⟨z,rfl,by have := ref_S C.good (by omega) b e; omega⟩
  have two : ∀ i, 3 ≤ i → i ≤ n → 2 ≤ pt g i := fun i a b => by
    rcases lk i a b with e|⟨z,e,z3⟩
    · rw [pt_R e]
    · rw [pt_link e]; omega
  have root := dep_ov (g:=g) (st:=2) (m:=n) fun i a b => ⟨two i a b,lt i (by omega) b⟩
  intro i a b
  refine ⟨two i a b,lt i (by omega) b,?_⟩
  rcases lk i a b with e|⟨z,e,z3⟩
  · rw [pt_R e]; exact fun r u v => root r u (by omega)
  · rw [pt_link e]; exact C.deep (by omega) b e
theorem NestL.dp (T : NestL W g n) : Dp g n := by
  rcases T.tame with C|⟨m,_,_,_,rfl,C,_,_,_,v,_⟩
  · exact C.dp
  · intro i a b
    rcases b.eq_or_lt with rfl|b
    · have : pt g (m+2) = m+1 := pt_V v
      rw [this]
      refine ⟨by omega,by omega,fun r u w => ?_⟩
      obtain rfl : r = m+2 := by omega
      rw [dep_succ (n:=m+2) (by omega),this]; omega
    · exact C.dp i a (by omega)
theorem Dp.dep (D : Dp g n) (a : 3 ≤ i) (b : i ≤ n) : dep g i = dep g (pt g i)+1 := dep_succ (D i a b).2.1
theorem Dp.gr (D : Dp g n) : Gr (Shape.dep g) n := by
  refine ⟨dep_ov fun i a b => ⟨(D i a b).1,(D i a b).2.1⟩,fun i a b => ?_⟩
  have q := D (i+1) (by omega) b
  rw [D.dep (by omega) b]
  rcases (show pt g (i+1) ≤ i by omega).eq_or_lt with e|e
  · rw [e]
  · have := q.2.2 i e (by omega); omega
theorem Dp.par (D : Dp g n) (a : 3 ≤ i) (b : i ≤ n) : Par (Shape.dep g) (pt g i) i := ⟨(D i a b).2.1,D.dep a b,(D i a b).2.2⟩
theorem Dp.of_par (D : Dp g n) (z2 : 2 ≤ z) (b : i ≤ n) (H : Par (Shape.dep g) z i) : 3 ≤ i ∧ pt g i = z := by
  have i3 : 3 ≤ i := by have := H.1; omega
  have q := D.par i3 b
  refine ⟨i3,?_⟩
  rcases Nat.lt_trichotomy (pt g i) z with v|v|v
  · have := q.2.2 z v H.1.le; have := q.2.1; have := H.2.1; omega
  · exact v
  · have := H.2.2 _ v q.1.le; have := q.2.1; have := H.2.1; omega
theorem Up.trans' {e : ℕ → ℕ} (A : Up e r s) (B : Up e s t) : Up e r t := ⟨A.1.trans B.1,fun r' u v => by
  rcases Nat.lt_or_ge s r' with w|w
  · have := B.2 r' w v; have := A.2 s A.1 le_rfl; omega
  · exact A.2 r' u w⟩
/-- A row above `i` is the parent of `i` or above it. -/
theorem Dp.up_pt (D : Dp g n) (a : 3 ≤ i) (b : i ≤ n) (H : Up (Shape.dep g) r i) : r = pt g i ∨ Up (Shape.dep g) r (pt g i) := by
  have q := D.par a b
  rcases Nat.lt_trichotomy r (pt g i) with v|v|v
  · exact .inr ⟨v,fun r' u w => H.2 r' u (by have := q.1; omega)⟩
  · exact .inl v
  · have := q.2.2 r v H.1.le; have := H.2 i H.1 le_rfl; have := q.2.1; omega

/-- The chain of references from `x` leads to `a`, through rows of at least the kind and level `c`. -/
def Chn (c : ℕ × ℕ) (h : ℕ → Kd) (m a x : ℕ) : Prop := ∃ k < m+1, 1 ≤ k ∧ (pt h)^[k] x = a ∧ ∀ j < k, 1 ≤ j → 3 ≤ (pt h)^[j] x ∧ kle c (kno h ((pt h)^[j] x))
instance {c : ℕ × ℕ} : Decidable (Chn c h m a x) := inferInstanceAs (Decidable (∃ k < m+1, _))

theorem Dp.chn_up (D : Dp h m) : ∀ k x, 1 ≤ k → 3 ≤ x → x ≤ m → (pt h)^[k] x = a → (∀ j < k, 1 ≤ j → 3 ≤ (pt h)^[j] x) → Up (Shape.dep h) a x ∧
    ∀ r, a < r → Up (Shape.dep h) r x → ∃ j < k, 1 ≤ j ∧ (pt h)^[j] x = r := by
  intro k
  induction k with
  | zero => intro x h; omega
  | succ k ih =>
    intro x _ x3 xm e t
    have q := D.par x3 xm
    rcases Nat.eq_zero_or_pos k with rfl|k1
    · obtain rfl : pt h x = a := by simpa using e
      refine ⟨⟨q.1,q.2.2⟩,fun r u v => ?_⟩
      rcases D.up_pt x3 xm v with w|w
      · omega
      · have := w.1; omega
    · rw [Function.iterate_succ_apply] at e
      have y3 : 3 ≤ pt h x := by have := t 1 (by omega) le_rfl; simpa using this
      obtain ⟨I1,I2⟩ := ih (pt h x) k1 y3 (by have := q.1; omega) e fun j a b => by
        have := t (j+1) (by omega) (by omega); rwa [Function.iterate_succ_apply] at this
      refine ⟨Up.trans' I1 ⟨q.1,q.2.2⟩,fun r u v => ?_⟩
      rcases D.up_pt x3 xm v with rfl|w
      · exact ⟨1,by omega,le_rfl,by simp⟩
      · obtain ⟨j,j1,j2,j3⟩ := I2 r u w
        exact ⟨j+1,by omega,by omega,by rw [Function.iterate_succ_apply]; exact j3⟩
theorem Dp.up_chn (D : Dp h m) (a2 : 2 ≤ a) : ∀ x, 3 ≤ x → x ≤ m → Up (Shape.dep h) a x → ∃ k ≤ x, 1 ≤ k ∧ (pt h)^[k] x = a ∧
    ∀ j < k, 1 ≤ j → a < (pt h)^[j] x ∧ Up (Shape.dep h) ((pt h)^[j] x) x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro x3 xm H
    have q := D.par x3 xm
    rcases D.up_pt x3 xm H with e|H'
    · exact ⟨1,by omega,le_rfl,by simpa using e.symm,fun j a b => by omega⟩
    · have := H'.1; have := q.1
      obtain ⟨k,k1,k2,k3,k4⟩ := ih (pt h x) (by omega) (by omega) (by omega) H'
      refine ⟨k+1,by omega,by omega,by rw [Function.iterate_succ_apply]; exact k3,fun j u v => ?_⟩
      obtain ⟨j,rfl⟩ : ∃ i, j = i+1 := ⟨j-1,by omega⟩
      rw [Function.iterate_succ_apply]
      rcases Nat.eq_zero_or_pos j with rfl|j1
      · exact ⟨by simpa using H'.1,by simpa using ⟨q.1,q.2.2⟩⟩
      · have := k4 j (by omega) j1
        exact ⟨this.1,Up.trans' this.2 ⟨q.1,q.2.2⟩⟩

/-! ## Maps of rows -/

/-- **An embedding of rows.** Strictly increasing, with the same kind and level, and with the gap condition along the references. -/
structure RowMap (g : ℕ → Kd) (n : ℕ) (h : ℕ → Kd) (m : ℕ) (f : ℕ → ℕ) : Prop where
  two : f 2 = 2
  mono : ∀ j < n+1, ∀ i < j, 2 ≤ i → f i < f j
  le : ∀ i < n+1, 2 ≤ i → f i ≤ m
  kind : ∀ i < n+1, 3 ≤ i → kno h (f i) = kno g i
  ref : ∀ i < n+1, 3 ≤ i → 2 ≤ pt g i ∧ pt g i < i ∧ Chn (kno g i) h m (f (pt g i)) (f i)

theorem RowMap.rmap (M : RowMap g n h m f) (D : Dp g n) (D' : Dp h m) (B : Bd W h m) : RMap (Shape.dep g) (num W g) n (Shape.dep h) (num W h) m f := by
  have f3 : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by have := M.mono i (by omega) 2 (by omega) le_rfl; rw [M.two] at this; omega
  have ch : ∀ i, 3 ≤ i → i ≤ n → Up (Shape.dep h) (f (pt g i)) (f i) ∧ ∀ r, f (pt g i) < r → Up (Shape.dep h) r (f i) → kle (kno g i) (kno h r) := fun i a b => by
    obtain ⟨_,_,k,k1,k2,k3,k4⟩ := M.ref i (by omega) a
    obtain ⟨u,v⟩ := D'.chn_up k (f i) k2 (f3 i a b) (M.le i (by omega) (by omega)) k3 fun j a b => (k4 j a b).1
    refine ⟨u,fun r p q => ?_⟩
    obtain ⟨j,j1,j2,rfl⟩ := v r p q
    exact (k4 j j1 j2).2
  have bg : ∀ i, 3 ≤ i → i ≤ n → (kno g i).1 = 0 → (kno g i).2 ≤ W+1 := fun i a b => by
    rw [← M.kind i (by omega) a]; exact B (f i) (f3 i a b) (M.le i (by omega) (by omega))
  refine ⟨M.two,fun i j a b c => M.mono j (by omega) i b a,fun i a b => M.le i (by omega) a,fun i a b => ?_,fun z i a b P => ?_,fun z i a b P r p q => ?_⟩
  · exact (num_eq_iff (B _ (f3 i a b) (M.le i (by omega) (by omega))) (bg i a b)).mpr (M.kind i (by omega) a)
  · obtain ⟨i3,rfl⟩ := D.of_par a b P
    exact (ch i i3 b).1
  · obtain ⟨i3,rfl⟩ := D.of_par a b P
    have : 2 ≤ f (pt g i) := by
      rcases a.eq_or_lt with e|e
      · rw [← e,M.two]
      · have := f3 _ e (by have := P.1; omega); omega
    exact (num_le_iff (bg i i3 b) (B r (by omega) (by have := q.1; have := M.le i (by omega) (by omega); omega))).mpr ((ch i i3 b).2 r p q)
theorem RowMap.of_rmap (M : RMap (Shape.dep g) (num W g) n (Shape.dep h) (num W h) m f) (D : Dp g n) (D' : Dp h m) (B : Bd W g n) (B' : Bd W h m) : RowMap g n h m f := by
  have f3 : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by have := M.mono 2 i le_rfl a b; rw [M.two] at this; omega
  refine ⟨M.two,fun j a i b c => M.mono i j c b (by omega),fun i a b => M.le i b (by omega),fun i a b => ?_,fun i a b => ?_⟩
  · exact (num_eq_iff (B' _ (f3 i b (by omega)) (M.le i (by omega) (by omega))) (B i b (by omega))).mp (M.num i b (by omega))
  · have q := D i b (by omega)
    have P := D.par b (Nat.lt_succ_iff.mp a)
    have f2 : 2 ≤ f (pt g i) := by
      rcases q.1.eq_or_lt with e|e
      · rw [← e,M.two]
      · have := f3 _ e (by omega); omega
    have fm := M.le i (by omega) (by omega)
    obtain ⟨k,k1,k2,k3,k4⟩ := D'.up_chn f2 (f i) (f3 i b (by omega)) fm (M.anc _ i q.1 (by omega) P)
    refine ⟨q.1,q.2.1,k,by omega,k2,k3,fun j u v => ?_⟩
    have w := k4 j u v
    refine ⟨by omega,(num_le_iff (B i b (by omega)) (B' _ (by omega) (by have := w.2.1; omega))).mp (M.gap _ i q.1 (by omega) P _ w.1 w.2)⟩

/-- The relation only depends on kinds, levels and references of the rows from 3 on. -/
theorem RowMap.congr (M : RowMap g n h m f) (E : ∀ i, 3 ≤ i → i ≤ n → kno g' i = kno g i ∧ pt g' i = pt g i)
    (E' : ∀ i, 3 ≤ i → i ≤ m → kno h' i = kno h i ∧ pt h' i = pt h i) (L : ∀ i, 3 ≤ i → i ≤ m → pt h i < i) : RowMap g' n h' m f := by
  have f3 : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by have := M.mono i (by omega) 2 (by omega) le_rfl; rw [M.two] at this; omega
  refine ⟨M.two,M.mono,M.le,fun i a b => ?_,fun i a b => ?_⟩
  · rw [(E' _ (f3 i b (by omega)) (M.le i a (by omega))).1,(E i b (by omega)).1]; exact M.kind i a b
  · obtain ⟨p1,p2,k,k1,k2,k3,k4⟩ := M.ref i a b
    rw [(E i b (by omega)).1,(E i b (by omega)).2]
    have it : ∀ j ≤ k, (pt h')^[j] (f i) = (pt h)^[j] (f i) ∧ (pt h)^[j] (f i) ≤ m := by
      intro j
      induction j with
      | zero => intro _; exact ⟨rfl,M.le i a (by omega)⟩
      | succ j ih =>
        intro jk
        obtain ⟨u,v⟩ := ih (by omega)
        have w : 3 ≤ (pt h)^[j] (f i) := by
          rcases Nat.eq_zero_or_pos j with rfl|j1
          · exact f3 i b (by omega)
          · exact (k4 j (by omega) j1).1
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',u]
        exact ⟨(E' _ w v).2,by have := L _ w v; omega⟩
    refine ⟨p1,p2,k,k1,k2,(it k le_rfl).1.trans k3,fun j u v => ?_⟩
    have q := k4 j u v
    rw [(it j u.le).1,(E' _ q.1 (it j u.le).2).1]; exact q

instance : Decidable (RowMap g n h m f) := decidable_of_iff (f 2 = 2 ∧ (∀ j < n+1, ∀ i < j, 2 ≤ i → f i < f j) ∧ (∀ i < n+1, 2 ≤ i → f i ≤ m) ∧
    (∀ i < n+1, 3 ≤ i → kno h (f i) = kno g i) ∧ ∀ i < n+1, 3 ≤ i → 2 ≤ pt g i ∧ pt g i < i ∧ Chn (kno g i) h m (f (pt g i)) (f i))
  ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun M => ⟨M.two,M.mono,M.le,M.kind,M.ref⟩⟩

/-! ## The shapes of a tape -/

/-- The shape of a row, read from the row. -/
def rd (r : Row × ℕ) (i : ℕ) : Kd :=
  if i ≤ 2 then B else if r.2 = 1 then K (r.1.getD 1 0) else if r.2 = 2 then (if r.1.getD 2 0 = 2 then R else F (r.1.getD 2 0))
  else if r.1.length = 6 then (if r.1.getD 2 0 = 2 then N (r.1.getD 3 0) else S (r.1.getD 2 0) (r.1.getD 3 0)) else V
/-- The shape of row `i` of a tape. -/
def kdAt (P : Pat) (i : ℕ) : Kd := rd (P.getD (i-1) ([],0)) i
theorem kdAt_tape (G : Good g (n+1)) (a : 1 ≤ i) (b : i ≤ n) : kdAt (tape g n) i = g i := by
  have L := G i a (by omega)
  have e : (tape g n).getD (i-1) ([],0) = row g i := by rw [tape_getD (by omega)]; congr 1; omega
  unfold kdAt; rw [e]
  cases c : g i with
  | B => have := (law_B c).mp L; unfold rd; rw [if_pos this]
  | R => have := (law_R c).mp L; rw [row_R c]; unfold rd; rw [if_neg (by omega)]; simp
  | N z => have := (law_N c).mp L; rw [row_N c]; unfold rd; rw [if_neg (by omega)]; simp
  | K z => have := (law_K c).mp L; rw [row_K c]; unfold rd; rw [if_neg (by omega)]; simp
  | F z => have := (law_F c).mp L; rw [row_F c]; unfold rd; rw [if_neg (by omega)]; simp; omega
  | S t z => have := (law_S c).mp L; rw [row_S c]; unfold rd; rw [if_neg (by omega)]; simp; omega
  | V => have := (law_V c).mp L; rw [row_V c]; unfold rd; rw [if_neg (by omega)]; simp
theorem lvl_congr (G : Good g (n+1)) (E : ∀ i, 1 ≤ i → i ≤ n → g' i = g i) : ∀ t, 1 ≤ t → t ≤ n → lvl g' t = lvl g t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro a b
    rw [lvl.eq_def g' t,lvl.eq_def g t,E t a b]
    cases c : g t with
    | K y =>
      have := ref_K G a b c
      dsimp only; rw [E y (by omega) (by omega)]
      cases c' : g y with
      | S s x =>
        have := ref_S G (by omega) (by omega) c'
        dsimp only; rw [dif_pos (by omega),dif_pos (by omega),ih s (by omega) (by omega) (by omega)]
      | _ => rfl
    | _ => rfl
theorem kno_congr (G : Good g (n+1)) (E : ∀ i, 1 ≤ i → i ≤ n → g' i = g i) (a : 1 ≤ i) (b : i ≤ n) : kno g' i = kno g i ∧ pt g' i = pt g i := by
  refine ⟨?_,pt_congr (E i a b)⟩
  unfold kno; rw [E i a b]
  cases c : g i with
  | S t z => have := ref_S G a b c; dsimp only; rw [lvl_congr G E t (by omega) (by omega)]
  | _ => rfl

/-- **The relation between tapes.** -/
def NestEmb (P Q : Pat) : Prop := ∃ f, RowMap (kdAt P) P.length (kdAt Q) Q.length f
instance decNestEmb : DecidableRel NestEmb := fun P Q => by
  by_cases c : P.length < 2
  · exact .isTrue ⟨id,rfl,fun j a i b d => by omega,fun i a b => by omega,fun i a b => by omega,fun i a b => by omega⟩
  · refine decidable_of_iff (∃ f : Fin (P.length+1) → Fin (Q.length+1), RowMap (kdAt P) P.length (kdAt Q) Q.length fun i => if h : i < P.length+1 then f ⟨i,h⟩ else 0) ?_
    refine ⟨fun ⟨f,M⟩ => ⟨_,M⟩,fun ⟨f,M⟩ => ?_⟩
    have fl : ∀ i, i < P.length+1 → min (f i) Q.length < Q.length+1 := fun i _ => by omega
    refine ⟨fun i => ⟨min (f i) Q.length,fl i i.2⟩,?_⟩
    have e : ∀ i, 2 ≤ i → i < P.length+1 → (if h : i < P.length+1 then ((⟨min (f (⟨i,h⟩ : Fin (P.length+1))) Q.length,fl i h⟩ : Fin (Q.length+1)) : ℕ) else 0) = f i := fun i a b => by
      rw [dif_pos b]; exact min_eq_left (M.le i b a)
    refine ⟨?_,fun j a i b d => ?_,fun i a b => ?_,fun i a b => ?_,fun i a b => ?_⟩
    · rw [e 2 le_rfl (by omega)]; exact M.two
    · rw [e i d (by omega),e j (by omega) a]; exact M.mono j a i b d
    · rw [e i b a]; exact M.le i a b
    · rw [e i (by omega) a]; exact M.kind i a b
    · have q := M.ref i a b
      rw [e i (by omega) a,e _ q.1 (by omega)]; exact q
theorem emb_iff (G : Good g (n+1)) (H : Good h (m+1)) : NestEmb (tape g n) (tape h m) ↔ ∃ f, RowMap g n h m f := by
  have lt : ∀ {g : ℕ → Kd} {n}, Good g (n+1) → ∀ i, 3 ≤ i → i ≤ n → pt g i < i := fun G i a b => pt_lt (G i (by omega) (by omega)) (by omega)
  have q1 := fun i (a : 3 ≤ i) (b : i ≤ n) => kno_congr G (g':=kdAt (tape g n)) (fun i a b => kdAt_tape G a b) (i:=i) (by omega) b
  have q2 := fun i (a : 3 ≤ i) (b : i ≤ m) => kno_congr H (g':=kdAt (tape h m)) (fun i a b => kdAt_tape H a b) (i:=i) (by omega) b
  unfold NestEmb; rw [tape_length,tape_length]
  refine ⟨fun ⟨f,M⟩ => ⟨f,M.congr (fun i a b => ⟨(q1 i a b).1.symm,(q1 i a b).2.symm⟩) (fun i a b => ⟨(q2 i a b).1.symm,(q2 i a b).2.symm⟩) fun i a b => by rw [(q2 i a b).2]; exact lt H i a b⟩,
    fun ⟨f,M⟩ => ⟨f,M.congr q1 q2 (lt H)⟩⟩

/-! ## Tapes of one bound -/

theorem dep_two (G : Good g (n+1)) (two : 2 ≤ n) : dep g 2 = 2 := by
  have b : ∀ i, 1 ≤ i → i ≤ 2 → g i = B := fun i a b => by
    have L := G i a (by omega)
    cases k : g i with
    | B => rfl
    | R => have := (law_R k).mp L; omega
    | N a => have := (law_N k).mp L; omega
    | K a => have := (law_K k).mp L; omega
    | F a => have := (law_F k).mp L; omega
    | S a b => have := (law_S k).mp L; omega
    | V => have := (law_V k).mp L; omega
  have p2 : pt g 2 = 1 := by unfold pt; rw [b 2 (by omega) le_rfl]
  have p1 : pt g 1 = 0 := by unfold pt; rw [b 1 le_rfl (by omega)]
  rw [dep_succ (n:=2) (by omega),p2,dep_succ (n:=1) (by omega),p1,dep,dif_neg (by omega)]
theorem NestL.emb_iff (T : NestL W g n) (T' : NestL W h m) : NestEmb (tape g n) (tape h m) ↔ ∃ f, RMap (dep g) (num W g) n (dep h) (num W h) m f :=
  (Shape.emb_iff T.tame.good T'.tame.good).trans ⟨fun ⟨f,M⟩ => ⟨f,M.rmap T.dp T'.dp T'.bd⟩,fun ⟨f,M⟩ => ⟨f,.of_rmap M T.dp T'.dp T.bd T'.bd⟩⟩
/-- An embedding excludes that the second tape is smaller in the order of the rows. -/
theorem NestL.not_lx (T : NestL W g n) (T' : NestL W h m) (H : NestEmb (tape g n) (tape h m)) : ¬ Lx (dep h) (num W h) m (dep g) (num W g) n := by
  obtain ⟨f,M⟩ := (T.emb_iff T').mp H
  exact M.not_lx T.dp.gr T'.dp.gr T'.std ((dep_two T.tame.good T.two).trans (dep_two T'.tame.good T'.two).symm) T'.two
theorem NestL.refl (T : NestL W g n) : NestEmb (tape g n) (tape g n) := (T.emb_iff T).mpr ⟨_,.id n⟩
theorem NestL.trans (T : NestL W g n) (T' : NestL W h m) (T'' : NestL W g' k) (A : NestEmb (tape g n) (tape h m)) (A' : NestEmb (tape h m) (tape g' k)) : NestEmb (tape g n) (tape g' k) := by
  obtain ⟨f,M⟩ := (T.emb_iff T').mp A
  obtain ⟨f',M'⟩ := (T'.emb_iff T'').mp A'
  exact (T.emb_iff T'').mpr ⟨_,M.trans M' T'.dp.gr⟩
theorem num_lt (B : Bd W g n) (a : 3 ≤ i) (b : i ≤ n) : num W g i < W+4 := by
  have := B i a b
  rw [num_kno]
  rcases kno_sh (g:=g) (i:=i) with c|c|c
  · rw [if_pos c]; have := this c; omega
  · rw [c]; simp
  · rw [c]; simp
/-- **Well-quasi-order for one bound.** -/
theorem nestL_wqo (g : ℕ → ℕ → Kd) (n : ℕ → ℕ) (T : ∀ i, NestL W (g i) (n i)) : ∃ i j, i < j ∧ NestEmb (tape (g i) (n i)) (tape (g j) (n j)) := by
  obtain ⟨i,j,f,⟨ij,M,_⟩|⟨i,c⟩⟩ := Nest.rmap_wqo (K:=W+4) (fun i => dep (g i)) (fun i => num W (g i)) n (fun i => (T i).dp.gr) (fun i r a b => num_lt (T i).bd a b)
  · exact ⟨i,j,ij,((T i).emb_iff (T j)).mpr ⟨f,M⟩⟩
  · exact absurd (T i).two (by omega)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.nestL_wqo
