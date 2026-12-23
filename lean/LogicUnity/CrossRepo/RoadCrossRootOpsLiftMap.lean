import LogicUnity.CrossRepo.RoadCrossRootOpsLiftUp
/-!
# CROSS-ROOT: maps of rows that may raise the number

* `UMap`: an increasing map of rows; the number of a row is at most that of its image and at most that of every row on the way from the image of its parent to its image.
* `Rt e l n`: the rows of number 0 are the children of row 2, and their children have number at most 1.
* `SU e l n`: `Cu` implies `Le`.
* **`UMap.not_lx`**: under these laws a sequence does not map into a sequence that is smaller in the lexicographic order.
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
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
variable {e l e' l' e'' l'' f f' : ℕ → ℕ} {n m k p q i j r c d x y z s : ℕ}

theorem Le.refl : Le e l n p p := fun _ _ _ _ _ => .inr ⟨rfl,le_rfl⟩
/-- Later rows of at least the same number carry not more. -/
def SU (e l : ℕ → ℕ) (n : ℕ) : Prop := ∀ p q, 3 ≤ p → p < q → q ≤ n → Cu e l p q → Le e l n p q
/-- The rows of number 0. -/
structure Rt (e l : ℕ → ℕ) (n : ℕ) : Prop where
  zero : ∀ i, 3 ≤ i → i ≤ n → (l i = 0 ↔ e i = e 2+1)
  child : ∀ p c, 3 ≤ p → c ≤ n → l p = 0 → Par e p c → l c ≤ 1

/-- An increasing map of rows that may raise the number, with the gap condition. -/
structure UMap {α : Type*} [LE α] (e : ℕ → ℕ) (l : ℕ → α) (n : ℕ) (e' : ℕ → ℕ) (l' : ℕ → α) (m : ℕ) (f : ℕ → ℕ) : Prop where
  two : f 2 = 2
  mono : ∀ i j, 2 ≤ i → i < j → j ≤ n → f i < f j
  le : ∀ i, 2 ≤ i → i ≤ n → f i ≤ m
  num : ∀ i, 3 ≤ i → i ≤ n → l i ≤ l' (f i)
  anc : ∀ z i, 2 ≤ z → i ≤ n → Par e z i → Up e' (f z) (f i)
  gap : ∀ z i, 2 ≤ z → i ≤ n → Par e z i → ∀ r, f z < r → Up e' r (f i) → l i ≤ l' r
theorem RMap.umap (M : RMap e l n e' l' m f) : UMap e l n e' l' m f := ⟨M.two,M.mono,M.le,fun i a b => (M.num i a b).ge,M.anc,M.gap⟩

theorem UMap.add (M : UMap e l n e' l' m f) (z2 : 2 ≤ z) : ∀ i, z+i ≤ n → f z+i ≤ f (z+i)
  | 0,_ => le_rfl
  | i+1,h => by
    have := M.add z2 i (by omega)
    have := M.mono (z+i) (z+(i+1)) (by omega) (by omega) h
    omega

/-- What stands above `z` in the first sequence is not larger than what stands above `r` in the second one. -/
def Ls (e l : ℕ → ℕ) (n : ℕ) (e' l' : ℕ → ℕ) (m z r : ℕ) : Prop := ∀ i, 1 ≤ i → z+i ≤ n → (∀ j, 1 ≤ j → j ≤ i → e z < e (z+j)) →
  (∀ j, 1 ≤ j → j < i → e (z+j)+e' r = e' (r+j)+e z ∧ l (z+j) = l' (r+j)) →
  r+i ≤ m ∧ (e (z+i)+e' r < e' (r+i)+e z ∨ e (z+i)+e' r = e' (r+i)+e z ∧ l (z+i) ≤ l' (r+i))
theorem Ls.mid (A : Ls e l n e' l' m z r) (B : Le e' l' m p r) : ∀ i, z+i ≤ n+1 → (∀ j, 1 ≤ j → j < i → e z < e (z+j)) →
    (∀ j, 1 ≤ j → j < i → e (z+j)+e' p = e' (p+j)+e z ∧ l (z+j) = l' (p+j)) →
    ∀ j, 1 ≤ j → j < i → e (z+j)+e' r = e' (r+j)+e z ∧ l (z+j) = l' (r+j) := by
  intro i
  induction i with
  | zero => intro _ _ _ j _ h; omega
  | succ i ih =>
    intro zi dp E j j1 ji
    have I := ih (by omega) (fun j a b => dp j a (by omega)) (fun j a b => E j a (by omega))
    rcases (show j ≤ i by omega).eq_or_lt with rfl|c
    swap
    · exact I j j1 c
    have a := A j j1 (by omega) (fun j' u v => dp j' u (by omega)) I
    have d := dp j j1 (by omega)
    have b := B j j1 a.1 (fun j' u v => by have := I j' u v; have := E j' u (by omega); have := dp j' u (by omega); omega) (by omega)
    have := E j j1 (by omega)
    unfold Rl at b; omega
theorem Ls.trans (A : Ls e l n e' l' m z r) (B : Le e' l' m p r) (pr : p ≤ r) : Ls e l n e' l' m z p := fun i i1 zi dp E => by
  have I := A.mid B i (by omega) (fun j a b => dp j a b.le) E
  have a := A i i1 zi dp I
  have d := dp i i1 le_rfl
  have b := B i i1 a.1 (fun j' u v => by have := I j' u v; have := E j' u v; have := dp j' u v.le; omega) (by omega)
  unfold Rl at b; exact ⟨by omega,by omega⟩

/-- A row of number 0 whose image is not a child of row 2. -/
theorem UMap.zero (M : UMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) (U : SU e' l' m) (T : Rt e l n) (T' : Rt e' l' m) (x3 : 3 ≤ x) (xn : x ≤ n) (l0 : l x = 0)
    (s3 : 3 ≤ s) (s0 : l' s = 0) (V : Up e' s (f x)) (ih : Ls e l n e' l' m (x+1) (f (x+1))) : Ls e l n e' l' m x s := by
  have fm := M.le x (by omega) xn
  have sm : s < m := by have := V.1; omega
  have es := (T'.zero s s3 sm.le).mp s0
  have ex := (T.zero x x3 xn).mp l0
  have e1 : e' (s+1) = e' s+1 := by have := G'.one s (by omega) (by omega); have := V.2 (s+1) (by omega) V.1; omega
  have l1 : l' (s+1) = 1 := by
    have a := T'.child s (s+1) s3 (by omega) s0 ⟨by omega,e1,fun r u v => by
      obtain rfl : r = s+1 := by omega
      omega⟩
    have b := (T'.zero (s+1) (by omega) (by omega)).mp.mt (by omega); omega
  intro i i1 xi dp E
  have ex1 : e (x+1) = e x+1 := by have := G.one x (by omega) (by omega); have := dp 1 le_rfl i1; omega
  have P1 : Par e x (x+1) := ⟨by omega,ex1,fun r u v => by
      obtain rfl : r = x+1 := by omega
      omega⟩
  have lx1 : l (x+1) ≤ 1 := T.child x (x+1) x3 (by omega) l0 P1
  rcases i1.eq_or_lt with rfl|i2
  · exact ⟨by omega,.inr ⟨by omega,by omega⟩⟩
  -- the image of the first child
  have A := M.anc x (x+1) (by omega) (by omega) P1
  have ym := M.le (x+1) (by omega) (by omega)
  set y := f (x+1) with hy
  have xy := A.1; have sx := V.1
  have Sy : ∀ r, s < r → r ≤ y → e' s < e' r := fun r u v => by
    rcases Nat.lt_or_ge (f x) r with c|c
    · have := A.2 r c v; have := V.2 (f x) sx le_rfl; omega
    · exact V.2 r u c
  obtain ⟨c,c1,c2,c3,c4⟩ := last_low (e:=e') (x:=s) (d:=e' s+1) (y-s) (by omega) (by omega)
  rw [show s+(y-s) = y by omega] at c2 c4
  have ec : e' c = e' s+1 := by have := Sy c c1 c2; omega
  have cy : c < y := by
    rcases c2.eq_or_lt with rfl|h
    · have := A.2 _ A.1 le_rfl; have := V.2 (f x) sx le_rfl; omega
    · exact h
  have lc : l' c = 1 := by
    have a := T'.child s c s3 (by omega) s0 ⟨c1,ec,fun r u v => Sy r u (by omega)⟩
    have b := (T'.zero c (by omega) (by omega)).mp.mt (by omega); omega
  have B1 : Le e' l' m c y := U c y (by omega) cy ym ⟨lc.ge,by
      have := (T'.zero y (by omega) ym).mp.mt (by have := c4 y cy le_rfl; omega); omega,fun r u v => by have := c4 r u v.le; omega,by have := c4 y cy le_rfl; omega,fun r u v _ => by
      have := (T'.zero r (by omega) (by omega)).mp.mt (by have := c4 r u v.le; omega); omega⟩
  have B2 : Le e' l' m (s+1) c := by
    rcases (show s+1 ≤ c by omega).eq_or_lt with h|h
    · rw [h]; exact Le.refl
    · exact H.le (by omega) h ⟨by omega,fun r u v => by have := Sy r (by omega) (by omega); omega,by omega,fun r u v w => by
        have := w c v le_rfl; have := Sy r (by omega) (by omega); omega⟩
  have I1 := ih.trans B1 cy.le
  have I2 := I1.trans B2 (by omega)
  -- what stands above the first child of `s` is longer
  have long : ∀ j, 2 ≤ j → j ≤ i → (∀ j', 2 ≤ j' → j' < j → e (x+1) < e (x+j')) → s+j ≤ m ∧ e' s+1 < e' (s+j) := fun j j2 ji dp' => by
    have E1 : ∀ j', 1 ≤ j' → j' < j-1 → e (x+1+j')+e' (s+1) = e' (s+1+j')+e (x+1) ∧ l (x+1+j') = l' (s+1+j') := fun j' a b => by
      have := E (j'+1) (by omega) (by omega)
      rw [show x+1+j' = x+(j'+1) by omega,show s+1+j' = s+(j'+1) by omega]; omega
    have dp1 : ∀ j', 1 ≤ j' → j' < j-1 → e (x+1) < e (x+1+j') := fun j' a b => by
      have := dp' (j'+1) (by omega) (by omega); rwa [show x+1+j' = x+(j'+1) by omega]
    have Ec := I1.mid B2 (j-1) (by omega) dp1 E1
    have Ey := ih.mid B1 (j-1) (by omega) dp1 Ec
    -- the rows after `c`
    have up : e' c < e' (c+(j-1)) ∧ c+(j-1) ≤ m := by
      have yj : y+(j-2) ≤ m := by
        rcases j2.eq_or_lt with rfl|h
        · omega
        · exact (ih (j-2) (by omega) (by omega) (fun j' a b => dp1 j' a (by omega)) (fun j' a b => Ey j' a (by omega))).1
      refine ⟨?_,by omega⟩
      rcases Nat.lt_or_ge y (c+(j-1)) with h|h
      · have a := Ey (c+(j-1)-y) (by omega) (by omega)
        have b := dp1 (c+(j-1)-y) (by omega) (by omega)
        have c' := c4 y cy le_rfl
        have q : y+(c+(j-1)-y) = c+(j-1) := by omega
        rw [q] at a; omega
      · have := c4 (c+(j-1)) (by omega) h; omega
    have := B2 (j-1) (by omega) up.2 (fun j' a b => by have := Ec j' a b; have := E1 j' a b; have := dp1 j' a b; omega) up.1
    unfold Rl at this
    rw [show s+1+(j-1) = s+j by omega] at this
    exact ⟨by omega,by omega⟩
  by_cases dq : ∀ j', 2 ≤ j' → j' < i → e (x+1) < e (x+j')
  swap
  · exfalso
    classical
    push Not at dq
    obtain ⟨a,b,h⟩ := Nat.find_spec dq
    have mn := fun j => Nat.find_min dq (m:=j)
    set j0 := Nat.find dq
    have := long j0 a b.le fun j' u v => by
      by_contra c0; exact mn j' v ⟨u,by omega,by omega⟩
    have := E j0 (by omega) b; omega
  have L := long i i2 le_rfl dq
  rcases Nat.lt_or_ge (e (x+1)) (e (x+i)) with h|h
  · have := I2 (i-1) (by omega) (by omega) (fun j' a b => by
      rcases b.eq_or_lt with rfl|b
      · rwa [show x+1+(i-1) = x+i by omega]
      · have := dq (j'+1) (by omega) (by omega); rwa [show x+1+j' = x+(j'+1) by omega]) (fun j' a b => by
      have := E (j'+1) (by omega) (by omega)
      rw [show x+1+j' = x+(j'+1) by omega,show s+1+j' = s+(j'+1) by omega]; omega)
    rw [show x+1+(i-1) = x+i by omega,show s+1+(i-1) = s+i by omega] at this
    exact ⟨L.1,by omega⟩
  · exact ⟨L.1,.inl (by omega)⟩

/-- **What stands above a row is not larger than what stands above its image.** -/
theorem UMap.sub (M : UMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) (U : SU e' l' m) (T : Rt e l n) (T' : Rt e' l' m) (h2 : e 2 = e' 2) :
    ∀ k z, n-z = k → 2 ≤ z → Ls e l n e' l' m z (f z) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro z hk z2 i i1 zn dp eq
  have o1 := G.one z z2 (by omega)
  obtain ⟨c,c1,c2,c3,c4⟩ := last_low (e:=e) (x:=z) (d:=e z+1) i (by omega) o1
  obtain ⟨t,rfl⟩ : ∃ t, c = z+t := ⟨c-z,by omega⟩
  have dc := dp t (by omega) (by omega)
  have ec : e (z+t) = e z+1 := by omega
  have P : Par e z (z+t) := ⟨c1,ec,fun r u v => by have := dp (r-z) (by omega) (by omega); rwa [show z+(r-z) = r by omega] at this⟩
  have A := M.anc z _ z2 (by omega) P
  have gp := M.gap z _ z2 (by omega) P
  have ad := M.add z2 t (by omega)
  have xm := M.le (z+t) (by omega) (by omega)
  have nx := M.num (z+t) (by omega) (by omega)
  have q2 : 2 ≤ f z := by
    rcases z2.eq_or_lt with rfl|z2
    · exact M.two.ge
    · have := M.mono 2 z le_rfl z2 (by omega); rw [M.two] at this; omega
  have dq := A.2 (f z+t) (by omega) (by omega)
  have oq := G'.one (f z) q2 (by omega)
  have key : e' (f z+t) = e' (f z)+1 → l (z+t) ≤ l' (f z+t) := fun h => by
    obtain ⟨r,r1,r2,r3,r4⟩ := last_low (e:=e') (x:=f z) (d:=e' (f z)+1) (f (z+t)-f z) (by omega) oq
    rw [show f z+(f (z+t)-f z) = f (z+t) by omega] at r2 r4
    have r5 : f z+t ≤ r := by
      by_contra c0
      have := r4 (f z+t) (by omega) ad; omega
    have lr : l (z+t) ≤ l' r := by
      rcases r2.eq_or_lt with rfl|r2
      · exact nx
      · exact gp r r1 ⟨r2,fun r' u v => by have := r4 r' u v; omega⟩
    rcases r5.eq_or_lt with r5|r5
    · rwa [r5]
    · refine lr.trans (H.sib (f z+t) r (by omega) r5 (by omega) (fun r' u v => ?_) ?_)
      · have := A.2 r' (by omega) (by omega); omega
      · have := A.2 r (by omega) (by omega); omega
  rcases (show t ≤ i by omega).eq_or_lt with rfl|ti
  · refine ⟨by omega,?_⟩
    rcases Nat.lt_or_ge (e' (f z)+1) (e' (f z+t)) with v|v
    · left; omega
    · have := key (by omega); right; omega
  obtain ⟨s,rfl⟩ : ∃ s, i = t+s := ⟨i-t,by omega⟩
  have et := eq t (by omega) ti
  have I := ih (n-(z+t)) (by omega) (z+t) rfl (by omega)
  have dpc : ∀ j, 1 ≤ j → j ≤ s → e (z+t) < e (z+t+j) := fun j a b => by have := c4 (z+t+j) (by omega) (by omega); omega
  -- the row at the place of the child
  have L : Ls e l n e' l' m (z+t) (f z+t) := by
    rcases ad.eq_or_lt with ad|ad
    · rw [← ad] at I; exact I
    rcases Nat.eq_zero_or_pos (l (z+t)) with v0|v1
    swap
    · refine I.trans (U _ _ (by omega) ad xm ⟨by omega,by omega,fun r u v => ?_,?_,fun r u v w => ?_⟩) ad.le
      · have := A.2 r (by omega) (by omega); omega
      · have := A.2 (f (z+t)) (by omega) le_rfl; omega
      · rw [← et.2]; exact gp r (by omega) ⟨v,w⟩
    -- number 0: a child of row 2
    have x1 := (T.zero (z+t) (by omega) (by omega)).mp v0
    obtain rfl : z = 2 := by
      by_contra h; have := G.root z (by omega) (by omega); omega
    rw [M.two] at A dq ad et ⊢
    have p0 : l' (2+t) = 0 := by omega
    obtain ⟨s',s1,s2,s3,s4⟩ := last_low (e:=e') (x:=2) (d:=e' 2+1) (f (2+t)-2) (by omega) (by have := G'.one 2 le_rfl (by omega); exact this)
    rw [show 2+(f (2+t)-2) = f (2+t) by omega] at s2 s4
    have es : e' s' = e' 2+1 := by have := G'.root s' (by omega) (by omega); omega
    have ps : 2+t ≤ s' := by
      by_contra c0
      have := s4 (2+t) (by omega) ad.le; omega
    have ls := (T'.zero s' (by omega) (by omega)).mpr es
    have B : Le e' l' m (2+t) s' := by
      rcases ps.eq_or_lt with h|h
      · rw [h]; exact Le.refl
      · exact H.le (by omega) h ⟨by omega,fun r u v => by have := G'.root r (by omega) (by omega); omega,by omega,fun r u v w => by
          have := w s' v le_rfl; have := G'.root r (by omega) (by omega); omega⟩
    refine Ls.trans ?_ B ps
    rcases s2.eq_or_lt with h|h
    · rw [h]; exact I
    · exact M.zero G G' H U T T' (by omega) (by omega) v0 (by omega) ls ⟨h,fun r u v => by have := s4 r u v; omega⟩
        (ih (n-(2+t+1)) (by omega) (2+t+1) rfl (by omega))
  have := L s (by omega) (by omega) dpc (fun j a b => by
    have := eq (t+j) (by omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at this; omega)
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact ⟨this.1,by omega⟩

/-! ## Identity and composition -/

theorem UMap.id (n : ℕ) : UMap e l n e l n (fun i => i) := (RMap.id n).umap
theorem UMap.path (M : UMap e l n e' l' m f) (G : Gr e n) (L : ℕ) (a2 : 2 ≤ c) : ∀ x, x ≤ n → Up e c x → L ≤ l x → (∀ r, c < r → Up e r x → L ≤ l r) →
    Up e' (f c) (f x) ∧ ∀ r, f c < r → Up e' r (f x) → L ≤ l' r := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro xn U lx H
    have := U.1
    obtain ⟨p,p2,P,hp⟩ := G.par (x:=x) (by omega) xn
    have A := M.anc p x p2 xn P
    have B := M.gap p x p2 xn P
    rcases hp c U with rfl|U'
    · exact ⟨A,fun r u v => lx.trans (B r u v)⟩
    · have p1 := P.1; have := U'.1
      have Pu : Up e p x := ⟨P.1,P.2.2⟩
      obtain ⟨I1,I2⟩ := ih p p1 (by omega) U' (H p U'.1 Pu) fun r u v => H r u ⟨v.1.trans p1,fun r' a b => by
        rcases Nat.lt_or_ge p r' with w|w
        · have := P.2.2 r' w b; have := v.2 p v.1 le_rfl; omega
        · exact v.2 r' a w⟩
      refine ⟨⟨I1.1.trans A.1,fun r' u v => ?_⟩,fun r u v => ?_⟩
      · rcases Nat.lt_or_ge (f p) r' with w|w
        · have := A.2 r' w v; have := I1.2 (f p) I1.1 le_rfl; omega
        · exact I1.2 r' u w
      · rcases Nat.lt_trichotomy r (f p) with w|rfl|w
        · exact I2 r u ⟨w,fun r' a b => v.2 r' a (b.trans A.1.le)⟩
        · exact (H p U'.1 Pu).trans (M.num p (by omega) (by omega))
        · exact lx.trans (B r w v)
theorem UMap.trans (M : UMap e l n e' l' m f) (M' : UMap e' l' m e'' l'' s f') (G' : Gr e' m) : UMap e l n e'' l'' s (fun i => f' (f i)) := by
  have two : ∀ i, 2 ≤ i → i ≤ n → 2 ≤ f i := fun i a b => by
    rcases a.eq_or_lt with rfl|a
    · exact M.two.ge
    · have := M.mono 2 i le_rfl a b; rw [M.two] at this; omega
  have three : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by have := M.mono 2 i le_rfl a b; rw [M.two] at this; omega
  have key : ∀ z i, 2 ≤ z → i ≤ n → Par e z i → Up e'' (f' (f z)) (f' (f i)) ∧ ∀ r, f' (f z) < r → Up e'' r (f' (f i)) → l i ≤ l'' r := fun z i a b P => by
    have := P.1
    exact M'.path G' (l i) (two z a (by omega)) (f i) (M.le i (by omega) b) (M.anc z i a b P) (M.num i (by omega) b) (M.gap z i a b P)
  exact ⟨by rw [M.two,M'.two],fun i j a b c => M'.mono _ _ (two i a (by omega)) (M.mono i j a b c) (M.le j (by omega) c),fun i a b => M'.le _ (two i a b) (M.le i a b),
    fun i a b => (M.num i a b).trans (M'.num _ (three i a b) (M.le i (by omega) b)),fun z i a b P => (key z i a b P).1,fun z i a b P => (key z i a b P).2⟩

/-- **A map that may raise the numbers does not lead to a smaller sequence.** -/
theorem UMap.not_lx (M : UMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) (U : SU e' l' m) (T : Rt e l n) (T' : Rt e' l' m) (h2 : e 2 = e' 2) (m2 : 2 ≤ m) :
    ¬ Lx e' l' m e l n := by
  rintro ⟨k,k1,kn,E,h⟩
  have k3 : 3 ≤ k := by omega
  obtain ⟨s,rfl⟩ : ∃ s, k = 2+s := ⟨k-2,by omega⟩
  have := M.sub G G' H U T T' h2 (n-2) 2 rfl le_rfl s (by omega) kn (fun j u v => G.root _ (by omega) (by omega)) (fun j u v => by
    rw [M.two]; have := E (2+j) (by omega) (by omega); omega)
  rw [M.two] at this; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest.UMap.not_lx
