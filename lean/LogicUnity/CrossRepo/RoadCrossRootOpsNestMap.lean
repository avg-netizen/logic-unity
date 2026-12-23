import LogicUnity.CrossRepo.RoadCrossRootOpsNestSeq
/-!
# CROSS-ROOT: maps of rows with the gap condition do not decrease standard sequences

Two sequences `(e,l)` on rows `3, …, n` and `(e',l')` on rows `3, …, m`, with a common root 2. `RMap`: an increasing map `f` of the rows that keeps the numbers, sends the parent of a row to an ancestor of its image, and between the two there are only rows with at least the number of the row.
* **`RMap.le`**: if the second sequence is standard (`SL`), then at the first place where the two sequences differ, the second one is larger or the first one has ended.
* `Lx`: the lexicographic order, with a shorter sequence below its extensions.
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

/-- Row 2 is the root, and a row is at most one deeper than the row before it. -/
structure Gr (e : ℕ → ℕ) (n : ℕ) : Prop where
  root : ∀ i, 3 ≤ i → i ≤ n → e 2 < e i
  one : ∀ i, 2 ≤ i → i+1 ≤ n → e (i+1) ≤ e i+1
/-- Row `z` is the parent of row `i`. -/
def Par (e : ℕ → ℕ) (z i : ℕ) : Prop := z < i ∧ e i = e z+1 ∧ ∀ r, z < r → r ≤ i → e z < e r
/-- Row `r` is on the way from row `x` to the root. -/
def Up (e : ℕ → ℕ) (r x : ℕ) : Prop := r < x ∧ ∀ r', r < r' → r' ≤ x → e r < e r'
/-- An increasing map of rows with the gap condition. -/
structure RMap (e l : ℕ → ℕ) (n : ℕ) (e' l' : ℕ → ℕ) (m : ℕ) (f : ℕ → ℕ) : Prop where
  two : f 2 = 2
  mono : ∀ i j, 2 ≤ i → i < j → j ≤ n → f i < f j
  le : ∀ i, 2 ≤ i → i ≤ n → f i ≤ m
  num : ∀ i, 3 ≤ i → i ≤ n → l' (f i) = l i
  anc : ∀ z i, 2 ≤ z → i ≤ n → Par e z i → Up e' (f z) (f i)
  gap : ∀ z i, 2 ≤ z → i ≤ n → Par e z i → ∀ r, f z < r → Up e' r (f i) → l i ≤ l' r

theorem RMap.add (M : RMap e l n e' l' m f) (z2 : 2 ≤ z) : ∀ i, z+i ≤ n → f z+i ≤ f (z+i)
  | 0,_ => le_rfl
  | i+1,h => by
    have := M.add z2 i (by omega)
    have := M.mono (z+i) (z+(i+1)) (by omega) (by omega) h
    omega

/-- The last row that is at most `d` deep. -/
theorem last_low : ∀ k, x < x+k → e (x+1) ≤ d → ∃ c, x < c ∧ c ≤ x+k ∧ e c ≤ d ∧ ∀ r, c < r → r ≤ x+k → d < e r
  | 0,h,_ => by omega
  | k+1,_,a => by
    rcases Nat.lt_or_ge d (e (x+(k+1))) with v|v
    · rcases Nat.eq_zero_or_pos k with rfl|k1
      · exact absurd a (by simpa using v)
      obtain ⟨c,c1,c2,c3,c4⟩ := last_low k (by omega) a
      refine ⟨c,c1,by omega,c3,fun r u w => ?_⟩
      rcases w.eq_or_lt with rfl|w
      · exact v
      · exact c4 r u (by omega)
    · exact ⟨x+(k+1),by omega,le_rfl,v,fun r u w => by omega⟩

/-- **The subtree of a row is not larger than the subtree of its image.** -/
theorem RMap.sub (M : RMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) : ∀ k z, n-z = k → 2 ≤ z → ∀ i, 1 ≤ i → z+i ≤ n →
    (∀ j, 1 ≤ j → j ≤ i → e z < e (z+j)) → (∀ j, 1 ≤ j → j < i → e (z+j)+e' (f z) = e' (f z+j)+e z ∧ l (z+j) = l' (f z+j)) →
    f z+i ≤ m ∧ (e (z+i)+e' (f z) < e' (f z+i)+e z ∨ e (z+i)+e' (f z) = e' (f z+i)+e z ∧ l (z+i) ≤ l' (f z+i)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro z hk z2 i i1 zn dp eq
  -- the child of `z` above row `z+i`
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
  -- the row at the same place
  have dq := A.2 (f z+t) (by omega) (by omega)
  -- the child of `f z` above the image
  have oq := G'.one (f z) q2 (by omega)
  have key : e' (f z+t) = e' (f z)+1 → l (z+t) ≤ l' (f z+t) := fun h => by
    obtain ⟨r,r1,r2,r3,r4⟩ := last_low (e:=e') (x:=f z) (d:=e' (f z)+1) (f (z+t)-f z) (by omega) oq
    rw [show f z+(f (z+t)-f z) = f (z+t) by omega] at r2 r4
    have r5 : f z+t ≤ r := by
      by_contra c0
      have := r4 (f z+t) (by omega) ad; omega
    have lr : l (z+t) ≤ l' r := by
      rcases r2.eq_or_lt with rfl|r2
      · exact nx.ge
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
  -- below that child
  obtain ⟨s,rfl⟩ : ∃ s, i = t+s := ⟨i-t,by omega⟩
  have et := eq t (by omega) ti
  have I := ih (n-(z+t)) (by omega) (z+t) rfl (by omega)
  have dpc : ∀ j, 1 ≤ j → j ≤ s → e (z+t) < e (z+t+j) := fun j a b => by have := c4 (z+t+j) (by omega) (by omega); omega
  rcases ad.eq_or_lt with ad|ad
  · rw [← ad] at I
    have := I s (by omega) (by omega) dpc (fun j a b => by
      have := eq (t+j) (by omega) (by omega)
      rw [← Nat.add_assoc,← Nat.add_assoc] at this; omega)
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact ⟨this.1,by omega⟩
  have Cx : Cd e' l' (f z+t) (f (z+t)) := by
    refine ⟨by omega,fun r u v => ?_,?_,fun r u v w => ?_⟩
    · have := A.2 r (by omega) (by omega); omega
    · have := A.2 (f (z+t)) (by omega) le_rfl; omega
    · rw [nx]; exact gp r (by omega) ⟨v,w⟩
  have eqs : ∀ j, 1 ≤ j → j < s → e (z+t+j)+e' (f z+t) = e' (f z+t+j)+e (z+t) ∧ l (z+t+j) = l' (f z+t+j) := fun j a b => by
    have := eq (t+j) (by omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at this; omega
  -- one step: from equality before `j` to the comparison at `j`
  have stp : ∀ j, 1 ≤ j → j ≤ s → (∀ j', 1 ≤ j' → j' < j → e (z+t+j')+e' (f (z+t)) = e' (f (z+t)+j')+e (z+t) ∧ l (z+t+j') = l' (f (z+t)+j')) →
      (f (z+t)+j ≤ m ∧ (e (z+t+j)+e' (f (z+t)) < e' (f (z+t)+j)+e (z+t) ∨ e (z+t+j)+e' (f (z+t)) = e' (f (z+t)+j)+e (z+t) ∧ l (z+t+j) ≤ l' (f (z+t)+j))) ∧
      (e' (f (z+t)+j)+e' (f z+t) < e' (f z+t+j)+e' (f (z+t)) ∨ e' (f (z+t)+j)+e' (f z+t) = e' (f z+t+j)+e' (f (z+t)) ∧ l' (f (z+t)+j) ≤ l' (f z+t+j)) := fun j a b E => by
    have h1 := I j a (by omega) (fun j' u v => dpc j' u (by omega)) E
    refine ⟨h1,H.std (f z+t) (f (z+t)) j (by omega) ad a h1.1 Cx (fun j' u v => ?_) (by have := dpc j a b; omega)⟩
    have := E j' u v; have := eqs j' u (by omega); have := dpc j' u (by omega); omega
  have all : ∀ j, j ≤ s → ∀ j', 1 ≤ j' → j' < j → e (z+t+j')+e' (f (z+t)) = e' (f (z+t)+j')+e (z+t) ∧ l (z+t+j') = l' (f (z+t)+j') := by
    intro j
    induction j with
    | zero => intro _ j' _ h; omega
    | succ j ihj =>
      intro js j' a b
      rcases (show j' ≤ j by omega).eq_or_lt with rfl|b
      · have := stp j' a (by omega) (ihj (by omega)); have := eqs j' a (by omega); omega
      · exact ihj (by omega) j' a b
  have fin := stp s (by omega) le_rfl (all s le_rfl)
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact ⟨by omega,by omega⟩

/-- **An increasing map with the gap condition into a standard sequence.** -/
theorem RMap.le_at (M : RMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) (h2 : e 2 = e' 2) (a : 3 ≤ i) (b : i ≤ n)
    (E : ∀ j, 3 ≤ j → j < i → e j = e' j ∧ l j = l' j) : i ≤ m ∧ (e i < e' i ∨ e i = e' i ∧ l i ≤ l' i) := by
  obtain ⟨s,rfl⟩ : ∃ s, i = 2+s := ⟨i-2,by omega⟩
  have := M.sub G G' H (n-2) 2 rfl le_rfl s (by omega) b (fun j u v => G.root _ (by omega) (by omega)) (fun j u v => by
    rw [M.two]; have := E (2+j) (by omega) (by omega); omega)
  rw [M.two] at this; omega

/-! ## The lexicographic order -/

/-- The first sequence is smaller: it is a proper beginning, or it is smaller at the first difference. -/
def Lx (e l : ℕ → ℕ) (n : ℕ) (e' l' : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ m ∧ (∀ i, 3 ≤ i → i < k → e i = e' i ∧ l i = l' i) ∧ (n < k ∨ 3 ≤ k ∧ k ≤ n ∧ (e k < e' k ∨ e k = e' k ∧ l k < l' k))
theorem Lx.trans (A : Lx e l n e' l' m) (A' : Lx e' l' m e'' l'' s) : Lx e l n e'' l'' s := by
  obtain ⟨k,k1,km,E,h⟩ := A
  obtain ⟨k',k1',km',E',h'⟩ := A'
  rcases Nat.lt_trichotomy k k' with v|rfl|v
  · refine ⟨k,k1,by omega,fun i a b => by have := E i a b; have := E' i a (by omega); omega,?_⟩
    rcases h with h|⟨a,b,h⟩
    · exact .inl h
    · have := E' k a v; exact .inr ⟨a,b,by omega⟩
  · refine ⟨k,k1,km',fun i a b => by have := E i a b; have := E' i a b; omega,?_⟩
    rcases h with h|⟨a,b,h⟩
    · exact .inl h
    · rcases h' with h'|⟨_,_,h'⟩
      · omega
      · exact .inr ⟨a,b,by omega⟩
  · refine ⟨k',k1',km',fun i a b => by have := E i a (by omega); have := E' i a b; omega,?_⟩
    rcases h' with h'|⟨a,b,h'⟩
    · omega
    · have := E k' a v
      rcases h with h|⟨a',b',h⟩
      · rcases Nat.lt_or_ge n k' with w|w
        · exact .inl w
        · exact .inr ⟨a,w,by omega⟩
      · exact .inr ⟨a,by omega,by omega⟩
/-- **An embedding does not decrease.** -/
theorem RMap.not_lx (M : RMap e l n e' l' m f) (G : Gr e n) (G' : Gr e' m) (H : SL e' l' m) (h2 : e 2 = e' 2) (m2 : 2 ≤ m) :
    ¬ Lx e' l' m e l n := by
  rintro ⟨k,k1,kn,E,h⟩
  have k3 : 3 ≤ k := by omega
  have := M.le_at G G' H h2 k3 kn fun j a b => ⟨(E j a b).1.symm,(E j a b).2.symm⟩
  omega

/-! ## Identity and composition -/

theorem RMap.id (n : ℕ) : RMap e l n e l n (fun i => i) :=
  ⟨rfl,fun _ _ _ h _ => h,fun _ _ h => h,fun _ _ _ => rfl,fun z i _ _ P => ⟨P.1,P.2.2⟩,fun z i _ _ P r u v => by
    have := P.2.2 r u v.1.le; have := v.2 i v.1 le_rfl; have := P.2.1; omega⟩
theorem Gr.par (G : Gr e n) (a : 3 ≤ x) (b : x ≤ n) : ∃ p, 2 ≤ p ∧ Par e p x ∧ ∀ r, Up e r x → r = p ∨ Up e r p := by
  classical
  have h2 : (fun p => p < x ∧ e p < e x) 2 := ⟨by omega,G.root x a b⟩
  have q := Nat.findGreatest_spec (P:=fun p => p < x ∧ e p < e x) (n:=x) (by omega) h2
  have gt := fun k => Nat.findGreatest_is_greatest (P:=fun p => p < x ∧ e p < e x) (n:=x) (k:=k)
  have p2 := Nat.le_findGreatest (P:=fun p => p < x ∧ e p < e x) (n:=x) (by omega) h2
  set p := Nat.findGreatest (fun p => p < x ∧ e p < e x) x
  have ge : ∀ r, p < r → r ≤ x → e x ≤ e r := fun r u v => by
    rcases v.eq_or_lt with rfl|v
    · exact le_rfl
    · by_contra c; exact gt r u v.le ⟨v,by omega⟩
  have o := G.one p p2 (by have := q.1; omega)
  have := ge (p+1) (by omega) q.1
  have := q.2
  refine ⟨p,p2,⟨q.1,by omega,fun r u v => by have := ge r u v; omega⟩,fun r U => ?_⟩
  rcases Nat.lt_trichotomy r p with v|v|v
  · exact .inr ⟨v,fun r' u w => U.2 r' u (by have := q.1; omega)⟩
  · exact .inl v
  · have := ge r v U.1.le; have := U.2 x U.1 le_rfl; omega
theorem RMap.path (M : RMap e l n e' l' m f) (G : Gr e n) (L : ℕ) (a2 : 2 ≤ c) : ∀ x, x ≤ n → Up e c x → L ≤ l x → (∀ r, c < r → Up e r x → L ≤ l r) →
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
        · rw [M.num p (by omega) (by omega)]; exact H p U'.1 Pu
        · exact lx.trans (B r w v)
theorem RMap.trans (M : RMap e l n e' l' m f) (M' : RMap e' l' m e'' l'' s f') (G' : Gr e' m) : RMap e l n e'' l'' s (fun i => f' (f i)) := by
  have two : ∀ i, 2 ≤ i → i ≤ n → 2 ≤ f i := fun i a b => by
    rcases a.eq_or_lt with rfl|a
    · exact M.two.ge
    · have := M.mono 2 i le_rfl a b; rw [M.two] at this; omega
  have three : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by have := M.mono 2 i le_rfl a b; rw [M.two] at this; omega
  have key : ∀ z i, 2 ≤ z → i ≤ n → Par e z i → Up e'' (f' (f z)) (f' (f i)) ∧ ∀ r, f' (f z) < r → Up e'' r (f' (f i)) → l i ≤ l'' r := fun z i a b P => by
    have := P.1
    exact M'.path G' (l i) (two z a (by omega)) (f i) (M.le i (by omega) b) (M.anc z i a b P) (M.num i (by omega) b).ge (M.gap z i a b P)
  exact ⟨by rw [M.two,M'.two],fun i j a b c => M'.mono _ _ (two i a (by omega)) (M.mono i j a b c) (M.le j (by omega) c),fun i a b => M'.le _ (two i a b) (M.le i a b),
    fun i a b => (M'.num _ (three i a b) (M.le i (by omega) b)).trans (M.num i a b),fun z i a b P => (key z i a b P).1,fun z i a b P => (key z i a b P).2⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest.RMap.not_lx
