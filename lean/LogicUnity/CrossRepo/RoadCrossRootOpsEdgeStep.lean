import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeLaw
/-!
# CROSS-ROOT: the raw steps keep the law with the bound

* `TameL W g n`: the first `n` rows satisfy `CoreL W`, or the last two rows are `S t m`, `V` after a row `F t` and the rows before them satisfy it.
* `CoreL.snoc`, `CoreL.pairs`: one row more, and pairs after a head. `repL`: a block of rows repeated, which is what rule 4 makes.
* **`TameL.step`**, **`TameL.reach`**: every tape that is reached from a tame tape is tame, with the same `W`.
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
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach
open Kd
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d q r s t y z st en x l j p i W L : ℕ} {P Q : Pat}

theorem CoreL.congr (C : CoreL W g n) (E : ∀ i ≤ n, h i = g i) : CoreL W h n := by
  have G := C.good
  have pe : ∀ i ≤ n, pt h i = pt g i := fun i l => pt_congr (E i l)
  refine ⟨G.congr fun i l => E i (by omega),fun m a b => by rw [E m b]; exact C.noV m a b,fun m z a b e i i1 i2 => ?_,fun m z a b e i i1 i2 e' => ?_,
    fun m t z a b e => ?_,fun q t a b e f => ?_,fun q t a b e f => ?_,fun t p l a b H r => ?_⟩
  · rw [E m b] at e; rw [pe i (by omega)]; exact C.refs m z a b e i i1 i2
  · rw [E m b] at e; rw [pe i (by omega)] at e'; rw [E i (by omega)]; exact C.keyK m z a b e i i1 i2 e'
  · rw [E m b] at e
    have := ref_S G a b e
    obtain ⟨s,j,w1,w2⟩ := C.lab m t z a b e
    have := w1.lt G (by omega) (by omega)
    exact ⟨s,j,w1.old G E (by omega) (by omega),w2.old G E (by omega) (by omega)⟩
  · rw [E _ (by omega)] at e f; rw [pe _ b]; exact C.next q t a b e f
  · rw [E _ (by omega)] at e f
    obtain ⟨p,p1,p2⟩ := C.run q t a b e f
    exact ⟨p,p1,fun j l => by rw [E _ (by omega),E _ (by omega)]; exact p2 j l⟩
  · refine C.wt t p l a b (H.old (G.congr fun i l => E i (by omega)) (fun i l => (E i l).symm) (by omega) (by omega)) fun j l => ?_
    rw [← E _ (by omega),← E (t+2+2*j) (by omega)]; exact r j l

/-- One row more. -/
theorem CoreL.snoc (C : CoreL W g n) (H : Good g (n+1+1)) (nv : g (n+1) ≠ V)
    (rf : ∀ z, link (g (n+1)) = some z → ∀ i, z < i → i < n+1 → z ≤ pt g i)
    (ky : ∀ b, g (n+1) = K b → ∀ i, b < i → i < n+1 → pt g i = b → g i = K b)
    (lb : ∀ t z, g (n+1) = S t z → ∃ s j, Bs g z s ∧ AncL g s j t)
    (nx : ∀ t, 2 ≤ n → g (n-1) = F t → g n = K (n-1) → pt g (n+1) ≤ t)
    (rn : ∀ t, g n = F t → g (n+1) ≠ K n)
    (w : ∀ l, Lev g (n+1) l → l ≤ W) : CoreL W g (n+1) := by
  refine ⟨H,fun m a b => ?_,fun m z a b => ?_,fun m z a b => ?_,fun m t z a b => ?_,fun q t a b e f => ?_,fun q t a b e f => ?_,fun t p l a b L r => ?_⟩
  · rcases Nat.le_succ_iff.mp b with c|rfl
    · exact C.noV m a c
    · exact nv
  · rcases Nat.le_succ_iff.mp b with c|rfl
    · exact C.refs m z a c
    · exact rf z
  · rcases Nat.le_succ_iff.mp b with c|rfl
    · exact C.keyK m z a c
    · exact ky z
  · rcases Nat.le_succ_iff.mp b with c|rfl
    · exact C.lab m t z a c
    · exact lb t z
  · rcases Nat.le_succ_iff.mp b with c|c
    · exact C.next q t a c e f
    · obtain rfl : n = q+1 := by omega
      exact nx t (by omega) e f
  · rcases Nat.le_succ_iff.mp b with c|c
    · exact C.run q t a c e f
    · obtain rfl : n = q := by omega
      exact absurd f (rn t e)
  · rcases Nat.le_succ_iff.mp b with c|c
    · exact C.wt t p l a c L r
    · rcases Nat.eq_zero_or_pos p with rfl|c'
      · obtain rfl : t = n+1 := by omega
        have := w l L; omega
      · obtain ⟨e,f⟩ := r (p-1) (by omega)
        rw [show t+1+2*(p-1) = n by omega] at e f
        rw [show t+2+2*(p-1) = n+1 by omega] at f
        exact absurd f (rn t e)

theorem Lev.unique (H : Lev g t l) : ∀ {l'}, Lev g t l' → l = l' := by
  induction H with
  | one e f =>
    intro l' H'
    cases H' with
    | one => rfl
    | up e' f' _ => rw [e] at e'; cases e'; rw [f] at f'; cases f'
  | up e f _ ih =>
    intro l' H'
    cases H' with
    | one e' f' => rw [e] at e'; cases e'; rw [f] at f'; cases f'
    | up e' f' H' => rw [e] at e'; cases e'; rw [f] at f'; cases f'; rw [ih H']
/-- Every head has a level. -/
theorem key_lev (G : Good g (n+1)) : ∀ t, 1 ≤ t → t ≤ n → Key g t → ∃ l, Lev g t l := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rintro a b ⟨y,e,nf⟩
    obtain ⟨y3,yt,yn,_⟩ := (law_K e).mp (G t a (by omega))
    rcases nfs_cases yn with ⟨x,f⟩|⟨x,f⟩|⟨s,x,f⟩
    · exact ⟨1,.one e f⟩
    · exact absurd f (nf x)
    · obtain ⟨s3,sx,xy,ks,_⟩ := (law_S f).mp (G y (by omega) (by omega))
      obtain ⟨l,w⟩ := ih s (by omega) (by omega) (by omega) ks
      exact ⟨l+1,.up e f w⟩
/-- A row `K` over a row `F` has no level. -/
theorem Lev.notF (H : Lev g t l) (e : g t = K y) (f : g y = F a) : False := by
  cases H with
  | one e' f' => rw [e] at e'; cases e'; rw [f] at f'; cases f'
  | up e' f' _ => rw [e] at e'; cases e'; rw [f] at f'; cases f'
theorem Lev.isK (H : Lev g t l) : ∃ y, g t = K y := by
  cases H with
  | one e _ => exact ⟨_,e⟩
  | up e _ _ => exact ⟨_,e⟩

/-- **`p` pairs after a head**. -/
theorem CoreL.pairs (C : CoreL W g t) (H : Good g (t+2*p+1)) (three : 3 ≤ t) (r : RunL g t p) (lv : Lev g t l) (w : l+p ≤ W) : CoreL W g (t+2*p) := by
  obtain ⟨y0,ty⟩ := lv.isK
  have sp : ∀ m, m ≤ t+2*p → m ≤ t ∨ ∃ j < p, (m = t+1+2*j ∧ g m = F t) ∨ (m = t+2+2*j ∧ g m = K (t+1+2*j)) := fun m b => by
    rcases Nat.lt_or_ge t m with c|c
    · right
      rcases Nat.mod_two_eq_zero_or_one (m-t-1) with e|e
      · obtain ⟨j,rfl⟩ : ∃ j, m = t+1+2*j := ⟨(m-t-1)/2,by omega⟩
        exact ⟨j,by omega,.inl ⟨rfl,(r j (by omega)).1⟩⟩
      · obtain ⟨j,rfl⟩ : ∃ j, m = t+2+2*j := ⟨(m-t-1)/2,by omega⟩
        exact ⟨j,by omega,.inr ⟨rfl,(r j (by omega)).2⟩⟩
    · exact .inl c
  refine ⟨H,fun m a b => ?_,fun m z a b e i i1 i2 => ?_,fun m z a b e i i1 i2 e' => ?_,fun m x z a b e => ?_,fun q x a b e f => ?_,fun q x a b e f => ?_,fun x p' l' a b L r' => ?_⟩
  · rcases sp m b with c|⟨j,_,⟨_,e⟩|⟨_,e⟩⟩
    · exact C.noV m a c
    · rw [e]; exact fun h => by cases h
    · rw [e]; exact fun h => by cases h
  · rcases sp m b with c|⟨j,jp,⟨c,f⟩|⟨c,f⟩⟩
    · exact C.refs m z a c e i i1 i2
    · rw [f] at e; obtain rfl : t = z := Option.some.inj e
      rcases sp i (by omega) with c'|⟨j',_,⟨c',f'⟩|⟨c',f'⟩⟩
      · omega
      · rw [pt_F f']
      · rw [pt_K f']; omega
    · rw [f] at e; have := Option.some.inj e; omega
  · rcases sp m b with c|⟨j,jp,⟨c,f⟩|⟨c,f⟩⟩
    · exact C.keyK m z a c e i i1 i2 e'
    · rw [f] at e; cases e
    · rw [f] at e; cases e; omega
  · rcases sp m b with c|⟨j,jp,⟨c,f⟩|⟨c,f⟩⟩
    · exact C.lab m x z a c e
    · rw [f] at e; cases e
    · rw [f] at e; cases e
  · rcases sp q (by omega) with c|⟨j,jp,⟨c,f'⟩|⟨c,f'⟩⟩
    · rcases c.eq_or_lt with rfl|c
      · rw [ty] at e; cases e
      · rcases Nat.lt_or_ge t (q+2) with c'|c'
        · obtain rfl : t = q+1 := by omega
          exact (lv.notF f e).elim
        · exact C.next q x a c' e f
    · rw [f'] at e; cases e
      rw [show q+2 = t+1+2*(j+1) by omega,pt_F (r (j+1) (by omega)).1]
    · rw [f'] at e; cases e
  · rcases sp q (by omega) with c|⟨j,jp,⟨c,f'⟩|⟨c,f'⟩⟩
    · rcases c.eq_or_lt with rfl|c
      · rw [ty] at e; cases e
      · exact C.run q x a c e f
    · rw [f'] at e; cases e
      exact ⟨j,c,fun i l => r i (by omega)⟩
    · rw [f'] at e; cases e
  · rcases sp x (by omega) with c|⟨j,jp,⟨c,f'⟩|⟨c,f'⟩⟩
    · rcases c.eq_or_lt with rfl|c
      · rw [L.unique lv]; omega
      · refine C.wt x p' l' a ?_ L r'
        by_contra c'
        rcases Nat.mod_two_eq_zero_or_one (t-x-1) with e|e
        · have := (r' ((t-x-1)/2) (by omega)).1
          rw [show x+1+2*((t-x-1)/2) = t by omega,ty] at this; cases this
        · have q := r' ((t-x-1)/2) (by omega)
          rw [show x+2+2*((t-x-1)/2) = t by omega] at q
          exact lv.notF q.2 q.1
    · obtain ⟨y,q⟩ := L.isK; rw [f'] at q; cases q
    · exact (L.notF f' (r j jp).1).elim

/-- The tapes of the cone below: `CoreL`, or the two last rows are `S t m`, `V` after `F t`. -/
def TameL (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop :=
  CoreL W g n ∨ ∃ m t p l, n = m+2 ∧ CoreL W g (m+1) ∧ Good g (m+3) ∧ g m = F t ∧ g (m+1) = S t m ∧ g (m+2) = V ∧ m = t+1+2*p ∧ RunL g t p ∧ Lev g t l ∧ l+p+1 ≤ W

theorem TameL.good (T : TameL W g n) : Good g (n+1) := by
  rcases T with C|⟨m,_,_,_,rfl,_,G,_⟩
  · exact C.good
  · exact G
theorem TameL.drop (T : TameL W g (n+1)) : CoreL W g n := by
  rcases T with C|⟨m,_,_,_,e,C,_⟩
  · exact C.pre (by omega)
  · obtain rfl : n = m+1 := by omega
    exact C

/-! ## Rule 5 -/

/-- Rule 5 at a row that refers to a head `en = K st`. -/
theorem CoreL.goFS (C : CoreL W g (n+1)) (en3 : 3 ≤ en) (el : en < n+1) (k0 : g en = K st) (zl : 3 ≤ z ∧ z < n+1)
    (_ : ∀ i, en < i → i < n+1 → en ≤ pt g i) (lk : link (g (n+1)) = some z)
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z)
    (lb : ∀ s a, g st = S s a → ∃ s' j, Bs g z s' ∧ AncL g s' j s)
    (H : Good (glue g st (n+1-st) (n+1) k') (n+(en-st)+1)) : CoreL W (glue g st (n+1-st) (n+1) k') (n+(en-st)) := by
  have r := ref_K C.good (by omega) (by omega) k0
  have X : Cop g (glue g st (n+1-st) (n+1) k') st en n (n+1-st) :=
    ⟨r.1,r.2,by omega,by omega,fun i l => glue_old (by omega),fun i a _ => glue_new (by omega) a,
      fun i a b => C.refs en st (by omega) (by omega) (by rw [k0]; rfl) i a b⟩
  have sim : Sim (g st) k' := by
    rcases hk with ⟨a,e,f⟩|⟨s,a,e,f⟩
    · exact .inl ⟨_,_,e,f⟩
    · exact .inr (.inl ⟨_,_,_,e,f⟩)
  have kz : link k' = some z ∧ ∀ b, k' ≠ K b := by
    rcases hk with ⟨a,_,f⟩|⟨s,a,_,f⟩ <;> rw [f] <;> exact ⟨rfl,fun _ h => by cases h⟩
  refine CoreL.cop (C.pre (by omega)) X H (by omega) (by rw [glue_at]; exact sim) (fun i a b e => ?_) (by rw [glue_at]; intro e; rw [e] at kz; cases kz.1)
    (fun w e => ?_) (fun b e => absurd (glue_at.symm.trans e) (kz.2 b)) (fun t w e => ?_) (fun t e f => ?_) (fun t _ => by rw [glue_at]; exact kz.2 n) (fun t e _ => ?_)
  · have : pt g i = st := by
      rcases e with e|⟨x,e⟩
      · exact pt_N e
      · exact pt_S e
    have := C.keyK en st (by omega) (by omega) k0 i a b this
    rcases e with e|⟨x,e⟩ <;> rw [e] at this <;> cases this
  · rw [glue_at,kz.1] at e; cases e
    exact C.refs (n+1) z (by omega) le_rfl lk
  · rw [glue_at] at e
    rcases hk with ⟨a,_,f⟩|⟨s,a,e',f⟩
    · rw [f] at e; cases e
    · rw [f] at e; cases e; exact lb _ _ e'
  · rw [pt_link (n:=n+1) (by rw [glue_at]; exact kz.1),← pt_link lk]
    exact C.next (n-1) t (by omega) (by omega) e (by rw [show n-1+1 = n by omega]; exact f) |>.trans' (by rw [show n-1+2 = n+1 by omega])
  · rcases hk with ⟨a,e',_⟩|⟨s,a,e',_⟩ <;> rw [e'] at e <;> cases e

theorem CoreL.goF (C : CoreL W g (n+1)) (e : g (n+1) = F z) (k0 : g z = K st)
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z)
    (H : Good (glue g st (n+1-st) (n+1) k') (n+(z-st)+1)) : CoreL W (glue g st (n+1-st) (n+1) k') (n+(z-st)) := by
  have r := ref_F C.good (by omega) le_rfl e
  exact C.goFS r.1 r.2 k0 r (C.refs (n+1) z (by omega) le_rfl (by rw [e]; rfl)) (by rw [e]; rfl) hk (fun s a f => ⟨s,0,.head k0 f,.self _⟩) H
theorem CoreL.goS (C : CoreL W g (n+1)) (e : g (n+1) = S t z) (k0 : g t = K st)
    (hk : (∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z)
    (H : Good (glue g st (n+1-st) (n+1) k') (n+(t-st)+1)) : CoreL W (glue g st (n+1-st) (n+1) k') (n+(t-st)) := by
  have r := ref_S C.good (by omega) le_rfl e
  have o := ((law_S e).mp (C.good (n+1) (by omega) (by omega))).2.2.2.2.1
  refine C.goFS r.1 (by omega) k0 ⟨by omega,r.2.2⟩ o (by rw [e]; rfl) hk (fun s a f => ?_) H
  obtain ⟨s',j,w1,w2⟩ := C.lab (n+1) t z (by omega) le_rfl e
  obtain ⟨j',w3⟩ := w2.trans (.up k0 f (.self _))
  exact ⟨s',j',w1,w3⟩
theorem CoreL.goK (C : CoreL W g (n+1)) (e : g (n+1) = K b)
    (hk : (∃ a, g b = N a ∧ k' = N b) ∨ ∃ s a, g b = S s a ∧ k' = S s b)
    (H : Good (glue g b (n+1-b) (n+1) k') (n+(n+1-b)+1)) : CoreL W (glue g b (n+1-b) (n+1) k') (n+(n+1-b)) := by
  have r := ref_K C.good (by omega) le_rfl e
  have X : Cop g (glue g b (n+1-b) (n+1) k') b (n+1) n (n+1-b) :=
    ⟨r.1,r.2,le_rfl,by omega,fun i l => glue_old (by omega),fun i a _ => glue_new (by omega) a,
      fun i a b' => C.refs (n+1) b (by omega) le_rfl (by rw [e]; rfl) i a b'⟩
  have sim : Sim (g b) k' := by
    rcases hk with ⟨a,e,f⟩|⟨s,a,e,f⟩
    · exact .inl ⟨_,_,e,f⟩
    · exact .inr (.inl ⟨_,_,_,e,f⟩)
  have kz : link k' = some b ∧ ∀ b, k' ≠ K b := by
    rcases hk with ⟨a,_,f⟩|⟨s,a,_,f⟩ <;> rw [f] <;> exact ⟨rfl,fun _ h => by cases h⟩
  refine CoreL.cop (C.pre (by omega)) X H (by omega) (by rw [glue_at]; exact sim) (fun i a b' e' => ?_) (by rw [glue_at]; intro e; rw [e] at kz; cases kz.1)
    (fun w e' => ?_) (fun b e => absurd (glue_at.symm.trans e) (kz.2 b)) (fun t w e' => ?_) (fun t e' f => ?_) (fun t _ => by rw [glue_at]; exact kz.2 n) (fun t e' _ => ?_)
  · have : pt g i = b := by
      rcases e' with e|⟨x,e⟩
      · exact pt_N e
      · exact pt_S e
    have := C.keyK (n+1) b (by omega) le_rfl e i a b' this
    rcases e' with e|⟨x,e⟩ <;> rw [e] at this <;> cases this
  · rw [glue_at,kz.1] at e'; cases e'
    exact C.refs (n+1) _ (by omega) le_rfl (by rw [e]; rfl)
  · rw [glue_at] at e'
    rcases hk with ⟨a,_,f⟩|⟨s,a,e1,f⟩
    · rw [f] at e'; cases e'
    · rw [f] at e'; cases e'
      obtain ⟨s',j,w1,w2⟩ := C.lab _ _ _ (by omega) (by omega) e1
      exact ⟨s',j,.side e1 w1,w2⟩
  · rw [pt_link (n:=n+1) (by rw [glue_at]; exact kz.1),← pt_K e]
    have := C.next (n-1) t (by omega) (by omega) e' (by rw [show n-1+1 = n by omega]; exact f)
    rwa [show n-1+2 = n+1 by omega] at this
  · rcases hk with ⟨a,e1,_⟩|⟨s,a,e1,_⟩ <;> rw [e1] at e' <;> cases e'

theorem CoreL.goKF (C : CoreL W g (n+1)) (e : g (n+1) = K n) (f : g n = F a)
    (H : Good (fun i => if i < n+1 then g i else if i = n+1 then S a n else V) (n+2+1)) :
    TameL W (fun i => if i < n+1 then g i else if i = n+1 then S a n else V) (n+2) := by
  have r := ref_F C.good (m:=n) (by have := ref_K C.good (by omega) le_rfl e; omega) (by omega) f
  obtain ⟨p,p1,p2⟩ := C.run n a (by omega) le_rfl f e
  obtain ⟨l,lv⟩ := key_lev C.good a (by omega) (by omega) ((law_F f).mp (C.good n (by omega) (by omega))).2.2.1
  have w : l+(p+1) ≤ W := C.wt a (p+1) l r.1 (by omega) lv fun j lj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp lj with c|rfl
    · exact p2 j c
    · rw [show a+1+2*j = n by omega,show a+2+2*j = n+1 by omega]; exact ⟨f,e⟩
  set h : ℕ → Kd := fun i => if i < n+1 then g i else if i = n+1 then S a n else V with hh
  have E : ∀ i ≤ n, h i = g i := fun i l => if_pos (by omega)
  have h1 : h (n+1) = S a n := by simp [hh]
  have h2 : h (n+2) = V := by simp [hh]
  have fn : h n = F a := by rw [E n le_rfl,f]
  refine .inr ⟨n,a,p,l,rfl,?_,H,fn,h1,h2,p1,fun j l => by rw [E _ (by omega),E _ (by omega)]; exact p2 j l,
    lv.old (C.good.mono (by omega)) E (by omega) (by omega),by omega⟩
  refine ((C.pre (Nat.le_succ n)).congr E).snoc (H.mono (by omega)) (by rw [h1]; exact fun h => by cases h) (fun z e i i1 i2 => ?_) (fun b e => ?_) (fun t z e => ?_)
    (fun t _ e e' => ?_) (fun t _ e => ?_) (fun l L => ?_)
  · rw [h1] at e; cases e; omega
  · rw [h1] at e; cases e
  · rw [h1] at e; cases e; exact ⟨_,0,.here fn,.self _⟩
  · rw [fn] at e'; cases e'
  · rw [h1] at e; cases e
  · obtain ⟨y,q⟩ := L.isK; rw [h1] at q; cases q

theorem TameL.goV (T : TameL W g (n+1)) (e : g (n+1) = V) (f : g (n-1) = F t)
    (H : Good (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)+1)) : CoreL W (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)) := by
  rcases T with C|⟨m,t0,p,l,mn,C,G,e1,e2,_,mt,r,lv,w⟩
  · exact absurd e (C.noV _ (by omega) le_rfl)
  obtain rfl : n = m+1 := by omega
  rw [show m+1-1 = m by omega] at f H ⊢
  obtain rfl : t = t0 := by rw [f] at e1; cases e1; rfl
  have t3 := ref_F C.good (by omega) (by omega) f
  set h : ℕ → Kd := glue g t (m+1+1-t) (m+1+1) (K (m+1)) with hh
  have E : ∀ i ≤ m+1, h i = g i := fun i l => glue_old (by omega)
  have h1 : h (m+2) = K (m+1) := glue_at
  have hS : h (m+1) = S t m := by rw [E _ le_rfl,e2]
  have lv' : Lev h (m+2) (l+1) := .up h1 hS (lv.old C.good E (by omega) (by omega))
  have base : CoreL W h (m+2) := by
    refine (C.congr E).snoc (H.mono (by omega)) (by rw [h1]; exact fun h => by cases h) (fun z e i i1 i2 => ?_) (fun b e i i1 i2 => ?_) (fun t z e => ?_)
      (fun t _ _ e' => ?_) (fun t e _ => ?_) (fun l' L => ?_)
    · rw [h1] at e; cases e; omega
    · rw [h1] at e; cases e; omega
    · rw [h1] at e; cases e
    · rw [hS] at e'; cases e'
    · rw [hS] at e; cases e
    · rw [L.unique lv']; omega
  have hl : m+1+(m-t) = m+2+2*p := by omega
  rw [hl] at H ⊢
  refine base.pairs H (by omega) (fun j lj => ?_) lv' (by omega)
  obtain ⟨c1,c2⟩ := r j lj
  have q1 : h (t+1+2*j+(m+1+1-t)) = _ := glue_new (by omega) (by omega)
  have q2 : h (t+2+2*j+(m+1+1-t)) = _ := glue_new (by omega) (by omega)
  rw [c1,Kd.up,up_ge le_rfl] at q1
  rw [c2,Kd.up,up_ge (by omega)] at q2
  rw [show m+2+1+2*j = t+1+2*j+(m+1+1-t) by omega,show m+2+2+2*j = t+2+2*j+(m+1+1-t) by omega,q1,q2]
  exact ⟨by congr 1; omega,rfl⟩

/-! ## Rule 4 -/

/-- The rows `a, …, a+L-1` repeated. -/
def repL (g : ℕ → Kd) (a L i : ℕ) : Kd := if i < a+L then g i else (g (a+(i-a)%L)).up a ((i-a)/L*L)

theorem up_zero (k : Kd) : k.up a 0 = k := by
  have : ∀ x, up a 0 x = x := fun x => by unfold Shape.up; split <;> rfl
  cases k <;> simp only [Kd.up,this]
theorem upL_up (k : Kd) (d e : ℕ) : (k.up a d).up a e = k.up a (d+e) := by
  have : ∀ x, up a e (up a d x) = up a (d+e) x := fun x => by unfold Shape.up; split_ifs <;> omega
  cases k <;> simp only [Kd.up,this]
theorem rep_old (l : i < a+L) : repL g a L i = g i := if_pos l
theorem rep_ge (l : a ≤ i) : repL g a L i = (g (a+(i-a)%L)).up a ((i-a)/L*L) := by
  unfold repL
  split
  · rw [Nat.mod_eq_of_lt (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_mul,up_zero]; congr 1; omega
  · rfl
theorem rep_add (L1 : 1 ≤ L) (l : a ≤ i) (c : ℕ) : repL g a L (i+c*L) = (repL g a L i).up a (c*L) := by
  rw [rep_ge (by omega),rep_ge l,upL_up]
  have : i+c*L-a = i-a+c*L := by omega
  rw [this,Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (by omega),Nat.add_mul]

/-- What is needed to repeat the rows from `a` on. -/
structure RepL (W : ℕ) (g : ℕ → Kd) (a L : ℕ) : Prop where
  core : CoreL W g (a-1+L)
  three : 3 ≤ a
  one : 1 ≤ L
  ov : ∀ i, a < i → i < a+L → a ≤ pt g i
  np : ∀ t, g a = F t → a+1 < a+L → g (a+1) ≠ K a
  kf : ∀ b, g a = K b → ∀ z, g b ≠ F z

namespace RepL
variable (R : RepL W g a L)
include R
theorem self_up (d : ℕ) : (g a).up a d = g a := by
  have G := R.core.good; have := R.three; have := R.one
  cases e : g a with
  | B => rfl
  | R => rfl
  | V => rfl
  | N x => have := ref_N G (by omega) (by omega) e; rw [Kd.up,up_lt (by omega)]
  | K x => have := ref_K G (by omega) (by omega) e; rw [Kd.up,up_lt (by omega)]
  | F x => have := ref_F G (by omega) (by omega) e; rw [Kd.up,up_lt (by omega)]
  | S x y => have := ref_S G (by omega) (by omega) e; rw [Kd.up,up_lt (by omega),up_lt (by omega)]
/-- Every row from `a` on is row `a` or refers to `a` or later. -/
theorem kinds (l : a ≤ i) : repL g a L i = g a ∨ a ≤ pt (repL g a L) i := by
  have three := R.three; have one := R.one
  have := Nat.mod_lt (i-a) one
  rcases Nat.eq_zero_or_pos ((i-a)%L) with c|c
  · left; rw [rep_ge l,c,Nat.add_zero,R.self_up]
  · right
    have o := R.ov (a+(i-a)%L) (by omega) (by omega)
    have G := R.core.good
    have L' := G (a+(i-a)%L) (by omega) (by omega)
    have nv := R.core.noV (a+(i-a)%L) (by omega) (by omega)
    have key : ∀ x, link (g (a+(i-a)%L)) = some x → a ≤ x → a ≤ pt (repL g a L) i := fun x e o => by
      have := link_up (a:=a) _ e ((i-a)/L*L)
      rw [← rep_ge l] at this
      rw [pt_link this,up_ge o]; omega
    cases e : g (a+(i-a)%L) with
    | B => have := (law_B e).mp L'; omega
    | R => rw [pt_R e] at o; omega
    | V => exact absurd e nv
    | N z => rw [pt_N e] at o; exact key z (by rw [e]; rfl) o
    | K z => rw [pt_K e] at o; exact key z (by rw [e]; rfl) o
    | F z => rw [pt_F e] at o; exact key z (by rw [e]; rfl) o
    | S t z => rw [pt_S e] at o; exact key z (by rw [e]; rfl) o
theorem at_a : repL g a L a = g a := rep_old (by have := R.one; omega)
theorem noV_all (l : 1 ≤ i) : repL g a L i ≠ V := by
  have := R.one; have := R.three
  unfold repL; split
  · exact R.core.noV i l (by omega)
  · have := Nat.mod_lt (i-a) R.one
    exact fun q => R.core.noV _ (by omega) (by omega) (up_V q)
theorem round (c1 : 1 ≤ c) (G : Good (repL g a L) (a-1+c*L+1)) :
    Estep a (tape (repL g a L) (a-1+c*L)) = some (tape (repL g a L) (a-1+2*c*L)) ∧ Good (repL g a L) (a-1+2*c*L+1) := by
  have three := R.three; have one := R.one
  have cl : L ≤ c*L := Nat.le_mul_of_pos_left _ c1
  have w : Wide (repL g a L) a (a-1+c*L+1) := by
    refine ⟨R.noV_all (by omega),fun b e z f => ?_,fun _ _ _ _ => R.noV_all (by omega),fun i x _ => ?_⟩
    · rw [R.at_a] at e
      have := ref_K R.core.good (by omega) (by omega) e
      rw [rep_old (by omega)] at f; exact R.kf b e z f
    · rcases R.kinds x.le with q|q
      · exact .inr (.inr (q.trans R.at_a.symm))
      · exact .inl q
  obtain ⟨e,H⟩ := open_at G w three (by omega)
  have E : openH (repL g a L) a (a-1+c*L) = repL g a L := funext fun i => by
    unfold openH
    split
    · rfl
    · rw [show a-1+c*L+1-a = c*L by omega,← rep_add one (by omega) c]; congr 1; omega
  rw [E,show a-1+c*L+(a-1+c*L+1-a) = a-1+2*c*L by rw [show 2*c*L = c*L+c*L by ring]; omega] at e H
  exact ⟨e,H⟩
theorem rounds : ∀ (j : ℕ) {c}, 1 ≤ c → Good (repL g a L) (a-1+c*L+1) →
    Eiter a j (tape (repL g a L) (a-1+c*L)) = some (tape (repL g a L) (a-1+c*2^j*L)) ∧ Good (repL g a L) (a-1+c*2^j*L+1)
  | 0,c,_,G => by simpa [Eiter] using G
  | j+1,c,c1,G => by
    obtain ⟨e,H⟩ := R.round c1 G
    have q := rounds j (c:=2*c) (by omega) H
    rw [show 2*c*2^j = c*2^(j+1) by ring] at q
    exact ⟨by rw [Eiter,e]; exact q.1,q.2⟩
theorem core_all : ∀ c, 1 ≤ c → Good (repL g a L) (a-1+c*L+1) → CoreL W (repL g a L) (a-1+c*L) := by
  have three := R.three; have one := R.one
  intro c c1
  induction c, c1 using Nat.le_induction with
  | base => intro _; rw [Nat.one_mul]; exact R.core.congr fun i l => rep_old (by omega)
  | succ c c1 ih =>
    intro G
    have cl : L ≤ c*L := Nat.le_mul_of_pos_left _ c1
    have sl : (c+1)*L = c*L+L := by ring
    have C := ih (G.mono (by omega))
    have nw : ∀ i, a ≤ i → repL g a L (i+c*L) = (repL g a L i).up a (c*L) := fun i l => rep_add one l c
    have X : Cop (repL g a L) (repL g a L) a (a+L) (a-1+c*L) (c*L) :=
      ⟨three,by omega,by omega,by omega,fun _ _ => rfl,fun i x _ => nw i x.le,fun i x y => by
        rw [pt_congr (g:=g) (rep_old y)]; exact R.ov i x y⟩
    have lst : repL g a L (a-1+c*L+1) = g a := by
      rw [show a-1+c*L+1 = a+c*L by omega,nw a le_rfl,R.at_a,R.self_up]
    have ptl : pt (repL g a L) (a-1+c*L+1) = pt (repL g a L) (a-1+c*L+1) := rfl
    have hl : ∀ z, link (g a) = some z → z < a := fun z e => by
      have := pt_lt (R.core.good a (by omega) (by omega)) (by omega); rwa [pt_link e] at this
    have old : ∀ i, i < a → repL g a L i = g i := fun i l => rep_old (by omega)
    have := C.cop X (by rw [show a-1+c*L+(a+L-a)+1 = a-1+(c+1)*L+1 by omega]; exact G) (by omega) (.inr (.inr (by rw [lst,R.at_a])))
      (fun _ _ _ _ s H => ?_) (by rw [lst,← R.at_a]; exact R.noV_all (by omega)) (fun z e i i1 i2 => ?_) (fun b e i i1 i2 e' => ?_)
      (fun t z e => C.lab a t z (by omega) (by omega) (by rw [R.at_a,← lst]; exact e)) (fun t e f => ?_) (fun t _ f => ?_) (fun t e l => ?_)
    · rwa [show a-1+c*L+(a+L-a) = a-1+(c+1)*L by omega] at this
    · have q : repL g a L (a-1+c*L+1) = repL g a L a := by rw [lst,R.at_a]
      cases H with
      | here e => exact .here (q.trans e)
      | head e f => exact .head (q.trans e) f
      | node e H => exact .node (q.trans e) H
      | side e H => exact .side (q.trans e) H
    · rw [lst] at e
      have := hl z e
      rcases Nat.lt_or_ge i a with w|w
      · exact C.refs a z (by omega) (by omega) (by rw [R.at_a]; exact e) i i1 w
      · rcases R.kinds w with v|v
        · rw [pt_link (by rw [v]; exact e)]
        · omega
    · rw [lst] at e
      have := hl b (by rw [e]; rfl)
      rcases Nat.lt_or_ge i a with w|w
      · exact C.keyK a b (by omega) (by omega) (by rw [R.at_a]; exact e) i i1 w e'
      · rcases R.kinds w with v|v
        · rw [v]; exact e
        · omega
    · -- a pair before the new copy
      have pa : ∀ z, link (g a) = some z → pt (repL g a L) (a-1+c*L+1) = z := fun z e => pt_link (by rw [lst]; exact e)
      have lt : pt (repL g a L) (a-1+c*L+1) < a := by
        have := pt_lt (R.core.good a (by omega) (by omega)) (by omega)
        cases q : g a with
        | B => have := (law_B q).mp (R.core.good a (by omega) (by omega)); omega
        | R => rw [pt_R (lst.trans q)]; omega
        | V => exact absurd q (by rw [← R.at_a]; exact R.noV_all (by omega))
        | N z => rw [pa z (by rw [q]; rfl)]; exact hl z (by rw [q]; rfl)
        | K z => rw [pa z (by rw [q]; rfl)]; exact hl z (by rw [q]; rfl)
        | F z => rw [pa z (by rw [q]; rfl)]; exact hl z (by rw [q]; rfl)
        | S t z => rw [pa z (by rw [q]; rfl)]; exact hl z (by rw [q]; rfl)
      rcases Nat.lt_or_ge (a-1+c*L-1) a with w|w
      · have w' : a-1+c*L = a := by omega
        rw [w'] at e f
        rw [R.at_a] at f; rw [old _ (by omega)] at e
        exact absurd e (R.kf _ f t)
      · rcases R.kinds w with v|v
        · rw [pa t (by rw [← v,e]; rfl)]
        · rw [pt_F e] at v; omega
    · rw [lst] at f
      have := hl _ (by rw [f]; rfl); omega
    · rw [R.at_a] at e; rw [rep_old l]; exact R.np t e l
end RepL

/-! ## All steps -/

theorem case_last (n2 : 2 ≤ n) (c : Raw.case (tape g (n+1)) ≠ .del) : Raw.case (tape g (n+1)) = kind (tape g (n+1)) ∧ copied (tape g (n+1)) ≠ none := by
  unfold Raw.case at c ⊢
  rw [if_neg (by simp; omega)] at c ⊢
  split at c
  · exact absurd rfl c
  · rename_i q; exact ⟨if_neg q,q⟩

theorem head_three' (G : Good g (n+1+1)) (n2 : 2 ≤ n) (nN : ∀ a, g (n+1) ≠ N a) (nR : g (n+1) ≠ R) : 3 ≤ (row g (n+1)).1.headD 0 := by
  have L := G (n+1) (by omega) (by omega)
  have key : ∀ t, 3 ≤ t → t < n+1 → Key g t → 3 ≤ pt g (pt g t) := by
    rintro t a b ⟨y,k,_⟩
    obtain ⟨y1,y2,y3,_⟩ := (law_K k).mp (G t (by omega) (by omega))
    rw [pt_K k]; exact nfs_ge G y3 (by omega) (by omega)
  cases e : g (n+1) with
  | B => have := (law_B e).mp L; omega
  | R => exact absurd e nR
  | N a => exact absurd e (nN a)
  | K b => obtain ⟨b3,bn,nf,_⟩ := (law_K e).mp L; rw [row_K e]; exact nfs_ge G nf (by omega) (by omega)
  | F z => obtain ⟨z3,zn,kz,_⟩ := (law_F e).mp L; rw [row_F e]; exact key z z3 zn kz
  | S t z => obtain ⟨t3,tz,zn,kt,_⟩ := (law_S e).mp L; rw [row_S e]; exact key t t3 (by omega) kt
  | V =>
    obtain ⟨v1,t,_,v3⟩ := (law_V e).mp L
    obtain ⟨t3,tz,kt,_⟩ := (law_F v3).mp (G _ (by omega) (by omega))
    rw [row_V e,pt_F v3]; exact key t t3 (by omega) kt

/-- **A raw step keeps the law.** -/
theorem TameL.step (T : TameL W g n) (e : rawStep (tape g n) j = some Q) : ∃ h m, Q = tape h m ∧ TameL W h m ∧ h 0 = g 0 := by
  have G := T.good
  rcases Nat.lt_or_ge n 3 with small|big
  · -- at most two rows
    rcases Nat.lt_or_ge n 1 with c|c
    · obtain rfl : n = 0 := by omega
      refine ⟨g,0,?_,T,rfl⟩
      revert e; simp only [rawStep,Raw.case,tape,copied]; simp
    have cp : ∀ i, 1 ≤ i → i ≤ 2 → i ≤ n → g i = B := fun i a b c => by
      have L := G i a (by omega)
      cases k : g i with
      | B => rfl
      | R => have := (law_R k).mp L; omega
      | N a => have := (law_N k).mp L; omega
      | K a => have := (law_K k).mp L; omega
      | F a => have := (law_F k).mp L; omega
      | S a b => have := (law_S k).mp L; omega
      | V => have := (law_V k).mp L; omega
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl|rfl
    · have t1 : tape g 1 = [([0,1,2],1)] := by simp [tape,row,cp 1 le_rfl (by omega) le_rfl]
      rw [t1] at e
      have : Raw.case [(([0,1,2] : Row),1)] = .del := by decide
      unfold rawStep at e; rw [this] at e; dsimp only at e
      split at e
      · obtain rfl := Option.some.inj e
        exact ⟨g,0,by simp [tape],T.elim (fun C => .inl (C.pre (by omega))) fun ⟨m,_,_,_,q,_⟩ => by omega,rfl⟩
      · cases e
    · unfold rawStep at e
      rw [show Raw.case (tape g 2) = .zero by unfold Raw.case; rw [if_pos (by simp)]] at e
      cases e
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have n2 : 2 ≤ n := by omega
  have L := G (n+1) (by omega) (by omega)
  have dropped : ∀ {Q}, some (tape g (n+1)).dropLast = some Q → ∃ h m, Q = tape h m ∧ TameL W h m ∧ h 0 = g 0 := fun q => by
    obtain rfl := Option.some.inj q
    exact ⟨g,n,tape_dropLast,.inl T.drop,rfl⟩
  have ifz : ∀ {o : Option Pat} {Q}, (if j = 0 then o else none) = some Q → o = some Q := fun q => by
    split at q
    · exact q
    · cases q
  unfold rawStep at e
  by_cases cd : Raw.case (tape g (n+1)) = .del
  · rw [cd] at e; exact dropped (ifz e)
  obtain ⟨ck,cn⟩ := case_last n2 cd
  have two : (tape g n).length ≠ 1 := by simp; omega
  have hd : (∀ a, g (n+1) ≠ N a) → g (n+1) ≠ R → Raw.case (tape g (n+1)) = .M := fun hN hR => by
    have q := head_three' G n2 hN hR
    obtain ⟨s,l',re⟩ : ∃ s l, row g (n+1) = (s,l) := ⟨_,_,rfl⟩
    rw [ck,tape_succ,re,kind_concat two]
    rw [re] at q
    have ne : s.take 3 ≠ [0,1,2] := fun e => by
      cases s with
      | nil => cases e
      | cons x xs =>
        rw [List.take_succ_cons] at e
        have := (List.cons.inj e).1
        simp at *; omega
    rw [if_neg (fun h => ne h.1),if_neg (fun h => ne h.1)]
  have fin : ∀ {h m}, Goes g n h m → Raw.case (tape g (n+1)) = .M → TameL W h m → h 0 = g 0 → ∃ h m, Q = tape h m ∧ TameL W h m ∧ h 0 = g 0 := fun {h m} go c t z => by
    rw [c] at e
    have := ifz e
    rw [go.2.1] at this
    exact ⟨h,m,(Option.some.inj this).symm,t,z⟩
  have core : g (n+1) ≠ V → CoreL W g (n+1) := fun v => by
    rcases T with C|⟨m,_,_,_,q,_,_,_,_,f,_⟩
    · exact C
    · obtain rfl : n = m+1 := by omega
      exact absurd f v
  cases f : g (n+1) with
  | B => have := (law_B f).mp L; omega
  | R =>
    have : Raw.case (tape g (n+1)) = .successor := by
      rw [ck,tape_succ,row_R f,kind_concat two,if_neg (by simp),if_pos (by simp)]
    rw [this] at e; exact dropped (ifz e)
  | N a =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨a3,an,fr⟩ := (law_N f).mp L
    have : Raw.case (tape g (n+1)) = .limit := (case_of_N n2 f).resolve_right cd
    rw [this] at e; dsimp only at e
    rw [tape_succ,row_N f,E_concat] at e
    have R : RepL W g a (n+1-a) := by
      refine ⟨C.pre (by omega),a3,by omega,fun i x y => C.refs (n+1) a (by omega) le_rfl (by rw [f]; rfl) i x (by omega),fun t p q r => ?_,fr.key⟩
      have w := C.next a t (by omega) (by omega) p r
      rcases Nat.lt_or_ge (a+2) (n+1) with c|c
      · have := C.refs (n+1) a (by omega) le_rfl (by rw [f]; rfl) (a+2) (by omega) c
        have := ref_F G (by omega) (by omega) p; omega
      · rw [show a+2 = n+1 by omega,pt_N f] at w
        have := ref_F G (by omega) (by omega) p; omega
    have E : ∀ i ≤ n, repL g a (n+1-a) i = g i := fun i l => rep_old (by omega)
    have ln : a-1+1*(n+1-a) = n := by omega
    have G' : Good (repL g a (n+1-a)) (a-1+1*(n+1-a)+1) := by rw [ln]; exact Good.congr (G.mono (by omega)) fun i l => E i (by omega)
    obtain ⟨r,H⟩ := R.rounds (j+1) le_rfl G'
    rw [ln,tape_old (G.mono (by omega)) E] at r
    have e' : Eiter a (j+1) (tape g n) = some Q := e
    rw [r] at e'
    exact ⟨_,_,(Option.some.inj e').symm,.inl (R.core_all _ (by rw [Nat.one_mul]; exact Nat.one_le_two_pow) H),rep_old (by omega)⟩
  | F z =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨z3,zn,⟨st,e1,nf⟩,o⟩ := (law_F f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n+1) := G.mono (by omega)
    have pt1 : pt g z = st := pt_K e1
    have go : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) → Goes g n (glue g st (n+1-st) (n+1) k') (n+(z-st)) := fun k' hk => by
      refine step_FS_at n2 G' e1 nf o zn z3 zn z3 ⟨by simp [e1],fun b f x => ?_,by simp [e1],
        fun i a b => .inl (o i a b)⟩ (fun u T => T) (row_F f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_
      · rw [e1] at f; cases f; exact nf x
      all_goals first | rfl | simp [pt1]
    obtain ⟨_,_,sf,_⟩ := (law_K e1).mp (G z (by omega) (by omega))
    rcases nfs_cases sf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · have hk : (∃ a, g st = N a ∧ N z = N z) ∨ ∃ s a, g st = S s a ∧ N z = S s z := .inl ⟨a,q,rfl⟩
      exact fin (go _ hk) cM (.inl (C.goF f e1 hk (go _ hk).2.2)) (glue_old (by omega))
    · exact absurd q (nf a)
    · have hk : (∃ a, g st = N a ∧ S s z = N z) ∨ ∃ s' a, g st = S s' a ∧ S s z = S s' z := .inr ⟨s,a,q,rfl⟩
      exact fin (go _ hk) cM (.inl (C.goF f e1 hk (go _ hk).2.2)) (glue_old (by omega))
  | S t z =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨t3,tz,zn,⟨st,e1,nf⟩,o,Tp,fr⟩ := (law_S f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have G' : Good g (n+1) := G.mono (by omega)
    have pt1 : pt g t = st := pt_K e1
    have go : ∀ k', ((∃ a, g st = N a ∧ k' = N z) ∨ ∃ s a, g st = S s a ∧ k' = S s z) → Goes g n (glue g st (n+1-st) (n+1) k') (n+(t-st)) := fun k' hk => by
      refine step_FS_at n2 G' e1 nf o (by omega) t3 zn (by omega) fr (fun u U => Tp.trans U) (row_S f) (by simp) ?_ ?_ rfl rfl hk ?_ ?_ <;>
        first | rfl | simp [pt1]
    obtain ⟨_,_,sf,_⟩ := (law_K e1).mp (G t (by omega) (by omega))
    rcases nfs_cases sf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · have hk : (∃ a, g st = N a ∧ N z = N z) ∨ ∃ s a, g st = S s a ∧ N z = S s z := .inl ⟨a,q,rfl⟩
      exact fin (go _ hk) cM (.inl (C.goS f e1 hk (go _ hk).2.2)) (glue_old (by omega))
    · exact absurd q (nf a)
    · have hk : (∃ a, g st = N a ∧ S s z = N z) ∨ ∃ s' a, g st = S s' a ∧ S s z = S s' z := .inr ⟨s,a,q,rfl⟩
      exact fin (go _ hk) cM (.inl (C.goS f e1 hk (go _ hk).2.2)) (glue_old (by omega))
  | K b =>
    have C := core (by rw [f]; exact fun h => by cases h)
    obtain ⟨b3,bn,nf,o,ad,_⟩ := (law_K f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    rcases nfs_cases nf with ⟨a,q⟩|⟨a,q⟩|⟨s,a,q⟩
    · have hk : (∃ a, g b = N a ∧ N b = N b) ∨ ∃ s a, g b = S s a ∧ N b = S s b := .inl ⟨a,q,rfl⟩
      have go := step_K_at n2 G f (by simp [q]) hk
      exact fin go cM (.inl (C.goK f hk go.2.2)) (glue_old (by omega))
    · obtain rfl : b = n := by have := ad a q; omega
      have go := step_KF_at n2 G f q
      exact fin go cM (C.goKF f q go.2.2) (if_pos (by omega))
    · have hk : (∃ a, g b = N a ∧ S s b = N b) ∨ ∃ s' a, g b = S s' a ∧ S s b = S s' b := .inr ⟨s,a,q,rfl⟩
      have go := step_K_at n2 G f (by simp [q]) hk
      exact fin go cM (.inl (C.goK f hk go.2.2)) (glue_old (by omega))
  | V =>
    obtain ⟨n5,t,es,ef⟩ := (law_V f).mp L
    have cM := hd (by simp [f]) (by simp [f])
    have ef : g (n-1) = F t := by rw [← ef]; congr 1
    have go := step_V_at n2 G f ef
    exact fin go cM (.inl (T.goV f ef go.2.2)) (glue_old (by omega))

/-- **All tapes below a tame tape are tame.** -/
theorem TameL.reach (T : TameL W g n) (w : Reaches (tape g n) Q) : ∃ h m, Q = tape h m ∧ TameL W h m ∧ h 0 = g 0 := by
  unfold Reaches at w
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨g,n,rfl,T,rfl⟩
  | head s _ ih =>
    obtain ⟨h,m,rfl,T',z⟩ := ih
    obtain ⟨j,e⟩ := s
    obtain ⟨h',m',e',T'',z'⟩ := T'.step e
    exact ⟨h',m',e',T'',z'.trans z⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.TameL.reach
