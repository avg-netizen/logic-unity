import LogicUnity.CrossRepo.RoadCrossRootOpsLiftMap
/-!
# CROSS-ROOT: a relation on tapes that lets the level grow

* **`LiftEmb P Q`**: a strictly increasing map `f` of the rows of `P` to the rows of `Q`; the image of a row has at least its kind and level, in the order `R < N < S` (by level) `< K, F < V`; the row to which row `i` refers goes to a row on the chain of references from `f i`; the rows of this chain strictly between them have at least the kind and level of row `i`. It is decidable.
* `nest_lift`: `NestEmb` implies it.
* **`LiftL.not_lift`**: on the tapes below `pairR b`, if `LiftEmb P Q` and `Q` has no row `V`, then `Q` is not smaller than `P` in the order of the rows.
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
open Kd
open Nest (Cd Mat SL Rl Cu Par Gr Up UMap Lx Rt SU)
variable {g h g' h' : ℕ → Kd} {k k' : Kd} {n m a b c d p q r s t y z x l i j W : ℕ} {f : ℕ → ℕ} {P Q U : Pat}

/-! ## The rows of number 0 -/

theorem num_zero (G : Good g (n+1)) (a : 3 ≤ i) (b : i ≤ n) : num W g i = 0 ↔ g i = R := by
  have L := G i (by omega) (by omega)
  constructor
  · intro e
    unfold num at e
    cases c : g i with
    | B => have := (law_B c).mp L; omega
    | R => rfl
    | _ => rw [c] at e; dsimp only at e; omega
  · exact num_R
/-- **The rows `R` are the children of row 2, and their children are rows `N`.** -/
theorem NestL.rt (T : NestL W g n) : Rt (dep g) (num W g) n := by
  have G := T.tame.good
  have D := T.dp
  constructor
  · intro i a b
    rw [num_zero G a b]
    have q := D i a b
    rw [D.dep a b]
    constructor
    · intro e; rw [pt_R e]
    · intro e
      have p2 : pt g i = 2 := by
        by_contra c
        have := D.gr.root (pt g i) (by omega) (by omega); omega
      have L := G i (by omega) (by omega)
      cases c : g i with
      | B => have := (law_B c).mp L; omega
      | R => rfl
      | N z => have := (law_N c).mp L; rw [pt_N c] at p2; omega
      | K z => have := (law_K c).mp L; rw [pt_K c] at p2; omega
      | F z => have := (law_F c).mp L; rw [pt_F c] at p2; omega
      | S t z => have := (law_S c).mp L; rw [pt_S c] at p2; omega
      | V => have := (law_V c).mp L; rw [pt_V c] at p2; omega
  · intro p c p3 cn e P
    have pc := P.1
    rw [num_zero G p3 (by omega)] at e
    obtain ⟨c3,q⟩ := D.of_par (by omega) cn P
    have L := G c (by omega) (by omega)
    cases k : g c with
    | B => have := (law_B k).mp L; omega
    | R => rw [num_R k]; omega
    | N z => rw [num_N k]
    | K z =>
      obtain ⟨_,_,nf,_⟩ := (law_K k).mp L
      rw [pt_K k] at q; subst q
      rcases nfs_cases nf with ⟨a,w⟩|⟨a,w⟩|⟨s,a,w⟩ <;> rw [e] at w <;> cases w
    | F z =>
      obtain ⟨_,_,⟨y,w,_⟩,_⟩ := (law_F k).mp L
      rw [pt_F k] at q; subst q
      rw [e] at w; cases w
    | S t z =>
      obtain ⟨t3,tz,_,_,o,_⟩ := (law_S k).mp L
      rw [pt_S k] at q; subst q
      have := o z tz pc
      rw [pt_R e] at this; omega
    | V =>
      obtain ⟨_,t,w,_⟩ := (law_V k).mp L
      rw [pt_V k] at q
      rw [q,e] at w; cases w

/-! ## The maps -/

/-- **A map of rows that may raise the level.** -/
structure UpMap (g : ℕ → Kd) (n : ℕ) (h : ℕ → Kd) (m : ℕ) (f : ℕ → ℕ) : Prop where
  two : f 2 = 2
  mono : ∀ j < n+1, ∀ i < j, 2 ≤ i → f i < f j
  le : ∀ i < n+1, 2 ≤ i → f i ≤ m
  kind : ∀ i < n+1, 3 ≤ i → kle (kno g i) (kno h (f i))
  ref : ∀ i < n+1, 3 ≤ i → 2 ≤ pt g i ∧ pt g i < i ∧ Chn (kno g i) h m (f (pt g i)) (f i)
theorem RowMap.up (M : RowMap g n h m f) : UpMap g n h m f := ⟨M.two,M.mono,M.le,fun i a b => by rw [M.kind i a b]; exact .inr ⟨rfl,le_rfl⟩,M.ref⟩
instance : Decidable (UpMap g n h m f) := decidable_of_iff (f 2 = 2 ∧ (∀ j < n+1, ∀ i < j, 2 ≤ i → f i < f j) ∧ (∀ i < n+1, 2 ≤ i → f i ≤ m) ∧
    (∀ i < n+1, 3 ≤ i → kle (kno g i) (kno h (f i))) ∧ ∀ i < n+1, 3 ≤ i → 2 ≤ pt g i ∧ pt g i < i ∧ Chn (kno g i) h m (f (pt g i)) (f i))
  ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun M => ⟨M.two,M.mono,M.le,M.kind,M.ref⟩⟩

section
variable {α : Type*} [LE α] {l l' : ℕ → α}
theorem UpMap.umap (M : UpMap g n h m f) (D : Dp g n) (D' : Dp h m) (E : ∀ i r, 3 ≤ i → i ≤ n → 3 ≤ r → r ≤ m → (l i ≤ l' r ↔ kle (kno g i) (kno h r))) :
    UMap (Shape.dep g) l n (Shape.dep h) l' m f := by
  have f3 : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by have := M.mono i (by omega) 2 (by omega) le_rfl; rw [M.two] at this; omega
  have ch : ∀ i, 3 ≤ i → i ≤ n → Up (Shape.dep h) (f (pt g i)) (f i) ∧ ∀ r, f (pt g i) < r → Up (Shape.dep h) r (f i) → kle (kno g i) (kno h r) := fun i a b => by
    obtain ⟨_,_,k,k1,k2,k3,k4⟩ := M.ref i (by omega) a
    obtain ⟨u,v⟩ := D'.chn_up k (f i) k2 (f3 i a b) (M.le i (by omega) (by omega)) k3 fun j a b => (k4 j a b).1
    refine ⟨u,fun r p q => ?_⟩
    obtain ⟨j,j1,j2,rfl⟩ := v r p q
    exact (k4 j j1 j2).2
  refine ⟨M.two,fun i j a b c => M.mono j (by omega) i b a,fun i a b => M.le i (by omega) a,fun i a b => ?_,fun z i a b P => ?_,fun z i a b P r p q => ?_⟩
  · exact (E i _ a b (f3 i a b) (M.le i (by omega) (by omega))).mpr (M.kind i (by omega) a)
  · obtain ⟨i3,rfl⟩ := D.of_par a b P
    exact (ch i i3 b).1
  · obtain ⟨i3,rfl⟩ := D.of_par a b P
    have : 2 ≤ f (pt g i) := by
      rcases a.eq_or_lt with e|e
      · rw [← e,M.two]
      · have := f3 _ e (by have := P.1; omega); omega
    exact (E i r i3 b (by omega) (by have := q.1; have := M.le i (by omega) (by omega); omega)).mpr ((ch i i3 b).2 r p q)
theorem UpMap.of_umap (M : UMap (Shape.dep g) l n (Shape.dep h) l' m f) (D : Dp g n) (D' : Dp h m) (E : ∀ i r, 3 ≤ i → i ≤ n → 3 ≤ r → r ≤ m → (l i ≤ l' r ↔ kle (kno g i) (kno h r))) :
    UpMap g n h m f := by
  have f3 : ∀ i, 3 ≤ i → i ≤ n → 3 ≤ f i := fun i a b => by have := M.mono 2 i le_rfl a b; rw [M.two] at this; omega
  refine ⟨M.two,fun j a i b c => M.mono i j c b (by omega),fun i a b => M.le i b (by omega),fun i a b => ?_,fun i a b => ?_⟩
  · exact (E i _ b (by omega) (f3 i b (by omega)) (M.le i (by omega) (by omega))).mp (M.num i b (by omega))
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
    refine ⟨by omega,(E i _ b (by omega) (by omega) (by have := w.2.1; omega)).mp (M.gap _ i q.1 (by omega) P _ w.1 w.2)⟩
end
theorem num_kle (B : Bd W g n) (B' : Bd W h m) : ∀ i r, 3 ≤ i → i ≤ n → 3 ≤ r → r ≤ m → (num W g i ≤ num W h r ↔ kle (kno g i) (kno h r)) :=
  fun i r a b c d => num_le_iff (B i a b) (B' r c d)

theorem UpMap.congr (M : UpMap g n h m f) (E : ∀ i, 3 ≤ i → i ≤ n → kno g' i = kno g i ∧ pt g' i = pt g i)
    (E' : ∀ i, 3 ≤ i → i ≤ m → kno h' i = kno h i ∧ pt h' i = pt h i) (L : ∀ i, 3 ≤ i → i ≤ m → pt h i < i) : UpMap g' n h' m f := by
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

/-! ## The relation on tapes -/

/-- **The relation between tapes.** -/
def LiftEmb (P Q : Pat) : Prop := ∃ f, UpMap (kdAt P) P.length (kdAt Q) Q.length f
theorem nest_lift (H : NestEmb P Q) : LiftEmb P Q := H.imp fun _ M => M.up
instance decLiftEmb : DecidableRel LiftEmb := fun P Q => by
  by_cases c : P.length < 2
  · exact .isTrue ⟨id,rfl,fun j a i b d => by omega,fun i a b => by omega,fun i a b => by omega,fun i a b => by omega⟩
  · refine decidable_of_iff (∃ f : Fin (P.length+1) → Fin (Q.length+1), UpMap (kdAt P) P.length (kdAt Q) Q.length fun i => if h : i < P.length+1 then f ⟨i,h⟩ else 0) ?_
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
theorem lift_iff (G : Good g (n+1)) (H : Good h (m+1)) : LiftEmb (tape g n) (tape h m) ↔ ∃ f, UpMap g n h m f := by
  have lt : ∀ {g : ℕ → Kd} {n}, Good g (n+1) → ∀ i, 3 ≤ i → i ≤ n → pt g i < i := fun G i a b => pt_lt (G i (by omega) (by omega)) (by omega)
  have q1 := fun i (a : 3 ≤ i) (b : i ≤ n) => kno_congr G (g':=kdAt (tape g n)) (fun i a b => kdAt_tape G a b) (i:=i) (by omega) b
  have q2 := fun i (a : 3 ≤ i) (b : i ≤ m) => kno_congr H (g':=kdAt (tape h m)) (fun i a b => kdAt_tape H a b) (i:=i) (by omega) b
  unfold LiftEmb; rw [tape_length,tape_length]
  refine ⟨fun ⟨f,M⟩ => ⟨f,M.congr (fun i a b => ⟨(q1 i a b).1.symm,(q1 i a b).2.symm⟩) (fun i a b => ⟨(q2 i a b).1.symm,(q2 i a b).2.symm⟩) fun i a b => by rw [(q2 i a b).2]; exact lt H i a b⟩,
    fun ⟨f,M⟩ => ⟨f,M.congr q1 q2 (lt H)⟩⟩
theorem NestL.lift_iff (T : NestL W g n) (T' : NestL W h m) : LiftEmb (tape g n) (tape h m) ↔ ∃ f, UMap (dep g) (num W g) n (dep h) (num W h) m f :=
  (Shape.lift_iff T.tame.good T'.tame.good).trans ⟨fun ⟨f,M⟩ => ⟨f,M.umap T.dp T'.dp (num_kle T.bd T'.bd)⟩,fun ⟨f,M⟩ => ⟨f,.of_umap M T.dp T'.dp (num_kle T.bd T'.bd)⟩⟩

/-- There is no row `V`. -/
def NoV (P : Pat) : Prop := ∀ i < P.length+1, 3 ≤ i → kdAt P i ≠ V
instance : DecidablePred NoV := fun _ => inferInstanceAs (Decidable (∀ i < _, _ → _))
theorem NestL.core (T : NestL W g n) (v : NoV (tape g n)) : CoreL W g n := by
  rcases T.tame with C|⟨m,_,_,_,rfl,_,G,_,_,e,_⟩
  · exact C
  · have q := v (m+2) (by rw [tape_length]; omega)
    have := ((law_V e).mp (G (m+2) (by omega) (by omega))).1
    exact absurd ((kdAt_tape G (by omega) le_rfl).trans e) (q (by omega))
/-- **A map that may raise the level excludes that the second tape is smaller in the order of the rows.** -/
theorem LiftL.not_lift (T : NestL W g n) (T' : LiftL W h m) (v : NoV (tape h m)) (H : LiftEmb (tape g n) (tape h m)) : ¬ Lx (dep h) (num W h) m (dep g) (num W g) n := by
  obtain ⟨f,M⟩ := (T.lift_iff T'.nest).mp H
  exact M.not_lx T.dp.gr T'.nest.dp.gr T'.nest.std (fun p q a b c d => T'.su (T'.nest.core v) a q b c d) T.rt T'.nest.rt
    ((dep_two T.tame.good T.two).trans (dep_two T'.nest.tame.good T'.nest.two).symm) T'.nest.two
theorem NestL.lift_refl (T : NestL W g n) : LiftEmb (tape g n) (tape g n) := nest_lift T.refl
theorem NestL.lift_trans (T : NestL W g n) (T' : NestL W h m) (T'' : NestL W g' r) (A : LiftEmb (tape g n) (tape h m)) (A' : LiftEmb (tape h m) (tape g' r)) : LiftEmb (tape g n) (tape g' r) := by
  obtain ⟨f,M⟩ := (T.lift_iff T').mp A
  obtain ⟨f',M'⟩ := (T'.lift_iff T'').mp A'
  exact (T.lift_iff T'').mpr ⟨_,M.trans M' T'.dp.gr⟩
/-- A child with a larger number has number 1 or the largest number. -/
theorem NestL.rise (T : NestL W g n) (C : CoreL W g n) (p3 : 3 ≤ p) (cn : c ≤ n) (P : Par (dep g) p c) (l : num W g p < num W g c) : num W g p = 0 ∨ num W g c = W+2 := by
  have pc := P.1
  obtain ⟨c3,q⟩ := T.dp.of_par (by omega) cn P
  cases k : g c with
  | B => have : num W g c = 0 := by unfold num; rw [k]
         omega
  | R => rw [num_R k] at l; omega
  | N z => rw [num_N k] at l; omega
  | K z => exact .inr (num_K k)
  | F z => exact .inr (num_F k)
  | V => exact absurd k (C.noV _ (by omega) cn)
  | S t z =>
    have r := ref_S C.good (by omega) cn k
    rw [pt_S k] at q; subst q
    have := T.wl c t z (by omega) cn k z r.2.1 pc fun r a b => (P.2.2 r a b).le
    omega
/-! ## The level as a program for the kernel -/

/-- The level of a head, with a bound for the number of rounds. -/
def lvlF (g : ℕ → Kd) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,t => match g t with
    | K y => match g y with
      | S s _ => if s < t then lvlF g n s+1 else 1
      | _ => 1
    | _ => 0
theorem lvlF_eq : ∀ n t, t < n → lvlF g n t = lvl g t
  | 0,_,h => by omega
  | n+1,t,h => by
    rw [lvlF,lvl]
    cases g t with
    | K y =>
      dsimp only
      cases g y with
      | S s x =>
        dsimp only
        by_cases c : s < t
        · rw [if_pos c,dif_pos c,lvlF_eq n s (by omega)]
        · rw [if_neg c,dif_neg c]
      | _ => rfl
    | _ => rfl
def knoF (g : ℕ → Kd) (i : ℕ) : ℕ × ℕ :=
  match g i with
  | B => (0,0) | R => (0,0) | N _ => (0,1) | S t _ => (0,lvlF g (t+1) t+1) | K _ => (1,0) | F _ => (1,0) | V => (2,0)
theorem knoF_eq (g : ℕ → Kd) (i : ℕ) : kno g i = knoF g i := by
  unfold kno knoF
  cases g i with
  | S t z => dsimp only; rw [lvlF_eq _ _ (Nat.lt_succ_self t)]
  | _ => rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.LiftL.not_lift
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.NestL.rise
