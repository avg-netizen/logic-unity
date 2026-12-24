import LogicUnity.CrossRepo.RoadCrossRootOpsGrowStep
import LogicUnity.CrossRepo.RoadCrossRootOpsNormFin

/-!
# CROSS-ROOT: which rows can follow a tape of a chain cone

Tapes are given by their shapes `g` and a number `n` of rows. `InC g n`: the tape is in a chain cone and lawful. `Nx g n k`: the tape with one more row of shape `k` is in a chain cone.
* **`Nx.downS`, `Nx.downF`**: if a row that refers to `z` can follow, then `N z` can follow. **`Nx.back`**: if `N a` can follow, then a second row like row `a` can follow.
* `HeadLab`: a list of heads `T 1, …, T m` in the tape. **`Nx.lower`**: if `S (T i) z` can follow, then so can `S (T j) z` for `1 ≤ j < i`, and after it a row `K`.
* `Nx.early`: then the tape is a proper prefix of a tape of a chain cone.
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
open Shape (Kd Good Law glue openH Goes)
open Shape.Kd
variable {i j m n p r t y z st a b d : ℕ} {g h : ℕ → Kd} {k : Kd} {T : ℕ → ℕ}

/-- The first `n` rows with the shapes `g` are a tape of a chain cone. -/
structure InC (g : ℕ → Kd) (n : ℕ) : Prop where
  good : Shape.Good g (n+1)
  cone : ∃ i, Reaches (family epsStep i) (Shape.tape g n)

theorem InC.congr (h1 : InC g n) (E : ∀ i ≤ n, h i = g i) : InC h n := by
  refine ⟨Shape.Good.congr h1.good fun i l => E i (by omega),?_⟩
  rw [Shape.tape_old h1.good E]; exact h1.cone
theorem InC.pre (h : InC g n) (two : 2 ≤ m) (l : m ≤ n) : InC g m := by
  refine ⟨h.good.mono (by omega),h.cone.imp fun i w => w.trans (reach_pre ((rootAt epsilon_jump i).1.reached w) ?_ (by simpa using two))⟩
  rw [← Shape.tape_take l]; exact List.take_prefix _ _
theorem InC.step (h1 : InC g n) (e : rawStep (Shape.tape g n) j = some (Shape.tape h m)) (G : Shape.Good h (m+1)) : InC h m :=
  ⟨G,h1.cone.imp fun _ w => w.trans (.call ⟨_,e⟩)⟩
theorem InC.goes (h1 : InC g (n+1)) (n2 : 2 ≤ n) (hd : 3 ≤ (Shape.row g (n+1)).1.headD 0) (H : Goes g n h m) : InC h m :=
  h1.step (Shape.raw_of_goes n2 hd H) H.2.2

/-- One more shape. -/
def ext (g : ℕ → Kd) (n : ℕ) (k : Kd) (i : ℕ) : Kd := if i ≤ n then g i else k
theorem ext_old (l : i ≤ n) : ext g n k i = g i := if_pos l
theorem ext_new : ext g n k (n+1) = k := if_neg (by omega)
/-- A row of shape `k` can follow the first `n` rows. -/
def Nx (g : ℕ → Kd) (n : ℕ) (k : Kd) : Prop := InC (ext g n k) (n+1)

theorem Nx.of (h1 : InC h m) (l : n+1 ≤ m) (one : 1 ≤ n) (E : ∀ i ≤ n, h i = g i) (e : h (n+1) = k) : Nx g n k := by
  refine (h1.pre (by omega) l).congr fun i a => ?_
  rcases Nat.lt_or_ge n i with c|c
  · obtain rfl : i = n+1 := by omega
    rw [ext_new,e]
  · rw [ext_old c,E i c]

/-! ## The transient rows -/

theorem head_three (G : Shape.Good g (n+1+1)) (n2 : 2 ≤ n) (nN : ∀ a, g (n+1) ≠ N a) (nR : g (n+1) ≠ R) : 3 ≤ (Shape.row g (n+1)).1.headD 0 := by
  have L := G (n+1) (by omega) (by omega)
  have key : ∀ t, 3 ≤ t → t < n+1 → Shape.Key g t → 3 ≤ Shape.pt g (Shape.pt g t) := by
    rintro t a b ⟨y,k,_⟩
    obtain ⟨y1,y2,y3,_⟩ := (Shape.law_K k).mp (G t (by omega) (by omega))
    rw [Shape.pt_K k]; exact Shape.nfs_ge G y3 (by omega) (by omega)
  cases e : g (n+1) with
  | B => have := (Shape.law_B e).mp L; omega
  | R => exact absurd e nR
  | N a => exact absurd e (nN a)
  | K b => obtain ⟨b3,bn,nf,_⟩ := (Shape.law_K e).mp L; rw [Shape.row_K e]; exact Shape.nfs_ge G nf (by omega) (by omega)
  | F z => obtain ⟨z3,zn,kz,_⟩ := (Shape.law_F e).mp L; rw [Shape.row_F e]; exact key z z3 zn kz
  | S t z => obtain ⟨t3,tz,zn,kt,_⟩ := (Shape.law_S e).mp L; rw [Shape.row_S e]; exact key t t3 (by omega) kt
  | V =>
    obtain ⟨v1,t,_,v3⟩ := (Shape.law_V e).mp L
    obtain ⟨t3,tz,kt,_⟩ := (Shape.law_F v3).mp (G _ (by omega) (by omega))
    rw [Shape.row_V e,Shape.pt_F v3]; exact key t t3 (by omega) kt

/-- Rule 5 at a row `S t z`: with `g t = K st`, row `st` is copied with the reference `z`, then the rows `st+1, …, t-1`. -/
theorem InC.goS (h1 : InC g (n+1)) (n2 : 2 ≤ n) (e : g (n+1) = S t z) (e1 : g t = K st)
    (hk : (∃ a, g st = N a ∧ k = N z) ∨ ∃ t' a, g st = S t' a ∧ k = S t' z) :
    InC (glue g st (n+1-st) (n+1) k) (n+(t-st)) := by
  have G := h1.good
  obtain ⟨t3,tz,zn,kt,o,T,fr⟩ := (Shape.law_S e).mp (G (n+1) (by omega) (by omega))
  have G' : Shape.Good g (n+1) := G.mono (by omega)
  have pt1 : Shape.pt g t = st := Shape.pt_K e1
  obtain ⟨y,k0,nf⟩ := kt
  obtain rfl : st = y := by rw [e1] at k0; cases k0; rfl
  refine h1.goes n2 (head_three G n2 (by simp [e]) (by simp [e])) (Shape.step_FS_at n2 G' e1 nf o (by omega) t3 zn (by omega) fr (fun u U => T.trans U) (Shape.row_S e)
    (by simp) ?_ ?_ rfl rfl hk ?_ ?_) <;> first | rfl | simp [pt1]
theorem InC.goF (h1 : InC g (n+1)) (n2 : 2 ≤ n) (e : g (n+1) = F z) (e1 : g z = K st)
    (hk : (∃ a, g st = N a ∧ k = N z) ∨ ∃ t' a, g st = S t' a ∧ k = S t' z) :
    InC (glue g st (n+1-st) (n+1) k) (n+(z-st)) := by
  have G := h1.good
  obtain ⟨z3,zn,kz,o⟩ := (Shape.law_F e).mp (G (n+1) (by omega) (by omega))
  have G' : Shape.Good g (n+1) := G.mono (by omega)
  obtain ⟨y,k0,nf⟩ := id kz
  obtain rfl : st = y := by rw [e1] at k0; cases k0; rfl
  have pt1 : Shape.pt g z = st := Shape.pt_K e1
  refine h1.goes n2 (head_three G n2 (by simp [e]) (by simp [e])) (Shape.step_FS_at n2 G' e1 nf o zn z3 zn z3 ⟨by simp [e1],fun b f x => ?_,by simp [e1],
    fun i a b => .inl (o i a b)⟩ (fun u T => T) (Shape.row_F e) (by simp) ?_ ?_ rfl rfl hk ?_ ?_)
  · rw [e1] at f; cases f; exact nf x
  all_goals first | rfl | simp [pt1]
/-- Rule 5 at a row `K b` over a row `N` or `S`. -/
theorem InC.goK (h1 : InC g (n+1)) (n2 : 2 ≤ n) (e : g (n+1) = K b)
    (hk : (∃ a, g b = N a ∧ k = N b) ∨ ∃ t a, g b = S t a ∧ k = S t b) : InC (glue g b (n+1-b) (n+1) k) (n+(n+1-b)) := by
  have hF : ∀ a, g b ≠ F a := by rintro a f; rcases hk with ⟨_,h,_⟩|⟨_,_,h,_⟩ <;> rw [f] at h <;> cases h
  exact h1.goes n2 (head_three h1.good n2 (by simp [e]) (by simp [e])) (Shape.step_K_at n2 h1.good e hF hk)
/-- Rule 5 at a row `K n` over a row `F`. -/
theorem InC.goKF (h1 : InC g (n+1)) (n2 : 2 ≤ n) (e : g (n+1) = K n) (f : g n = F a) :
    InC (fun i => if i < n+1 then g i else if i = n+1 then S a n else V) (n+2) :=
  h1.goes n2 (head_three h1.good n2 (by simp [e]) (by simp [e])) (Shape.step_KF_at n2 h1.good e f)
/-- Rule 5 at a row `V`. -/
theorem InC.goV (h1 : InC g (n+1)) (n2 : 2 ≤ n) (e : g (n+1) = V) (e' : g (n-1) = F t) : InC (glue g t (n+1-t) (n+1) (K n)) (n+(n-1-t)) :=
  h1.goes n2 (head_three h1.good n2 (by simp [e]) (by simp [e])) (Shape.step_V_at n2 h1.good e e')

/-! ## Rule 4 -/

theorem copied_N (G : Shape.Good g (n+1+1)) (n2 : 2 ≤ n) (e : g (n+1) = N a) : copied (Shape.tape g (n+1)) ≠ none := by
  have g1 : g 1 = B := by
    have L := G 1 le_rfl (by omega)
    cases k : g 1 with
    | B => rfl
    | R => have := (Shape.law_R k).mp L; omega
    | N a => have := (Shape.law_N k).mp L; omega
    | K a => have := (Shape.law_K k).mp L; omega
    | F a => have := (Shape.law_F k).mp L; omega
    | S a b => have := (Shape.law_S k).mp L; omega
    | V => have := (Shape.law_V k).mp L; omega
  have r1 : Shape.row g 1 = ([0,1,2],1) := by unfold Shape.row; rw [g1]; rfl
  have a3 := ((Shape.law_N e).mp (G (n+1) (by omega) (by omega))).1
  rw [Shape.tape_succ,Shape.row_N e,copied_concat (by rw [Shape.tape_length]; omega)]
  unfold copiedWith
  rw [if_neg (by simp [fromEnd]),show fromEnd [0,1,2,a,n+1,n+1+1] (3+2) = 1 from rfl,show fromEnd [0,1,2,a,n+1,n+1+1] (3+1) = 2 from rfl,
    ← Shape.row_N e,← Shape.tape_succ,Shape.block_eq le_rfl (by omega)]
  simp only [List.range_one,List.map_cons,List.map_nil,Nat.add_zero,r1,Nat.add_one_sub_one]
  have : ap [0,1,2] [0,1,2,a,n+1,n+1+1] 3 = some [a,n+1,n+1+1] := by
    simp [ap,fromEnd,optMap,apEntry,List.idxOf_cons]
  simp [optMap,this]

theorem InC.goN (h1 : InC g (n+1)) (n2 : 2 ≤ n) (e : g (n+1) = N a) : InC (openH g a n) (n+(n+1-a)) := by
  have cs : Raw.case (Shape.tape g (n+1)) = .limit := by
    rcases Shape.case_of_N n2 e with c|c
    · exact c
    · exfalso
      have k := copied_N h1.good n2 e
      unfold Raw.case kind at c
      rw [if_neg (by rw [Shape.tape_length]; omega),if_neg k] at c
      split at c
      · cases c
      split at c
      · cases c
      · split at c
        · cases c
        · split at c <;> cases c
  obtain ⟨p,q⟩ := Shape.raw_open h1.good e cs
  exact h1.step p q

/-! ## What can follow -/

theorem Nx.at (h1 : Nx g n k) : InC (ext g n k) (n+1) ∧ ext g n k (n+1) = k := ⟨h1,ext_new⟩
theorem Nx.inC (h1 : Nx g n k) (n2 : 2 ≤ n) : InC g n := (h1.pre n2 (by omega)).congr fun i l => (ext_old l).symm

/-- `S t z ↦ S t' z` or `N z`. -/
theorem Nx.next (h1 : Nx g n (S t z)) (n2 : 2 ≤ n) : ∃ st, g t = K st ∧ st < t ∧ t < n+1 ∧
    ((∃ a, g st = N a) ∧ Nx g n (N z) ∨ ∃ t' a, g st = S t' a ∧ t' < t ∧ Nx g n (S t' z)) := by
  obtain ⟨t3,tz,zn,⟨st,e1,nf⟩,_⟩ := (Shape.law_S ext_new).mp (h1.good (n+1) (by omega) (by omega))
  have L := h1.good t (by omega) (by omega)
  obtain ⟨s3,sl,sf,_⟩ := (Shape.law_K e1).mp L
  have e1' := e1
  rw [ext_old (by omega)] at e1
  have es : ext g n (S t z) st = g st := ext_old (by omega)
  refine ⟨st,e1,sl,by omega,?_⟩
  have old : ∀ {k}, ∀ i ≤ n, glue (ext g n (S t z)) st (n+1-st) (n+1) k i = g i := fun {k} i l => by rw [Shape.glue_old (by omega),ext_old l]
  rcases Shape.nfs_cases sf with ⟨a,f⟩|⟨x,f⟩|⟨t',a,f⟩
  · exact .inl ⟨⟨a,es ▸ f⟩,Nx.of (InC.goS h1 n2 ext_new e1' (.inl ⟨a,f,rfl⟩)) (by omega) (by omega) old Shape.glue_at⟩
  · exact absurd f (nf x)
  · refine .inr ⟨t',a,es ▸ f,?_,Nx.of (InC.goS h1 n2 ext_new e1' (.inr ⟨t',a,f,rfl⟩)) (by omega) (by omega) old Shape.glue_at⟩
    have := (Shape.law_S f).mp (h1.good st (by omega) (by omega)); omega

theorem Nx.downS (n2 : 2 ≤ n) : ∀ t, Nx g n (S t z) → Nx g n (N z) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h1
    obtain ⟨st,_,_,_,⟨_,h⟩|⟨t',a,_,l,h⟩⟩ := h1.next n2
    · exact h
    · exact ih t' l h
theorem Nx.downF (n2 : 2 ≤ n) (h1 : Nx g n (F z)) : Nx g n (N z) := by
  obtain ⟨z3,zn,⟨st,e1,nf⟩,_⟩ := (Shape.law_F ext_new).mp (h1.good (n+1) (by omega) (by omega))
  obtain ⟨s3,sl,sf,_⟩ := (Shape.law_K e1).mp (h1.good z (by omega) (by omega))
  have old : ∀ {k}, ∀ i ≤ n, glue (ext g n (F z)) st (n+1-st) (n+1) k i = g i := fun {k} i l => by rw [Shape.glue_old (by omega),ext_old l]
  rcases Shape.nfs_cases sf with ⟨a,f⟩|⟨x,f⟩|⟨t',a,f⟩
  · exact Nx.of (InC.goF h1 n2 ext_new e1 (.inl ⟨a,f,rfl⟩)) (by omega) (by omega) old Shape.glue_at
  · exact absurd f (nf x)
  · exact Nx.downS n2 t' (Nx.of (InC.goF h1 n2 ext_new e1 (.inr ⟨t',a,f,rfl⟩)) (by omega) (by omega) old Shape.glue_at)
/-- `K b ↦ S t b` over a row `S t _`. -/
theorem Nx.upK (n2 : 2 ≤ n) (h1 : Nx g n (K b)) (e : g b = S t a) : Nx g n (S t b) := by
  obtain ⟨b3,bn,_⟩ := (Shape.law_K ext_new).mp (h1.good (n+1) (by omega) (by omega))
  exact Nx.of (InC.goK h1 n2 ext_new (.inr ⟨t,a,by rw [ext_old (by omega)]; exact e,rfl⟩)) (by omega) (by omega)
    (fun i l => by rw [Shape.glue_old (by omega),ext_old l]) Shape.glue_at
/-- **If `N a` can follow, then a second row like row `a` can follow.** -/
theorem Nx.back (n2 : 2 ≤ n) (h1 : Nx g n (N a)) : Nx g n (g a) := by
  obtain ⟨a3,an,_⟩ := (Shape.law_N ext_new).mp (h1.good (n+1) (by omega) (by omega))
  refine Nx.of (InC.goN h1 n2 ext_new) (by omega) (by omega) (fun i l => by rw [openH,if_pos (by omega),ext_old l]) ?_
  rw [openH,if_neg (by omega),show n+1-(n+1-a) = a by omega,ext_old (by omega)]
  have L := h1.good a (by omega) (by omega)
  have ea : ext g n (N a) a = g a := ext_old (by omega)
  cases e : g a with
  | B => rfl
  | R => rfl
  | V => rfl
  | N x => have := (Shape.law_N (ea.trans e)).mp L; rw [Shape.Kd.up,Shape.up_lt (by omega)]
  | K x => have := (Shape.law_K (ea.trans e)).mp L; rw [Shape.Kd.up,Shape.up_lt (by omega)]
  | F x => have := (Shape.law_F (ea.trans e)).mp L; rw [Shape.Kd.up,Shape.up_lt (by omega)]
  | S x y => have := (Shape.law_S (ea.trans e)).mp L; rw [Shape.Kd.up,Shape.up_lt (by omega),Shape.up_lt (by omega)]

/-- The tape is a proper prefix of a tape of a chain cone. -/
theorem Nx.early (n2 : 2 ≤ n) (h1 : Nx g n k) : Early (Shape.tape g n) := by
  obtain ⟨i,w⟩ := h1.cone
  have e : Shape.tape (ext g n k) n = Shape.tape g n := Shape.tape_congr fun i _ l => by
    have a : ∀ j ≤ n, ext g n k j = g j := fun j l => ext_old l
    exact Shape.row_congr ((h1.inC n2).good.mono (by omega)) (fun j c => a j (by omega)) ((h1.inC n2).good i (by omega) (by omega)) (by omega)
  refine ⟨by simpa using n2,i,_,w,?_,fun q => ?_⟩
  · rw [Shape.tape_succ,e]; exact List.prefix_append _ _
  · have := congrArg List.length q; simp at this

/-! ## Heads with labels -/

/-- `T 1 < … < T m ≤ n` are heads: row `T (i+1)` is `K y`, row `y` is `S (T i) _`, and row `y+1`, before `T (i+1)`, is `K y`; row `T 1` is `K` over a row `N`. -/
structure HeadLab (g : ℕ → Kd) (T : ℕ → ℕ) (m n : ℕ) : Prop where
  le : ∀ i, 1 ≤ i → i ≤ m → T i ≤ n
  one : ∃ y a, g (T 1) = K y ∧ g y = N a ∧ y ≤ n
  succ : ∀ i, 1 ≤ i → i < m → ∃ y a, g (T (i+1)) = K y ∧ g y = S (T i) a ∧ g (y+1) = K y ∧ y+1 < T (i+1) ∧ T i < y

theorem HeadLab.congr (H : HeadLab g T m n) (one : 1 ≤ m) (E : ∀ i ≤ n, h i = g i) (l : n ≤ p) : HeadLab h T m p := by
  refine ⟨fun i a b => (H.le i a b).trans l,?_,fun i a b => ?_⟩
  · obtain ⟨y,a,e,f,c⟩ := H.one
    exact ⟨y,a,by rw [E _ (H.le 1 le_rfl one)]; exact e,by rw [E _ c]; exact f,by omega⟩
  · obtain ⟨y,x,e,f,q,l1,l2⟩ := H.succ i a b
    have := H.le (i+1) (by omega) (by omega)
    exact ⟨y,x,by rw [E _ (by omega)]; exact e,by rw [E _ (by omega)]; exact f,by rw [E _ (by omega)]; exact q,l1,l2⟩
theorem HeadLab.lt (H : HeadLab g T m n) (a : 1 ≤ i) (l : i < j) (b : j ≤ m) : T i < T j := by
  induction j, l using Nat.le_induction with
  | base => obtain ⟨y,x,_,_,_,l1,l2⟩ := H.succ i a (by omega); have l3 : y+1 < T i.succ := l1; omega
  | succ j l ih => obtain ⟨y,x,_,_,_,l1,l2⟩ := H.succ j (by omega) (by omega); have := ih (by omega); omega

/-- One label down, and a row `K` can follow. -/
theorem Nx.lower1 (H : HeadLab g T m n) (n2 : 2 ≤ n) (a : 1 ≤ i) (b : i < m) (h1 : Nx g n (S (T (i+1)) z)) :
    Nx g n (S (T i) z) ∧ Nx (ext g n (S (T i) z)) (n+1) (K (n+1)) := by
  obtain ⟨y,x,e,f,q,l1,l2⟩ := H.succ i a b
  have tn := H.le (i+1) (by omega) (by omega)
  have y3 := ((Shape.law_K (g:=ext g n (S (T (i+1)) z)) (b:=y) (by rw [ext_old tn]; exact e)).mp (h1.good (T (i+1)) (by omega) (by omega))).1
  have C := InC.goS h1 n2 ext_new (st:=y) (by rw [ext_old tn]; exact e) (.inr ⟨T i,x,by rw [ext_old (by omega)]; exact f,rfl⟩)
  have old : ∀ i' ≤ n, glue (ext g n (S (T (i+1)) z)) y (n+1-y) (n+1) (S (T i) z) i' = g i' := fun i l => by rw [Shape.glue_old (by omega),ext_old l]
  refine ⟨Nx.of C (by omega) (by omega) old Shape.glue_at,Nx.of C (by omega) (by omega) (fun j l => ?_) ?_⟩
  · rcases Nat.lt_or_ge n j with c|c
    · obtain rfl : j = n+1 := by omega
      rw [Shape.glue_at,ext_new]
    · rw [old j c,ext_old c]
  · rw [show n+1+1 = (y+1)+(n+1-y) by omega,Shape.glue_new (by omega) (by omega),ext_old (by omega),q,Shape.Kd.up,Shape.up_ge le_rfl]
    congr 1; omega

/-- **Any smaller label, and a row `K` can follow.** -/
theorem Nx.lower (H : HeadLab g T m n) (n2 : 2 ≤ n) (a : 1 ≤ j) (l : j < i) (b : i ≤ m) (h1 : Nx g n (S (T i) z)) :
    Nx g n (S (T j) z) ∧ Nx (ext g n (S (T j) z)) (n+1) (K (n+1)) := by
  obtain ⟨d,rfl⟩ : ∃ d, i = j+d+1 := ⟨i-j-1,by omega⟩
  induction d with
  | zero => exact h1.lower1 H n2 a (by omega)
  | succ d ih => exact ih (by omega) (by omega) (h1.lower1 H n2 (by omega) (by omega)).1
theorem Nx.lower_le (H : HeadLab g T m n) (n2 : 2 ≤ n) (a : 1 ≤ j) (l : j ≤ i) (b : i ≤ m) (h1 : Nx g n (S (T i) z)) : Nx g n (S (T j) z) := by
  rcases l.eq_or_lt with rfl|l
  · exact h1
  · exact (h1.lower H n2 a l b).1
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nx.lower
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nx.back
