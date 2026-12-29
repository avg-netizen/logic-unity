import LogicUnity.CrossRepo.CodexOriginsTransfer

/-!
# The five remaining seed minima from one finite table

Every projection through place six or later is determined solely by
its completed rows, each a four-column lookup. The incomplete last
link at place nine is automatic even for an arbitrary starting chart.

At any cap large enough to allow one whole chart, a bounded scan
computes all five independent coordinate minima. A least chart exists
exactly when those minima fit together in that same table.
-/
namespace LogicUnity.CrossRepo.CodexSeedTail

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open RoadMixedSeedCriterion
open AppDyadicCritical (Leveled)
open BOPath.Above PointerCover.Stack Mixed.Parse
open RawFrozenSuffixCopy CodexOrigins
open CodexMinimaTransfer (pass_transport pass_raise)
local notation "seed" => BOGainLimit.gainLimit
variable {a b c d e t u v w x y z i j k m n r s p q N : ℕ}
variable {xs ys : List ℕ}
set_option maxHeartbeats 600000



theorem quad_price (ab : a < b) (bc : b < c) (cd : c < d) (dp : d ≤ p) :
    Pass [a,b,c,d] 1 ↔ price p a b c b c ≤ d := by
  rw [←price_iff ab bc bc cd cd dp,←quad_row ab]
  exact ⟨fun g => g.level (by omega),fun q => QuadAt.quad q (by omega)⟩

theorem stride_link (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (en : e < N) :
    Pass [a,b,c,d,e] 2 ↔ LinkRow a b c c d e N := by
  unfold Pass
  rw [or_iff_right (by simp),witness_at (N:=N) (by simp;omega)]
  constructor
  · rintro ⟨f,⟨_,z⟩,h⟩
    exact ⟨f,z,h 0 (by simp),h 1 (by simp),h 2 (by simp)⟩
  rintro ⟨f,z,h₀,h₁,h₂⟩
  refine ⟨f,⟨by simp,z⟩,?_⟩
  intro i k
  simp only [List.length_cons,List.length_nil] at k
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂

theorem last_price (ab : a < b) (bc : b < c) (cs : c < s) (su : s < u)
    (uq : u < q) (qp : q ≤ p) :
    Pass [a,b,c,s,u,q] 3 ↔ price p a b c s u ≤ q := by
  rw [← price_iff ab bc su uq (by omega) qp]
  unfold Pass
  rw [or_iff_right (by simp),witness_at (N:=p+1) (by simp;omega)]
  constructor
  · rintro ⟨f,⟨_,z⟩,h⟩
    exact ⟨f,z,h 0 (by simp),h 1 (by simp),h 2 (by simp)⟩
  rintro ⟨f,z,h₀,h₁,h₂⟩
  refine ⟨f,⟨by simp,z⟩,?_⟩
  intro i k
  simp only [List.length_cons,List.length_nil] at k
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂

theorem two_images (de : d < e) (et : e < t) (ts : t < s) (h : Quad d e t s) :
    Pass [d,e,t,s] 2 := by
  obtain ⟨g,c,g₀,g₁,g₂⟩ := h.level (show s < s+1 by omega)
  obtain ⟨W,p⟩ := exact_composite (s+1) g g
  have p₀ : actN (s+1) W d = t := by rw [p _ (by omega),g₀,g₁]
  have p₁ : actN (s+1) W e = s := by rw [p _ (by omega),g₁,g₂]
  have low : ∀ i < d, actN (s+1) W i = i := fun i l => by
    have f : actN (s+1) g i = i := actN_fix (by omega)
    rw [p _ (by omega),f,f]
  have sg : sigN (s+1) W = d := by
    have k : sigN (s+1) W ≤ d := by
      by_contra q
      have := actN_fix (N:=s+1) (a:=W) (k:=d) (by omega)
      omega
    have m := actN_moves (N:=s+1) (a:=W) (by omega)
    by_contra q
    have := low _ (by omega : sigN (s+1) W < d)
    omega
  refine .inr ((witness_at (N:=s+1) (by simp; omega) _).mpr ⟨W,⟨by simp,sg⟩,?_⟩)
  intro i l
  simp only [List.length_cons,List.length_nil] at l
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact p₀
  · exact p₁

theorem move_two {f : LTerm} (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e)
    (en : e < N) (ts : t < s) (sn : s < N) (lo : c < sigN N f)
    (m : actN N f d=t) (k : actN N f e=s) (g : Pass [a,b,c,d,e] 3) :
    Pass [a,b,c,t,s] 3 := by
  have h₀ : actN N f a=a := actN_fix (by omega)
  have h₁ : actN N f b=b := actN_fix (by omega)
  have h₂ : actN N f c=c := actN_fix (by omega)
  have r := pass_transport (N:=N) (f:=f) g (by simp;omega) (by simp [h₀,h₁,h₂,m,k];omega)
  simpa only [List.map_cons,List.map_nil,h₀,h₁,h₂,m,k] using r

theorem last_partial (g : Project seed [a,b,c,d,e,t,s,r]) (Q : Quad t s r u) :
    Pass [a,b,c,s,u] 3 := by
  have o := g.sorted
  simp at o
  have ru := (quad_mono Q (by omega)).2
  have J : Pass [a,b,c,d,e,t] 3 := g.rows ([0,1,2,3,4,5],3) (by decide)
  have D : Pass [a,b,c,d,e] 3 := J.restrict ⟨[t],rfl⟩
  have B : Quad d e t s := (quad_row (by omega)).mpr (g.rows ([3,4,5,6],1) (by decide))
  obtain ⟨f,f₀,fd,fe,ft⟩ := B.level (by omega : s < u+1)
  obtain ⟨h,h₀,ht,hs,_⟩ := Q.level (Nat.lt_succ_self u)
  have E := move_two (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) fd fe D
  have T := move_two (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) fe ft E
  have S := move_two (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) ht hs T
  exact pass_raise (xs:=[a,b,c,s]) S (by simp;omega) ru.le


theorem seven (sp : s ≤ p) :
    Project seed [a,b,c,d,e,t,s] ↔
      Project seed [a,b,c,d,e,t] ∧ t<s ∧ price p d e t e t ≤ s := by
  constructor
  · intro g
    have o := g.sorted
    simp at o
    exact ⟨g.restrict ⟨[s],rfl⟩,by omega,(quad_price (by omega) (by omega) (by omega) sp).mp
      (g.rows ([3,4,5,6],1) (by decide))⟩
  rintro ⟨g,ts,L⟩
  have o := g.sorted
  simp at o
  have Q : Pass [d,e,t,s] 1 := (quad_price (by omega) (by omega) ts sp).mpr L
  refine ⟨g.valid,by rw [gain_rows];simp,by simp;omega,?_⟩
  intro R m
  have old := g.rows R m
  rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact old
  · exact old
  · exact old
  · exact old
  · exact Q
  · change Pass [d,e,t,s] 2
    exact two_images (by omega) (by omega) ts ((quad_row (by omega)).mpr Q)
  · exact Pass.short (k:=1) (xs:=[t,s]) (by simp;omega) (by simp) (by decide)
  · exact Pass.short (k:=3) (xs:=[a,b,c,s]) (by simp;omega) (by simp) (by decide)

theorem eight (rp : r ≤ p) :
    Project seed [a,b,c,d,e,t,s,r] ↔
      Project seed [a,b,c,d,e,t,s] ∧ s<r ∧ price p d e t t s ≤ r := by
  constructor
  · intro g
    have o := g.sorted
    simp at o
    refine ⟨g.restrict ⟨[r],rfl⟩,by omega,?_⟩
    rw [←price_iff (by omega) (by omega) (by omega) (by omega) (by omega) rp,
      ←stride_link (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact g.rows ([3,4,5,6,7],2) (by decide)
  rintro ⟨g,sr,L⟩
  have o := g.sorted
  simp at o
  have A : LinkRow d e t t s r (p+1) :=
    (price_iff (by omega) (by omega) (by omega) sr (by omega) rp).mpr L
  have Q : Quad d e t s := (quad_row (by omega)).mpr (g.rows ([3,4,5,6],1) (by decide))
  refine ⟨g.valid,by rw [gain_rows];simp,by simp;omega,?_⟩
  intro R m
  have old := g.rows R m
  rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact old
  · exact old
  · exact old
  · exact old
  · exact old
  · change Pass [d,e,t,s,r] 2
    exact (stride_link (by omega) (by omega) (by omega) sr (by omega)).mpr A
  · change Pass [t,s,r] 1
    obtain ⟨f,_,fd,fe,ft⟩ := A
    obtain ⟨j,h,jd,je,_⟩ := Q.level (by omega : s < p+1)
    refine .inr ((triple_iff (N:=p+1) (by omega) (by omega) (by omega)).mpr
      ⟨.dot f j,by rw [sigN_app,h,fd],?_,?_⟩)
    · have i := actN_app (p+1) f j d; rwa [fd,jd,fe] at i
    · have i := actN_app (p+1) f j e; rwa [fe,je,ft] at i
  · exact old

theorem nine (up : u ≤ p) :
    Project seed [a,b,c,d,e,t,s,r,u] ↔
      Project seed [a,b,c,d,e,t,s,r] ∧ r<u ∧ price p t s r s r ≤ u := by
  constructor
  · intro g
    have o := g.sorted
    simp at o
    exact ⟨g.restrict ⟨[u],rfl⟩,by omega,(quad_price (by omega) (by omega) (by omega) up).mp
      (g.rows ([5,6,7,8],1) (by decide))⟩
  rintro ⟨g,ru,L⟩
  have o := g.sorted
  simp at o
  have Q : Pass [t,s,r,u] 1 := (quad_price (by omega) (by omega) ru up).mpr L
  refine ⟨g.valid,by rw [gain_rows];simp,by simp;omega,?_⟩
  intro R m
  have old := g.rows R m
  rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact old
  · exact old
  · exact old
  · exact old
  · exact old
  · exact old
  · exact Q
  · change Pass [a,b,c,s,u] 3
    exact last_partial g ((quad_row (by omega)).mpr Q)

theorem ten (qp : q ≤ p) :
    Project seed [a,b,c,d,e,t,s,r,u,q] ↔
      Project seed [a,b,c,d,e,t,s,r,u] ∧ u<q ∧ price p a b c s u ≤ q := by
  constructor
  · intro g
    have o := g.sorted
    simp at o
    exact ⟨g.restrict ⟨[q],rfl⟩,by omega,
      (last_price (by omega) (by omega) (by omega) (by omega) (by omega) qp).mp
      (g.rows ([0,1,2,6,8,9],3) (by decide))⟩
  rintro ⟨g,uq,L⟩
  have o := g.sorted
  simp at o
  refine ⟨g.valid,by rw [gain_rows];simp,by simp;omega,?_⟩
  intro R m
  have old := g.rows R m
  rcases mem_rows m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact old
  · exact old
  · exact old
  · exact old
  · exact old
  · exact old
  · exact old
  · change Pass [a,b,c,s,u,q] 3
    exact (last_price (by omega) (by omega) (by omega) (by omega) uq qp).mpr L

#print axioms seven
#print axioms eight
#print axioms nine
#print axioms ten


/-! ### One bounded table -/

def front (p a b c d e t : ℕ) : Bool :=
  decide (a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<t ∧
    price p a b c b c ≤ d ∧ price p a b c c d ≤ e ∧ price p a b c d e ≤ t)

theorem front_iff (tp : t ≤ p) : front p a b c d e t = true ↔ Project seed [a,b,c,d,e,t] := by
  rw [front,decide_eq_true_eq]
  constructor
  · rintro ⟨ab,bc,cd,de,et,R⟩
    exact (three_prices ab bc cd de et tp).mpr R
  intro g
  have o := g.sorted
  simp at o
  exact ⟨by omega,by omega,by omega,by omega,by omega,
    (three_prices (by omega) (by omega) (by omega) (by omega) (by omega) tp).mp g⟩

def row7 (p a b c d e t s : ℕ) : Bool :=
  front p a b c d e t && decide (t<s ∧ price p d e t e t ≤ s)

theorem row7_iff (sp : s ≤ p) : row7 p a b c d e t s = true ↔
    Project seed [a,b,c,d,e,t,s] := by
  rw [row7,Bool.and_eq_true,decide_eq_true_eq,seven sp]
  constructor
  · rintro ⟨f,l,bound⟩
    exact ⟨(front_iff (l.le.trans sp)).mp f,l,bound⟩
  rintro ⟨g,l,bound⟩
  exact ⟨(front_iff (l.le.trans sp)).mpr g,l,bound⟩

def row8 (p a b c d e t s r : ℕ) : Bool :=
  row7 p a b c d e t s && decide (s<r ∧ price p d e t t s ≤ r)

theorem row8_iff (rp : r ≤ p) : row8 p a b c d e t s r = true ↔
    Project seed [a,b,c,d,e,t,s,r] := by
  rw [row8,Bool.and_eq_true,decide_eq_true_eq,eight rp]
  constructor
  · rintro ⟨f,l,bound⟩
    exact ⟨(row7_iff (l.le.trans rp)).mp f,l,bound⟩
  rintro ⟨g,l,bound⟩
  exact ⟨(row7_iff (l.le.trans rp)).mpr g,l,bound⟩

def row9 (p a b c d e t s r u : ℕ) : Bool :=
  row8 p a b c d e t s r && decide (r<u ∧ price p t s r s r ≤ u)

theorem row9_iff (up : u ≤ p) : row9 p a b c d e t s r u = true ↔
    Project seed [a,b,c,d,e,t,s,r,u] := by
  rw [row9,Bool.and_eq_true,decide_eq_true_eq,nine up]
  constructor
  · rintro ⟨f,l,bound⟩
    exact ⟨(row8_iff (l.le.trans up)).mp f,l,bound⟩
  rintro ⟨g,l,bound⟩
  exact ⟨(row8_iff (l.le.trans up)).mpr g,l,bound⟩

def row10 (p a b c d e t s r u q : ℕ) : Bool :=
  row9 p a b c d e t s r u && decide (u<q ∧ price p a b c s u ≤ q)

theorem row10_iff (qp : q ≤ p) : row10 p a b c d e t s r u q = true ↔
    Project seed [a,b,c,d,e,t,s,r,u,q] := by
  rw [row10,Bool.and_eq_true,decide_eq_true_eq,ten qp]
  constructor
  · rintro ⟨f,l,bound⟩
    exact ⟨(row9_iff (l.le.trans qp)).mp f,l,bound⟩
  rintro ⟨g,l,bound⟩
  exact ⟨(row9_iff (l.le.trans qp)).mpr g,l,bound⟩

def accepts (p : ℕ) : List ℕ → Bool
  | [a,b,c,d,e,t] => front p a b c d e t
  | [a,b,c,d,e,t,s] => row7 p a b c d e t s
  | [a,b,c,d,e,t,s,r] => row8 p a b c d e t s r
  | [a,b,c,d,e,t,s,r,u] => row9 p a b c d e t s r u
  | [a,b,c,d,e,t,s,r,u,q] => row10 p a b c d e t s r u q
  | _ => false

theorem accepts_iff (l : 6 ≤ xs.length) (u : xs.length ≤ 10)
    (bnd : ∀ i∈xs, i≤p) : accepts p xs = true ↔ Project seed xs := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t,_|⟨s,_|⟨r,_|⟨u',_|⟨q,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at l u <;> try omega
  · exact front_iff (bnd _ (by simp))
  · exact row7_iff (bnd _ (by simp))
  · exact row8_iff (bnd _ (by simp))
  · exact row9_iff (bnd _ (by simp))
  · exact row10_iff (bnd _ (by simp))

#print axioms accepts_iff


/-! ### One quote per prefix, with no search over the next entry -/

def quoteAt (p : ℕ) : List ℕ → ℕ
  | [a,b,c,d,e] => max (e+1) (price p a b c d e)
  | [_,_,_,d,e,t] => max (t+1) (price p d e t e t)
  | [_,_,_,d,e,t,s] => max (s+1) (price p d e t t s)
  | [_,_,_,_,_,t,s,r] => max (r+1) (price p t s r s r)
  | [a,b,c,_,_,_,s,_,u] => max (u+1) (price p a b c s u)
  | _ => p+1

theorem quote_min (l : 5 ≤ xs.length) (u : xs.length ≤ 9)
    (g : accepts p (xs++[t]) = true) :
    quoteAt p xs ≤ t ∧ accepts p (xs++[quoteAt p xs]) = true := by
  rcases xs with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨t',_|⟨s,_|⟨r,_|⟨u',_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at l u <;> try omega
  · simp only [List.cons_append,List.nil_append,accepts,front,decide_eq_true_eq,quoteAt] at g ⊢
    omega
  · simp only [List.cons_append,List.nil_append,accepts,row7,Bool.and_eq_true,decide_eq_true_eq,quoteAt] at g ⊢
    exact ⟨max_le g.2.1 g.2.2,g.1,Nat.lt_of_succ_le (le_max_left _ _),le_max_right _ _⟩
  · simp only [List.cons_append,List.nil_append,accepts,row8,Bool.and_eq_true,decide_eq_true_eq,quoteAt] at g ⊢
    exact ⟨max_le g.2.1 g.2.2,g.1,Nat.lt_of_succ_le (le_max_left _ _),le_max_right _ _⟩
  · simp only [List.cons_append,List.nil_append,accepts,row9,Bool.and_eq_true,decide_eq_true_eq,quoteAt] at g ⊢
    exact ⟨max_le g.2.1 g.2.2,g.1,Nat.lt_of_succ_le (le_max_left _ _),le_max_right _ _⟩
  · simp only [List.cons_append,List.nil_append,accepts,row10,Bool.and_eq_true,decide_eq_true_eq,quoteAt] at g ⊢
    exact ⟨max_le g.2.1 g.2.2,g.1,Nat.lt_of_succ_le (le_max_left _ _),le_max_right _ _⟩

def offers (p k : ℕ) : List (List ℕ) :=
  (List.sublistsLen k (List.range (p+1))).filter (fun xs =>
    decide (quoteAt p xs ≤ p) && accepts p (xs++[quoteAt p xs]))

def minimumPrice (p k : ℕ) : ℕ :=
  if h : offers p k ≠ [] then quoteAt p ((offers p k).minOn (quoteAt p) h) else p+1

theorem at_offer (l : 5 ≤ k) (u : k ≤ 9) (m : xs ∈ offers p k) :
    quoteAt p xs ≤ p ∧ Project seed (xs ++ [quoteAt p xs]) ∧ xs.length=k := by
  simp only [offers,List.mem_filter,List.mem_sublistsLen,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨⟨sub,len⟩,le,ok⟩ := m
  have h : ∀ i∈xs++[quoteAt p xs], i≤p := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact Nat.le_of_lt_succ (List.mem_range.mp (sub.subset hi))
    obtain rfl := List.mem_singleton.mp hi
    exact le
  exact ⟨le,(accepts_iff (by simp;omega) (by simp;omega) h).mp ok,len⟩

theorem offer_below (l : 5 ≤ k) (u : k ≤ 9) (g : Project seed (xs++[t]))
    (len : xs.length=k) (tp : t ≤ p) :
    xs ∈ offers p k ∧ quoteAt p xs ≤ t := by
  have o := List.pairwise_append.mp g.sorted
  have bnd : ∀ i ∈ xs, i≤p := fun i hi => (o.2.2 i hi t (by simp)).le.trans tp
  have all : ∀ i∈xs++[t], i≤p := by
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact bnd _ h
    obtain rfl := List.mem_singleton.mp h
    exact tp
  have sub : xs ⊆ List.range (p+1) := fun i hi => List.mem_range.mpr (Nat.lt_succ_of_le (bnd i hi))
  have h := (accepts_iff (by simp;omega) (by simp;omega) all).mpr g
  obtain ⟨le,ok⟩ := quote_min (by omega) (by omega) h
  simp only [offers,List.mem_filter,List.mem_sublistsLen,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨List.sublist_of_subperm_of_pairwise (o.1.nodup.subperm sub)
    o.1 List.pairwise_lt_range,len⟩,le.trans tp,ok⟩,le⟩

theorem quote_read (xs : List ℕ) (t : ℕ) :
    read (xs++[t]) xs.length = t := by
  rw [read_pos (by simp),List.getElem_append_right (by omega)]
  simp

theorem best_offer (e : pool seed p ≠ []) (l : 5 ≤ k) (u : k ≤ 9) :
    ∃ xs ∈ offers p k, quoteAt p xs ≤ low seed p k := by
  have hi : k < List.length seed + 2 := by change k < 10;omega
  obtain ⟨q,len,v⟩ := best_at e hi
  unfold low at v ⊢
  generalize best seed p k = ys at q len v ⊢
  have ne : ys ≠ [] := by intro h; simp [h] at len
  obtain ⟨xs,t,rfl⟩ : ∃ xs t, ys = xs++[t] :=
    ⟨ys.dropLast,ys.getLast ne,(List.dropLast_append_getLast ne).symm⟩
  have size : xs.length=k := by simp at len;exact len
  rw [←size,quote_read] at v
  have a := offer_below l u q size v
  exact ⟨xs,a.1,by rw [←size,quote_read];exact a.2⟩

theorem price_exact (e : pool seed p ≠ []) (l : 5 ≤ k) (u : k ≤ 9) :
    minimumPrice p k = low seed p k := by
  obtain ⟨xs,m,z⟩ := best_offer e l u
  have ne := List.ne_nil_of_mem m
  rw [minimumPrice,dif_pos ne]
  refine le_antisymm ((List.apply_minOn_le_of_mem (f:=quoteAt p) m).trans z) ?_
  have mb : (offers p k).minOn (quoteAt p) ne ∈ offers p k := List.minOn_mem
  obtain ⟨_,q,len⟩ := at_offer l u mb
  have f := lower (i:=k) e q (by simp;omega)
  let ys := (offers p k).minOn (quoteAt p) ne
  have eq : read (ys ++ [quoteAt p ys]) k = quoteAt p ys :=
    (congrArg (read (ys ++ [quoteAt p ys])) len.symm).trans (quote_read _ _)
  exact f.trans_eq eq

#print axioms price_exact


/-! ### Assemble the independent minima and decide their joint occurrence -/

def proposed (p : ℕ) : List ℕ :=
  [0,1,2,4,256,minimumPrice p 5,minimumPrice p 6,minimumPrice p 7,
    minimumPrice p 8,minimumPrice p 9]

def joint (p : ℕ) : Bool := accepts p (proposed p)

theorem first_five (H : Leveled) (e : pool seed p ≠ []) (h : i < 5) :
    low seed p i = read [0,1,2,4,256] i := by
  obtain ⟨v,w,x,y,z,G⟩ := greedy_exists H
  have h₁ : i < List.length seed + 2 := by change i < 10;omega
  obtain ⟨xs,A,R⟩ := attained H e h₁
  refine le_antisymm ?_ ((stem_below A i h).trans_eq R)
  have Q := G.admitted
  have P : [0,1,2,4,256] <+: [0,1,2,4,256,v,w,x,y,z] := ⟨_,rfl⟩
  rw [read_prefix P (by simpa using h)]
  exact lower e ((finished Q.length).mpr Q) (by change i < 10;omega)

theorem assembled (H : Leveled) (e : pool seed p ≠ []) :
    proposed p = envelope seed p := by
  rw [envelope,show List.range (List.length seed+2) = [0,1,2,3,4,5,6,7,8,9] by decide]
  simp only [List.map_cons,List.map_nil,proposed,price_exact e (by decide : 5 ≤ 5) (by decide : 5 ≤ 9),
    price_exact e (by decide : 5 ≤ 6) (by decide : 6 ≤ 9),
    price_exact e (by decide : 5 ≤ 7) (by decide : 7 ≤ 9),
    price_exact e (by decide : 5 ≤ 8) (by decide : 8 ≤ 9),
    price_exact e (by decide : 5 ≤ 9) (by decide : 9 ≤ 9),
    first_five H e (by decide : 0 < 5),first_five H e (by decide : 1 < 5),
    first_five H e (by decide : 2 < 5),first_five H e (by decide : 3 < 5),
    first_five H e (by decide : 4 < 5)]
  rfl

theorem joint_iff (H : Leveled) (e : pool seed p ≠ []) :
    joint p = true ↔ ∃ ys, Least seed ys := by
  have len : (envelope seed p).length = 10 := envelope_length seed p
  have bnd : ∀ i ∈ envelope seed p, i ≤ p := by
    intro i m
    obtain ⟨j,h,rfl⟩ := List.mem_iff_getElem.mp m
    have u : j < List.length seed+2 := h.trans_eq (envelope_length seed p)
    rw [←read_pos h,read_envelope u]
    exact (best_at e u).2.2
  rw [joint,assembled H e,accepts_iff (by omega) (by omega) bnd,
    finished (envelope_length seed p),← simultaneous_iff H e,simultaneous,RealizeTapeRecognition.check_iff]

theorem least_output (H : Leveled) (e : pool seed p ≠ []) (h : joint p = true) :
    Least seed (proposed p) := by
  obtain ⟨xs,L⟩ := (joint_iff H e).mp h
  rwa [assembled H e,← least_eq H e L]

open BOPath.Above.Product
variable {T : ℕ → Pat} {F : K → K} {M : Mixed}

theorem all_minima (H : Leveled) (e : pool seed p ≠ []) (g : Jumps T F) (ok : M.legal)
    (l : 5 ≤ i) (u : i ≤ 9) :
    IsLeast {t | ∃ ys, Admitted (M.tape T) ys ∧ read ys i=t} (minimumPrice p i) := by
  rw [price_exact e l u]
  have hi : i < List.length seed + 2 := by change i < 10;omega
  obtain ⟨⟨xs,A,rfl'⟩,L⟩ := minimum_at H e hi
  obtain ⟨ys,B,P⟩ := CodexMinimaTransfer.seed_extension H g ok A
  refine ⟨⟨ys,B,(read_prefix P (hi.trans_eq A.length.symm)).symm.trans rfl'⟩,?_⟩
  rintro _ ⟨zs,Z,rfl⟩
  have R := CodexMinimaTransfer.restrict_seed Z
  exact L ⟨_,R,read_prefix (List.take_prefix 10 zs) (hi.trans_eq R.length.symm)⟩

theorem positive_iff (H : Leveled) (e : pool seed p ≠ []) (g : Jumps T F) :
    joint p = true ↔ ∃ M : Mixed, M.legal ∧ ∃ ys, Least (M.tape T) ys := by
  obtain ⟨v,w,x,y,z,G⟩ := greedy_exists H
  rw [joint_iff H e,seed_criterion G,CodexMinimaTransfer.some_mixed_iff H g G]

theorem exact_mixed (H : Leveled) (e : pool seed p ≠ []) (g : Jumps epsStep F) :
    MainBench.MixedLeast ↔ joint p = true ∧ CodexMinimaTransfer.NoMoveDrop := by
  rw [CodexMinimaTransfer.mixed_least_iff g,joint_iff H e]
  constructor
  · intro h
    obtain ⟨v,w,x,y,z,G⟩ := greedy_exists H
    obtain ⟨k,L⟩ := h H _ _ _ _ _ G
    exact ⟨(seed_criterion G).mpr k,L⟩
  rintro ⟨L,N⟩ _ _ _ _ _ _ G
  exact ⟨(seed_criterion G).mp L,N⟩

#print axioms assembled
#print axioms joint_iff
#print axioms least_output
#print axioms all_minima
#print axioms positive_iff
#print axioms exact_mixed

/-- No external cap certificate is required. A single nonempty last
offer suffices, since a full projection is an actual admitted chart. -/
theorem ready_iff : offers p 9 ≠ [] ↔ pool seed p ≠ [] := by
  constructor
  · intro h
    obtain ⟨xs,m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨le,A,L⟩ := at_offer (by decide) (by decide) m
    have len : (xs++[quoteAt p xs]).length = List.length seed+2 := by
      change _ = 10
      simp [L]
    have g := (finished len).mp A
    refine List.ne_nil_of_mem (pool_iff.mpr ⟨g,?_⟩)
    rw [←read_last g]
    have eq : List.length seed+1 = xs.length := L.symm
    rw [eq,quote_read]
    exact le
  intro h
  obtain ⟨_,m,_⟩ := best_offer h (by decide : 5 ≤ 9) le_rfl
  exact List.ne_nil_of_mem m

def verdict (p : ℕ) : Option Bool :=
  if offers p 9 = [] then none else some (joint p)

theorem verdict_iff (H : Leveled) (g : Jumps T F) (b : Bool) :
    verdict p = some b ↔ pool seed p ≠ [] ∧
      (b = true ↔ ∃ M : Mixed, M.legal ∧ ∃ ys, Least (M.tape T) ys) := by
  rw [verdict]
  split
  · rename_i h
    have n : ¬ pool seed p ≠ [] := fun a => (ready_iff.mpr a) h
    simp [n]
  rename_i h
  have e := ready_iff.mp h
  rw [←positive_iff H e g]
  rw [Option.some.injEq,and_iff_right e]
  cases b <;> cases joint p <;> simp

#print axioms ready_iff
#print axioms verdict_iff


/-! ### A cap only on the selected place -/

theorem offered_seed (H : Leveled) (l : 5 ≤ k) (u : k ≤ 9)
    (m : xs ∈ offers p k) :
    ∃ ys, Admitted seed ys ∧ read ys k = quoteAt p xs := by
  obtain ⟨_,P,len⟩ := at_offer l u m
  obtain ⟨ys,A,R⟩ := P.extend H
  rw [← len]
  exact ⟨ys,A,(read_prefix R (by simp)).symm.trans (quote_read _ _)⟩

theorem from_seed (l : 5 ≤ k) (u : k ≤ 9)
    (A : Admitted seed ys) (b : read ys k ≤ p) :
    ys.take k ∈ offers p k ∧ quoteAt p (ys.take k) ≤ read ys k := by
  have len : ys.length = 10 := A.length
  have hit : k < ys.length := by omega
  have P := ((finished A.length).mpr A).restrict (List.take_prefix (k+1) ys)
  rw [List.take_succ_eq_append_getElem hit,← read_pos hit] at P
  exact offer_below l u P (by rw [List.length_take];omega) b

theorem mixed_cap (H : Leveled) (g : Jumps T F) (ok : M.legal)
    (l : 5 ≤ k) (u : k ≤ 9) : offers p k ≠ [] ↔
      ∃ ys, Admitted (M.tape T) ys ∧ read ys k ≤ p := by
  have n : k < List.length seed + 2 := by change k < 10; omega
  constructor
  · intro h
    obtain ⟨xs,m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨xs',A,R⟩ := offered_seed H l u m
    obtain ⟨ys,B,P⟩ := CodexMinimaTransfer.seed_extension H g ok A
    refine ⟨ys,B,?_⟩
    rw [←read_prefix P (n.trans_eq A.length.symm),R]
    exact (at_offer l u m).1
  rintro ⟨ys,A,b⟩
  have P := CodexMinimaTransfer.restrict_seed A
  rw [←read_prefix (List.take_prefix 10 ys) (n.trans_eq P.length.symm)] at b
  exact List.ne_nil_of_mem (from_seed l u P b).1

/-- Only one feasible prefix through place k+1 is needed to know
its exact universal minimum. Later places may exceed p arbitrarily. -/
theorem local_minimum (H : Leveled) (g : Jumps T F) (ok : M.legal)
    (l : 5 ≤ k) (u : k ≤ 9) (e : offers p k ≠ []) :
    IsLeast {t | ∃ ys, Admitted (M.tape T) ys ∧ read ys k=t} (minimumPrice p k) := by
  have n : k < List.length seed + 2 := by change k < 10; omega
  rw [minimumPrice,dif_pos e]
  have m : (offers p k).minOn (quoteAt p) e ∈ offers p k := List.minOn_mem
  obtain ⟨xs,A,R⟩ := offered_seed H l u m
  obtain ⟨ys,B,P⟩ := CodexMinimaTransfer.seed_extension H g ok A
  refine ⟨⟨ys,B,(read_prefix P (n.trans_eq A.length.symm)).symm.trans R⟩,?_⟩
  rintro _ ⟨zs,Z,rfl⟩
  have V := CodexMinimaTransfer.restrict_seed Z
  rw [←read_prefix (List.take_prefix 10 zs) (n.trans_eq V.length.symm)]
  rcases le_total (read (zs.take 10) k) p with b|b
  · obtain ⟨h,q⟩ := from_seed l u V b
    exact (List.apply_minOn_le_of_mem (f:=quoteAt p) h).trans q
  exact (at_offer l u m).1.trans b

/-- At the five greedy values it is enough to look strictly below
each in turn, ignoring the cost of all later coordinates. -/
theorem five_cuts (H : Leveled) (G : Greedy v w x y z) :
    (∃ ys, Least seed ys) ↔
      ∀ k, 5 ≤ k → k ≤ 9 → offers (read [0,1,2,4,256,v,w,x,y,z] k - 1) k = [] := by
  rw [least_iff_all G.first]
  constructor
  · intro L k l u
    by_contra n
    obtain ⟨xs,m⟩ := List.exists_mem_of_ne_nil _ n
    obtain ⟨ys,A,R⟩ := offered_seed H l u m
    have cut := R.trans_le (at_offer l u m).1
    have low := L k (by simp;omega) _ A
    have o := G.admitted.sorted
    simp at o
    have pos : 0 < read [0,1,2,4,256,v,w,x,y,z] k := by
      rcases show k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 by omega with rfl|rfl|rfl|rfl|rfl
      · change 0 < v;omega
      · change 0 < w;omega
      · change 0 < x;omega
      · change 0 < y;omega
      · change 0 < z;omega
    omega
  intro E k h ys A
  by_cases l : k < 5
  · have P : [0,1,2,4,256] <+: [0,1,2,4,256,v,w,x,y,z] := ⟨_,rfl⟩
    rw [←read_prefix P (by simpa using l)]
    exact stem_below A _ l
  have lo : 5 ≤ k := by omega
  have hi : k ≤ 9 := by simp at h;omega
  by_contra! low
  have b : read ys k ≤ read [0,1,2,4,256,v,w,x,y,z] k - 1 := by omega
  exact List.ne_nil_of_mem (from_seed lo hi A b).1 (E k lo hi)

#print axioms mixed_cap
#print axioms local_minimum
#print axioms five_cuts

end LogicUnity.CrossRepo.CodexSeedTail

