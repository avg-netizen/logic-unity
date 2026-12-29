import LogicUnity.CrossRepo.CodexCofinalFairOrder
import LogicUnity.CrossRepo.CodexCofinalNestExact

/-!
# Row 33. Multiple high targets and the first crossing

The edges of level three in one row are counted without imposing
any relation between their endpoints. The upper bound is controlled
by an edge crossing an endpoint, even when that endpoint is terminal
in the sense that it has no positive outgoing edge.
-/

namespace LogicUnity.CrossRepo.CofinalRules
open OriginalProblems.Patterns Proofs.N27 Proofs.N61 Order Ordinal
open GeminiPatOrdRefuteAllCN GeminiPatOrdRefuteAllCN.Pat RoadPatOrdNotCN

noncomputable section
namespace UpperStars
open Classical Fair Leaf
variable {P Q S : Pat 3} {n r k : ℕ} {a b c t u v : Point Q}
variable {x y z i j : Fin P.size} {I J : Finset (Fin P.size)}
variable {W : Finset (Point Q)}

def Quiet (P : Pat 3) := ∀ ⦃x y z k⦄, x < y → y ≤ z → z < k →
  3 ≤ P.rel x z → P.rel y k = 0

def hits (x : Fin P.size) (I : Finset (Fin P.size)) :=
  I.filter (fun j => x < j ∧ 3 ≤ P.rel x j)

theorem hit : z ∈ hits x I ↔ z ∈ I ∧ x < z ∧ 3 ≤ P.rel x z := Finset.mem_filter

def BelowStar (P : Pat 3) (n : ℕ) :=
  Quiet P ∧ ∀ x : Fin P.size, (hits x Finset.univ).card ≤ n

def Pool (a c t : Point Q) (W : Finset (Point Q)) : Prop :=
  Edge a t ∧ a ≤ c ∧ c < t ∧ ∀ b ∈ W, c < b ∧ b < t ∧ 3 ≤ level a b

def HasPool (Q : Pat 3) (n : ℕ) :=
  ∃ (a t : Point Q) (W : Finset (Point Q)), Pool a a t W ∧ n ≤ W.card

/-- Repeatedly copy the crossed endpoint, each time observing the
entire finite stock of earlier copies. -/
theorem stock (au : a < u) (ub : u ≤ b) (bt : b < t)
    (h : 3 ≤ level a b) (m : 1 ≤ level u t) (n : ℕ) :
    ∃ W : Finset (Point Q), n ≤ W.card ∧ ∀ z ∈ W, a < z ∧ z < u ∧ 3 ≤ level a z := by
  induction n with
  | zero => exact ⟨∅,Nat.zero_le _,by simp⟩
  | succ n ih =>
    obtain ⟨W,e,r⟩ := ih
    obtain ⟨f,d⟩ := Fair.copy (ub.trans_lt bt) le_rfl m (fun l => (lt_irrefl _ l).elim)
      (Y:={b}) (by simpa only [Finset.mem_singleton,forall_eq] using And.intro ub bt) (insert a W)
    have fb : f b ∉ W := fun p =>
      (lt_irrefl _ (d.above _ (Finset.mem_insert_of_mem p) (r _ p).2.1 _ (by simp)))
    refine ⟨insert (f b) W,by rw [Finset.card_insert_of_notMem fb];omega,?_⟩
    intro j p
    rcases Finset.mem_insert.mp p with rfl|p
    · exact ⟨d.above _ (by simp) au _ (by simp),d.below _ (by simp),
        h.trans (d.pre _ (by simp) au _ (by simp))⟩
    exact r j p

theorem pool_cross (h : ¬Quiet Q) (n : ℕ) : HasPool Q n := by
  unfold Quiet at h
  push Not at h
  obtain ⟨a,u,b,t,au,ub,bt,k,m⟩ := h
  obtain ⟨p⟩ := Picture.fromStage (Stage.refl Q)
  have ab := au.trans_le ub
  have e := k.trans (p.rel ab)
  obtain ⟨W,j,r⟩ := stock (p.inc au) (p.inc.monotone ub) (p.inc bt) e
    (Nat.le_trans (Nat.pos_of_ne_zero m) (p.rel (ub.trans_lt bt))) n
  exact ⟨_,_,_,⟨⟨p.inc ab,e⟩,le_rfl,p.inc ab,
    fun z l => ⟨(r _ l).1,(r _ l).2.1.trans_le (p.inc.monotone ub),(r _ l).2.2⟩⟩,j⟩


theorem pool_of_not (h : ¬BelowStar Q n) : HasPool Q n := by
  by_cases q : Quiet Q
  swap
  · exact pool_cross q n
  have no : ¬∀ x : Fin Q.size, (hits x Finset.univ).card ≤ n := fun v => h ⟨q,v⟩
  push Not at no
  obtain ⟨x,d⟩ := no
  let I := hits x Finset.univ
  have e : I.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt d)
  let z := I.max' e
  obtain ⟨_,xz,k⟩ := hit.mp (Finset.max'_mem I e)
  obtain ⟨p⟩ := Picture.fromStage (Stage.refl Q)
  refine ⟨p.f x,p.f z,(I.erase z).image p.f,
    ⟨⟨p.inc xz,k.trans (p.rel xz)⟩,le_rfl,p.inc xz,?_⟩,?_⟩
  · intro b m
    obtain ⟨i,u,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨l,w⟩ := Finset.mem_erase.mp u
    obtain ⟨_,xi,f⟩ := hit.mp w
    exact ⟨p.inc xi,p.inc ((I.le_max' i w).lt_of_ne l),f.trans (p.rel xi)⟩
  rw [Finset.card_image_of_injective _ p.inc.injective,
    Finset.card_erase_of_mem (Finset.max'_mem I e)]
  exact Nat.le_sub_one_of_lt d


def Paid (x : Fin P.size) (I : Finset (Fin P.size)) (a c t : Point Q) :=
  ∃ f, Box P a t I f ∧ ∀ j ∈ I, c < f j ∧ P.rel x j ≤ level a (f j)

/-- The interior can be inserted just before the designated high
target. No point of that block must return across its right edge. -/
theorem join (s : Quiet P) (xz : x < z) (edge : 3 ≤ P.rel x z)
    (mid : ∀ j ∈ I, x < j ∧ j < z) (after : ∀ j ∈ J, z < j)
    (low : ∀ i ∈ I, P.rel x i ≤ 2)
    (ac : a ≤ c) (cb : c < b) (bt : b < t) (hi : 3 ≤ level a b)
    (v : Ready P a b I) (u : Paid x J a b t) :
    Paid x (insert z I ∪ J) a c t := by
  have ab := ac.trans_lt cb
  have last (i) (p : i ∈ I) : P.rel i z ≤ 1 := by
    have := P.respect (mid i p).1.le (mid i p).2.le
    have := low i p
    omega
  obtain ⟨f',h'⟩ := v
  obtain ⟨f,h,l⟩ := h'.late ⟨ab,hi⟩ {c}
  obtain ⟨g,k,r⟩ := u
  have above j (y : j ∈ J) : b < g j := (r j y).1
  let T := insert z I ∪ J
  let m (i) := if i = z then b else if i < z then f i else g i
  have eq : m z = b := if_pos rfl
  have L (i) (y : i ∈ I) : m i = f i := by simp [m,(mid _ y).2,(mid _ y).2.ne]
  have R (i) (y : i ∈ J) : m i = g i := by simp [m,(after _ y).ne',(after _ y).not_gt]
  have cases (i) (y : i ∈ T) : (i = z ∨ i ∈ I) ∨ i ∈ J := by
    simpa only [T,Finset.mem_insert,Finset.mem_union] using y
  have bx : Box P a t T m := by
    constructor
    · intro i y
      rcases cases i y with (rfl|p)|p
      · rw [eq];exact ⟨ab,bt,(by decide : 2 ≤ 3).trans hi⟩
      · rw [L _ p]
        exact ⟨(h.loc _ p).1,(h.loc _ p).2.1.trans bt,(h.loc _ p).2.2⟩
      rw [R _ p]
      exact k.loc _ p
    · intro i y j d ij
      rcases cases i y with (rfl|p)|p <;> rcases cases j d with (rfl|o)|o
      · exact (lt_irrefl _ ij).elim
      · exact (ij.asymm (mid _ o).2).elim
      · rw [eq,R _ o,s xz le_rfl ij edge]
        exact ⟨above _ o,Nat.zero_le _⟩
      · rw [L _ p,eq]
        refine ⟨(h.loc _ p).2.1,?_⟩
        rcases Nat.eq_zero_or_pos (P.rel i j) with zz|pos
        · rw [zz];exact Nat.zero_le _
        exact (last _ p).trans
          (h.live _ p _ (fun _ r => (mid _ r).2) pos)
      · rw [L _ p,L _ o];exact h.pair _ p _ o ij
      · rw [L _ p,R _ o,s (mid _ p).1 (mid _ p).2.le (after _ o) edge]
        exact ⟨(h.loc _ p).2.1.trans (above _ o),Nat.zero_le _⟩
      · exact (ij.asymm (after _ p)).elim
      · exact (ij.asymm ((mid _ o).2.trans (after _ p))).elim
      rw [R _ p,R _ o];exact k.pair _ p _ o ij
    intro i y j done active
    have zj : z < j := done z (by simp [T])
    rcases cases i y with (rfl|p)|p
    · exact ((s xz le_rfl zj edge).symm.not_lt active).elim
    · exact ((s (mid _ p).1 (mid _ p).2.le zj edge).symm.not_lt active).elim
    rw [R _ p]
    exact k.live _ p _ (fun _ o => done _ (Finset.mem_union_right _ o)) active

  refine ⟨m,bx,?_⟩
  intro i y
  rcases cases i y with (rfl|p)|p
  · rw [eq];exact ⟨cb,(P.le_N ..).trans hi⟩
  · rw [L _ p];exact ⟨l _ (by simp) cb _ p,(low i p).trans (h.loc _ p).2.2⟩
  rw [R _ p];exact ⟨cb.trans (above _ p),(r _ p).2⟩


theorem pay (s : Quiet P) (p : Pool a c t W) (first : ∀ j ∈ I, x < j)
    (each : ∀ J ⊆ I, Ready P a t J) (cap : (hits x I).card ≤ W.card) :
    Paid x I a c t := by
  induction I using Finset.strongInductionOn generalizing c W with
  | _ I ih =>
    obtain ⟨e,ac,ct,r⟩ := p
    rcases (hits x I).eq_empty_or_nonempty with empty|ne
    · obtain ⟨f,v⟩ := each I (Finset.Subset.refl _)
      obtain ⟨g,h,l⟩ := v.late e {c}
      refine ⟨g,h,fun j y => ⟨l _ (by simp) ct _ y,?_⟩⟩
      have small : P.rel x j ≤ 2 := le_of_not_gt fun u => by
        have a := hit.mpr ⟨y,first _ y,u⟩
        rw [empty] at a
        exact Finset.notMem_empty _ a
      exact small.trans (h.loc j y).2.2
    let z := (hits x I).min' ne
    have hz : z ∈ hits x I := Finset.min'_mem _ ne
    obtain ⟨zi,xz,k⟩ := hit.mp hz
    have nw := Finset.card_pos.mp ((Finset.card_pos.mpr ne).trans_le cap)
    let b := W.min' nw
    have bw : b ∈ W := W.min'_mem nw
    obtain ⟨cb,bt,v⟩ := r b bw
    let L := I.filter fun j => j < z
    let R := I.filter fun j => z < j
    have sl : L ⊆ I := Finset.filter_subset .. 
    have sr : R ⊆ I := Finset.filter_subset ..
    have before (j) (l : j ∈ L) : x < j ∧ j < z :=
      ⟨first _ (sl l),(Finset.mem_filter.mp l).2⟩
    have after (j) (l : j ∈ R) : z < j := (Finset.mem_filter.mp l).2
    have low (j) (l : j ∈ L) : P.rel x j ≤ 2 :=
      le_of_not_gt fun g => (before _ l).2.not_ge
        (Finset.min'_le _ _ (hit.mpr ⟨sl l,(before _ l).1,g⟩))
    have sub : hits x R ⊆ (hits x I).erase z := by
      intro i m
      obtain ⟨iR,l,h⟩ := hit.mp m
      exact Finset.mem_erase.mpr ⟨(after _ iR).ne',hit.mpr ⟨sr iR,l,h⟩⟩
    have smaller : (hits x R).card ≤ (W.erase b).card := by
      have c' := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem hz] at c'
      rw [Finset.card_erase_of_mem bw]
      exact c'.trans (Nat.sub_le_sub_right cap _)
    have p' : Pool a b t (W.erase b) := by
      refine ⟨e,(ac.trans cb.le),bt,?_⟩
      intro j l
      obtain ⟨o,jw⟩ := Finset.mem_erase.mp l
      exact ⟨(W.min'_le j jw).lt_of_ne o.symm,(r _ jw).2⟩
    have recR := ih R ⟨sr,fun g => (lt_irrefl _ (after _ (g zi)))⟩ p'
      (fun _ l => first _ (sr l)) (fun _ l => each _ (l.trans sr)) smaller
    have eq : I = insert z L ∪ R := by
      ext j
      simp only [L,R,Finset.mem_union,Finset.mem_insert,Finset.mem_filter]
      grind
    rw [eq]
    exact join s xz k before after low ac cb bt v ((each _ sl).into ⟨ac.trans_lt cb,v⟩ e) recR

theorem place (s : BelowStar P n) (p : Pool a a t W) (h : n ≤ W.card)
    (B : Finset (Fin P.size)) : Ready P a t B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|nz
    · exact ⟨fun _ => a,by simp,by simp,by simp⟩
    let i := B.min' nz
    have ib : i ∈ B := B.min'_mem nz
    have first (j) (l : j ∈ B.erase i) : i < j :=
      (B.min'_le j (Finset.mem_of_mem_erase l)).lt_of_ne (Finset.mem_erase.mp l).1.symm
    have each (J) (l : J ⊆ B.erase i) : Ready P a t J :=
      ih J ⟨l.trans (Finset.erase_subset ..),fun f => Finset.notMem_erase i B (l (f ib))⟩
    have sub : hits i (B.erase i) ⊆ hits i Finset.univ :=
      fun j e => hit.mpr ⟨Finset.mem_univ _,(hit.mp e).2⟩
    obtain ⟨f,v,d⟩ := pay s.1 p first each ((Finset.card_le_card sub).trans ((s.2 i).trans h))
    rw [←Finset.insert_erase ib]
    exact v.start p.1 first (fun j l => (d _ l).2)

theorem across (s : BelowStar P n) (h : ¬BelowStar Q n) : Derives Q (plus P) := by
  obtain ⟨a,t,W,d,k⟩ := pool_of_not h
  obtain ⟨f,z⟩ := place s d k Finset.univ
  have pair i j (ij : i < j) := z.pair i (Finset.mem_univ _) j (Finset.mem_univ _) ij
  exact strictly.mpr ⟨⟨f,fun _ _ e => (pair _ _ e).1,fun e => (pair _ _ e).2⟩,t,
    (z.loc P.top (Finset.mem_univ _)).2.1⟩



/-- The first n proper targets have height three. The last obligation
may be weaker. None of the targets has outgoing obligations. -/
def ray (n r : ℕ) : Pat 3 where
  size := n+2
  pos := by omega
  rel i j := if i = j then 3 else if i.val = 0 then
    (if j.val = n+1 then min 3 r else 3) else 0
  le_N := by intro i j; split_ifs <;> omega
  refl := by intro i; simp
  trans := by intro i j k a b;split_ifs <;> omega
  respect := by intro i j k a b;split_ifs <;> omega

abbrev star (n : ℕ) := ray n 3

theorem ray_quiet (n r) : Quiet (ray n r) := by
  intro x y z k xy yz zk _
  change (if y = k then 3 else if y.val = 0 then _ else 0) = 0
  rw [if_neg (yz.trans_lt zk).ne,if_neg (show y.val ≠ 0 by omega)]

theorem RayPicture {f : Fin (n+1) → Point Q} (inc : StrictMono f)
    (lt : ∀ i, a < f i) (high : ∀ i, i.val < n → 3 ≤ level a (f i))
    (endhigh : r ≤ level a (f (Fin.last n))) : Derives Q (ray n r) := by
  let g (i : Fin (n+2)) := if h : i.val = 0 then a else f ⟨i.val-1,by omega⟩
  have both (i j : Fin (n+2)) (ij : i < j) :
      g i < g j ∧ (ray n r).rel i j ≤ level (g i) (g j) := by
    change g i < g j ∧ (if i = j then 3 else if i.val = 0 then
      (if j.val = n+1 then min 3 r else 3) else 0) ≤ _
    rw [if_neg ij.ne]
    unfold g
    rw [dif_neg (show j.val ≠ 0 by omega)]
    by_cases l : i.val = 0
    · rw [dif_pos l,if_pos l]
      refine ⟨lt _,?_⟩
      split
      · rw [show (⟨j.val-1,by omega⟩ : Fin (n+1)) = Fin.last n from Fin.ext (by simp;omega)]
        exact (min_le_right _ _).trans endhigh
      exact high _ (by simp;omega)
    rw [dif_neg l,if_neg l]
    exact ⟨inc (Fin.mk_lt_mk.mpr (by omega)),Nat.zero_le _⟩
  exact Fair.derives.mpr ⟨g,fun _ _ e => (both _ _ e).1,fun e => (both _ _ e).2⟩

theorem pool_read (h : HasPool Q n) : Derives Q (star n) := by
  obtain ⟨a,t,W,⟨e,_,_,r⟩,w⟩ := h
  let U := insert t W
  have c : n+1 ≤ U.card := by
    have tn : t ∉ W := fun l => (lt_irrefl _ (r _ l).2.1)
    rw [show U = insert t W from rfl,Finset.card_insert_of_notMem tn]
    omega
  let f (i : Fin (n+1)) := U.orderEmbOfFin rfl (Fin.castLE c i)
  have inc : StrictMono f := fun _ _ l => (U.orderEmbOfFin rfl).strictMono (show
    Fin.castLE c _ < Fin.castLE c _ from l)
  have d i : a < f i ∧ 3 ≤ level a (f i) := by
    have m : f i ∈ U := U.orderEmbOfFin_mem rfl _
    rcases Finset.mem_insert.mp m with l|l
    · rw [l];exact ⟨e.ab,e.hi⟩
    exact ⟨(r _ l).1,(r _ l).2.2⟩
  exact RayPicture inc (fun i => (d i).1) (fun i _ => (d i).2) (d _).2

theorem many (n : ℕ) : ¬BelowStar (star n) n := by
  intro h
  let x : Fin (star n).size := (0 : Fin (n+2))
  have sub : (Finset.univ : Finset (Fin (star n).size)).erase x ⊆ hits x Finset.univ := by
    intro i m
    have l := (Finset.mem_erase.mp m).1
    have xi : x < i := lt_of_le_of_ne (Nat.zero_le _) l.symm
    refine hit.mpr ⟨Finset.mem_univ _,xi,?_⟩
    simp [star,ray,x]
  have b := (Finset.card_le_card sub).trans (h.2 x)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at b
  change n+2-1 ≤ n at b
  omega

theorem star_lt : value P < value (star n) ↔ BelowStar P n :=
  ⟨fun l => of_not_not fun h => l.not_ge (sound (pool_read (pool_of_not h))),
    fun h => strict_sound (across h (many n))⟩

theorem star_le : value (star n) ≤ value Q ↔ Derives Q (star n) :=
  ⟨fun l => pool_read (pool_of_not fun s => l.not_gt (star_lt.mpr s)),sound⟩

theorem star_barrier (n) : Barrier (star n) :=
  fun {_ _} l v => across (star_lt.mp l) (fun h => v.not_gt (star_lt.mpr h))

theorem star_strict : Derives (star n) (plus P) ↔ BelowStar P n :=
  (Barrier.strict (star_barrier n) rfl).trans star_lt

theorem count_lt (x : Fin P.size) : (hits x Finset.univ).card < P.size := by
  have h : hits x Finset.univ ⊆ Finset.univ.erase x :=
    fun i v => Finset.mem_erase.mpr ⟨(hit.mp v).2.1.ne',Finset.mem_univ _⟩
  have a := Finset.card_le_card h
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at a
  have := P.pos
  omega

theorem star_increasing : StrictMono (fun n => value (star n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact star_lt.mpr ⟨ray_quiet _ _,fun i => Nat.le_of_lt_succ (count_lt i)⟩

#print axioms star_lt
#print axioms star_barrier
#print axioms star_le
#print axioms star_strict


/-- The least crossing has four vertices. Its high target has no exit. -/
def crossRel (i j : Fin 4) : ℕ :=
  if i = j then 3 else if i.val = 0 then
    (if j.val = 1 then 2 else if j.val = 2 then 3 else 1)
  else if i.val = 1 then 1 else 0

def crossing : Pat 3 where
  size := 4
  pos := by decide
  rel := crossRel
  le_N := by decide
  refl := by decide
  trans := by decide
  respect := by decide

theorem not_quiet : ¬Quiet crossing := by unfold Quiet; decide
theorem not_turn : ¬Turn crossing 0 := by unfold Turn; decide

theorem read_crossing (no : ¬Quiet Q) : Derives Q crossing := by
  unfold Quiet at no
  push Not at no
  obtain ⟨x,y,z,t,xy,yz,zt,h,m⟩ := no
  have yt := yz.trans_lt zt
  have e : 1 ≤ Q.rel y t := Nat.pos_of_ne_zero m
  rcases yz.eq_or_lt with rfl|l
  · have k : Turn Q 0 := ⟨_,_,_,xy,zt,h,e⟩
    exact derives_of_plus (k.derives (fun {_ _} _ => crossing.le_N ..) not_turn)
  have g : 1 ≤ Q.rel y z := (le_min e (Nat.succ_pos _)).trans (Q.respect l.le zt.le)
  have r := (le_min (le_trans (by decide : 2 ≤ 3) h)
    (Nat.succ_le_succ g)).trans (Q.respect xy.le l.le)
  have v : 1 ≤ Q.rel x t := (le_min (le_trans (by decide : 1 ≤ 2) r) e).trans
    (Q.trans xy.le yt.le)
  let f : Fin 4 → Fin Q.size := ![x,y,z,t]
  have pair (i j : Fin 4) (u : i < j) :
      f i < f j ∧ crossRel i j ≤ Q.rel (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> first
      | exact absurd u (by decide)
      | exact ⟨xy,r⟩
      | exact ⟨xy.trans l,h⟩
      | exact ⟨xy.trans yt,v⟩
      | exact ⟨l,g⟩
      | exact ⟨yt,e⟩
      | exact ⟨zt,Nat.zero_le _⟩
  exact CofinalRules.staged ⟨f,fun i => (pair _ _ i).1,fun i => (pair _ _ i).2⟩

theorem strict_cross (p : Quiet P) (q : ¬Quiet Q) : Derives Q (plus P) :=
  across (n:=P.size) ⟨p,fun i => (count_lt i).le⟩ (fun v => q v.1)

theorem crossing_lt : value P < value crossing ↔ Quiet P :=
  ⟨fun h => of_not_not fun k => h.not_ge (sound (read_crossing k)),
    fun p => strict_sound (strict_cross p not_quiet)⟩

theorem crossing_le : value crossing ≤ value P ↔ Derives P crossing :=
  ⟨fun h => read_crossing (fun k => h.not_gt (crossing_lt.mpr k)),sound⟩

theorem crossing_barrier : Barrier crossing :=
  fun {_ _} l v => strict_cross (crossing_lt.mp l) (fun h => v.not_gt (crossing_lt.mpr h))

theorem crossing_turn : value crossing < value (firstTurn 0 (N:=3) le_rfl) :=
  strict_sound ((firstTurn_has (N:=3) (k:=0) le_rfl).derives
    (fun {_ _} _ => crossing.le_N ..) not_turn)

theorem reaches : value P < value crossing ↔ ∃ n, value P < value (star n) := by
  rw [crossing_lt]
  exact ⟨fun h => ⟨P.size,star_lt.mpr ⟨h,fun i => (count_lt i).le⟩⟩,
    fun ⟨_,l⟩ => (star_lt.mp l).1⟩

theorem cross_index : idx crossing = ⨆ n, idx (star n) := by
  refine le_antisymm (le_of_forall_lt fun u l => ?_) (Ordinal.iSup_le fun _ =>
    (idx_lt_iff.mpr (crossing_lt.mpr (ray_quiet _ _))).le)
  obtain ⟨P,rfl⟩ := at_idx (l.trans (idx_lt _))
  obtain ⟨m,k⟩ := reaches.mp (idx_lt_iff.mp l)
  exact (idx_lt_iff.mpr k).trans_le (Ordinal.le_iSup _ m)

theorem cross_rank : depth crossing = ⨆ n, depth (star n) := by
  rw [depth_eq]
  refine (Ordinal.iSup_le fun P => ?_).antisymm (Ordinal.iSup_le fun n => ?_)
  · obtain ⟨m,k⟩ := reaches.mp (strict_sound P.2)
    exact (succ_le_iff.mpr (depth_lt ((star_barrier m) k le_rfl))).trans (Ordinal.le_iSup _ m)
  exact (lt_succ _).le.trans (Ordinal.le_iSup (fun P : {P : Pat 3 // Below P crossing} =>
    succ (depth P.val)) ⟨star n,strict_cross (ray_quiet _ _) not_quiet⟩)

#print axioms crossing_barrier
#print axioms crossing_le
#print axioms crossing_lt
#print axioms crossing_turn
#print axioms cross_index
#print axioms cross_rank


/-! ## Refining the gaps between two successive stars -/

/-- A final demand of level r requires n+1 earlier high targets. -/
def Light (P : Pat 3) (n r : ℕ) :=
  Quiet P ∧ ∀ ⦃x y : Fin P.size⦄, x < y → r ≤ P.rel x y →
    (hits x (Finset.Iio y)).card ≤ n

theorem count_cap (e : Light P n r) (r3 : r ≤ 3) (x : Fin P.size) (I : Finset (Fin P.size)) :
    (hits x I).card ≤ n + 1 := by
  rcases (hits x I).eq_empty_or_nonempty with u|u
  · rw [u];simp
  let z := (hits x I).max' u
  have hz : z ∈ hits x I := Finset.max'_mem _ u
  obtain ⟨_,xz,k⟩ := hit.mp hz
  have sub : (hits x I).erase z ⊆ hits x (Finset.Iio z) := by
    intro j l
    obtain ⟨v,m⟩ := Finset.mem_erase.mp l
    exact hit.mpr ⟨Finset.mem_Iio.mpr (((hits x I).le_max' _ m).lt_of_ne v),(hit.mp m).2⟩
  have b := (Finset.card_le_card sub).trans (e.2 xz (r3.trans k))
  rw [Finset.card_erase_of_mem hz] at b
  omega

/-- T⁺ carries the entire prefix, including all the high targets
already placed. The final demand pays for the return of the head. -/
theorem backed (v : Paid x I a a b) (w : Frame a b t r) (s : Quiet P)
    (weak : ∀ k, z < k → P.rel x k < r)
    (xz : x < z) (edge : 3 ≤ P.rel x z)
    (mid : ∀ j ∈ I, x < j ∧ j < z) : Ready P a b (insert x (insert z I)) := by
  obtain ⟨f,h,paid⟩ := v
  have low (i) (m : i ∈ I) : P.rel i z ≤ 1 := by
    by_contra! k
    have e := (le_min edge (Nat.succ_le_succ k)).trans (P.respect (mid _ m).1.le (mid _ m).2.le)
    rw [s (mid _ m).1 le_rfl (mid _ m).2 e] at k
    omega
  let u (i) := if i = x then a else if i = z then b else f i
  have head : u x = a := if_pos rfl
  have last : u z = b := by simp [u,xz.ne']
  have more (i) (e : i ∈ I) : u i = f i :=
    by simp [u,(mid _ e).1.ne',(mid _ e).2.ne]
  let B := insert x (insert z I)
  have cases (i) (l : i ∈ B) : i = x ∨ i = z ∨ i ∈ I := by
    simpa only [B,Finset.mem_insert] using l
  have range (i) (l : i ∈ B) : x ≤ i ∧ i ≤ z := by
    rcases cases _ l with rfl|rfl|k
    · exact ⟨le_rfl,xz.le⟩
    · exact ⟨xz.le,le_rfl⟩
    exact ⟨(mid _ k).1.le,(mid _ k).2.le⟩
  have loc (y) (i : y ∈ B.image u) : a ≤ y ∧ y < t ∧ 2 ≤ level a y := by
    obtain ⟨j,k,rfl⟩ := Finset.mem_image.mp i
    rcases cases _ k with rfl|rfl|l
    · rw [head,diag];exact ⟨le_rfl,w.ab.trans w.bt,by decide⟩
    · rw [last];exact ⟨w.ab.le,w.bt,(by decide : 2 ≤ 3).trans w.hi⟩
    rw [more _ l]
    exact ⟨(h.loc _ l).1.le,(h.loc _ l).2.1.trans w.bt,(h.loc _ l).2.2⟩
  obtain ⟨g,c,p,live,_⟩ := w.edge.fresh _ ∅ (w.ab.trans w.bt) (w.pos.trans w.reach) loc
  have mem i (e : i ∈ B) := Finset.mem_image_of_mem u e
  have pair i (hi : i ∈ B) j (hj : j ∈ B) (ij : i < j) :
      u i < u j ∧ P.rel i j ≤ level (u i) (u j) := by
    have lo := (range _ hi).1.trans_lt ij
    have top := ij.trans_le (range _ hj).2
    rcases cases _ hi with rfl|e|i'
    · rw [head]
      rcases cases _ hj with e|rfl|j'
      · exact (lo.ne' e).elim
      · rw [last];exact ⟨w.ab,(P.le_N ..).trans w.hi⟩
      rw [more _ j']
      exact ⟨(h.loc _ j').1,(paid _ j').2⟩
    · exact (top.ne e).elim
    rw [more _ i']
    rcases cases _ hj with e|rfl|j'
    · exact (lo.ne' e).elim
    · rw [last]
      refine ⟨(h.loc _ i').2.1,?_⟩
      rcases Nat.eq_zero_or_pos (P.rel i j) with e|pos
      · rw [e];exact Nat.zero_le _
      exact (low _ i').trans
        (h.live _ i' _ (fun _ l => (mid _ l).2) pos)
    rw [more _ j']
    exact h.pair _ i' _ j' ij
  refine ⟨g ∘ u,fun _ i => p _ (mem _ i),?_,?_⟩
  · intro i l j q ij
    obtain ⟨z,e⟩ := pair _ l _ q ij
    exact ⟨c.inc _ (mem _ l) _ (mem _ q) z,e.trans (c.keep _ (mem _ l) _ (mem _ q))⟩
  intro i l k after act
  have zk := after z (by simp)
  rcases (range _ l).1.eq_or_lt with rfl|lt
  · have y := weak _ zk
    have u2 : 2 ≤ level a t := le_trans (by omega : 2 ≤ r) w.reach
    apply live _ (mem _ l) u2
    rw [head];exact Nat.le_trans (by decide : 1 ≤ 2) u2
  have := s lt (range _ l).2 zk edge
  omega


theorem priced_head (s : Light P n r) (e : r ≤ 2) (p : Pool a a b W)
    (w : Frame a b t r) (nw : n ≤ W.card) (first : ∀ j ∈ I, x < j)
    (each : ∀ J ⊆ I, Ready P a b J) : Ready P a b (insert x I) := by
  by_cases l : (hits x I).card ≤ n
  · obtain ⟨f,q,d⟩ := pay s.1 p first each (l.trans nw)
    exact q.start p.1 first (fun j m => (d _ m).2)
  have ne : (hits x I).Nonempty := Finset.card_pos.mp (by omega)
  let z := (hits x I).max' ne
  have hz : z ∈ hits x I := Finset.max'_mem _ ne
  obtain ⟨zi,xz,k⟩ := hit.mp hz
  have tail (j) (zj : z < j) : P.rel x j < r := by
    by_contra! g
    have sub : hits x I ⊆ hits x (Finset.Iio j) := by
      intro i m
      exact hit.mpr ⟨Finset.mem_Iio.mpr (((hits x I).le_max' _ m).trans_lt zj),(hit.mp m).2⟩
    exact l ((Finset.card_le_card sub).trans (s.2 (xz.trans zj) g))
  let L := I.filter fun j => j < z
  let R := I.filter fun j => z < j
  have sl : L ⊆ I := Finset.filter_subset ..
  have sr : R ⊆ I := Finset.filter_subset ..
  have mid (j) (m : j ∈ L) : x < j ∧ j < z :=
    ⟨first j (sl m),(Finset.mem_filter.mp m).2⟩
  have after (j) (m : j ∈ R) : z < j := (Finset.mem_filter.mp m).2
  have u : hits x L ⊆ hits x (Finset.Iio z) :=
    fun j m => hit.mpr ⟨Finset.mem_Iio.mpr (mid j (hit.mp m).1).2,(hit.mp m).2⟩
  have lim := (Finset.card_le_card u).trans (s.2 xz (w.small.trans k))
  have pre := backed (pay s.1 p (fun _ m => (mid _ m).1)
    (fun _ m => each _ (m.trans sl)) (lim.trans nw)) w s.1 tail xz k mid
  have split : I = insert z L ∪ R := by
    ext i
    simp only [L,R,Finset.mem_union,Finset.mem_insert,Finset.mem_filter]
    grind
  have span (i) (m : i ∈ insert x (insert z L)) : x ≤ i ∧ i ≤ z := by
    simp only [Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    · exact ⟨le_rfl,xz.le⟩
    · exact ⟨xz.le,le_rfl⟩
    exact ⟨(mid _ m).1.le,(mid _ m).2.le⟩
  rw [split,←Finset.insert_union]
  refine pre.append (each _ sr) p.1 (fun i m j q => (span i m).2.trans_lt (after _ q)) ?_
  intro i m j q
  rcases (span i m).1.eq_or_lt with rfl|g
  · have := tail _ (after _ q)
    omega
  rw [s.1 g (span i m).2 (after _ q) k]
  decide

def ShowRay (Q : Pat 3) (n r : ℕ) :=
  ∃ (a t : Point Q) (W : Finset (Point Q)), n < W.card ∧ r ≤ level a t ∧
    ∀ b ∈ W, a < b ∧ b < t ∧ 3 ≤ level a b

theorem display (h : ¬Light Q n r) (e : r ≤ 3) : ShowRay Q n r := by
  obtain ⟨p⟩ := Picture.fromStage (Stage.refl Q)
  by_cases q : Quiet Q
  · have v : ¬∀ x y : Fin Q.size, x < y → r ≤ Q.rel x y →
        (hits x (Finset.Iio y)).card ≤ n := fun u => h ⟨q,fun {_ _} => u _ _⟩
    push Not at v
    obtain ⟨x,y,l,k,u⟩ := v
    refine ⟨p.f x,p.f y,(hits x (Finset.Iio y)).image p.f,?_,k.trans (p.rel l),?_⟩
    · rwa [Finset.card_image_of_injective _ p.inc.injective]
    intro b m
    obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨g,j,w⟩ := hit.mp a
    exact ⟨p.inc j,p.inc (Finset.mem_Iio.mp g),w.trans (p.rel j)⟩
  obtain ⟨a,t,W,⟨v,_,_,u⟩,l⟩ := pool_cross q (n+1)
  exact ⟨_,_,_,l,e.trans v.hi,u⟩

theorem ShowRay.read (h : ShowRay Q n r) : Derives Q (ray (n+1) r) := by
  obtain ⟨a,t,W,b,v,m⟩ := h
  let f (i : Fin (n+2)) :=
    if u : i.val < n+1 then W.orderEmbOfFin rfl ⟨i.val,lt_of_lt_of_le u b⟩ else t
  have mem (i : Fin (n+2)) (p : i.val < n+1) : f i ∈ W := by
    rw [show f i = _ from dif_pos p]
    exact W.orderEmbOfFin_mem rfl _
  have end' : f (Fin.last (n+1)) = t := dif_neg (by simp)
  have inc : StrictMono f := by
    intro i j ij
    have u : i.val < n+1 := by omega
    by_cases k : j.val < n+1
    · unfold f;rw [dif_pos u,dif_pos k]
      exact (W.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr ij)
    rw [show f j = t from dif_neg k]
    exact (m _ (mem i u)).2.1
  apply RayPicture (a:=a) inc _ (fun i u => (m _ (mem i u)).2.2) (by rwa [end'])
  intro i
  exact (m _ (mem 0 (Nat.succ_pos _))).1.trans_le (inc.monotone (Nat.zero_le _))

theorem ShowRay.strict (h : ShowRay Q n r) (e : 1 ≤ r) (d : r ≤ 2)
    (s : Light P n r) : Derives Q (plus P) := by
  obtain ⟨a,t,W,l,v,m⟩ := h
  have ne : W.Nonempty := Finset.card_pos.mp (by omega)
  let b := W.max' ne
  have bw : b ∈ W := W.max'_mem ne
  obtain ⟨ab,bt,g⟩ := m b bw
  have p : Pool a a b (W.erase b) := by
    refine ⟨⟨ab,g⟩,le_rfl,ab,?_⟩
    intro y u
    obtain ⟨z,yw⟩ := Finset.mem_erase.mp u
    exact ⟨(m _ yw).1,(W.le_max' _ yw).lt_of_ne z,(m _ yw).2.2⟩
  have k : n ≤ (W.erase b).card := by rw [Finset.card_erase_of_mem bw];omega
  have w : Frame a b t r := ⟨ab,bt,g,v,e,by omega⟩
  have place' (B : Finset (Fin P.size)) : Ready P a b B := by
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      rcases B.eq_empty_or_nonempty with rfl|nz
      · exact ⟨fun _ => a,by simp,by simp,by simp⟩
      let i := B.min' nz
      have ib : i ∈ B := B.min'_mem nz
      have first (j) (l : j ∈ B.erase i) : i < j :=
        (B.min'_le j (Finset.mem_of_mem_erase l)).lt_of_ne (Finset.mem_erase.mp l).1.symm
      have each (J) (l : J ⊆ B.erase i) : Ready P a b J :=
        ih J ⟨l.trans (Finset.erase_subset ..),fun f => Finset.notMem_erase i B (l (f ib))⟩
      rw [←Finset.insert_erase ib]
      exact priced_head s d p w k first each
  obtain ⟨f,z⟩ := place' Finset.univ
  have pair i j (ij : i < j) := z.pair i (Finset.mem_univ _) j (Finset.mem_univ _) ij
  exact strictly.mpr ⟨⟨f,fun _ _ e => (pair _ _ e).1,fun e => (pair _ _ e).2⟩,b,
    (z.loc P.top (Finset.mem_univ _)).2.1⟩


theorem not_light (n : ℕ) (hr : r ≤ 3) : ¬Light (ray (n+1) r) n r := by
  intro s
  let x : Fin (ray (n+1) r).size := (0 : Fin (n+3))
  let y : Fin (ray (n+1) r).size := Fin.last (n+2)
  have l : x < y := Nat.succ_pos _
  have e : r ≤ (ray (n+1) r).rel x y := by
    simp [ray,x,y,hr]
  have u : Finset.Ioo x y ⊆ hits x (Finset.Iio y) := by
    intro i p
    obtain ⟨a,b⟩ := Finset.mem_Ioo.mp p
    refine hit.mpr ⟨Finset.mem_Iio.mpr b,a,?_⟩
    have v : i.val < n+2 := b
    change 3 ≤ if x = i then 3 else if x.val = 0 then
      (if i.val = n+1+1 then min 3 r else 3) else 0
    rw [if_neg a.ne,if_pos (show x.val = 0 from rfl),if_neg v.ne]
  have k := (Finset.card_le_card u).trans (s.2 l e)
  rw [Fin.card_Ioo] at k
  simp [x,y] at k

theorem ray_lt (e : 1 ≤ r) (d : r ≤ 2) :
    value P < value (ray (n+1) r) ↔ Light P n r := by
  have v : r ≤ 3 := by omega
  exact ⟨fun l => of_not_not fun h => l.not_ge (sound (display h v).read),
    fun s => strict_sound ((display (not_light n v) v).strict e d s)⟩

theorem ray_le (e : 1 ≤ r) (d : r ≤ 2) :
    value (ray (n+1) r) ≤ value Q ↔ Derives Q (ray (n+1) r) :=
  ⟨fun l => (display (n:=n) (r:=r) (fun s => l.not_gt ((ray_lt e d).mpr s))
    (by omega)).read,sound⟩

theorem ray_barrier (n : ℕ) (e : 1 ≤ r) (d : r ≤ 2) : Barrier (ray (n+1) r) := by
  intro P Q l h
  have u : ¬Light Q n r := fun v => h.not_gt ((ray_lt e d).mpr v)
  exact (display u (by omega)).strict e d ((ray_lt e d).mp l)

theorem ray_strict (e : 1 ≤ r) (d : r ≤ 2) :
    Derives (ray (n+1) r) (plus P) ↔ Light P n r :=
  (Barrier.strict (ray_barrier n e d) rfl).trans (ray_lt e d)

theorem hit_size (x y : Fin P.size) :
    (hits x (Finset.Iio y)).card ≤ y.val - x.val - 1 := by
  have s : hits x (Finset.Iio y) ⊆ Finset.Ioo x y :=
    fun _ m => Finset.mem_Ioo.mpr ⟨(hit.mp m).2.1,Finset.mem_Iio.mp (hit.mp m).1⟩
  have a := Finset.card_le_card s
  rw [Fin.card_Ioo] at a
  omega

theorem first_gap (n) : value (star n) < value (ray (n+1) 1) := by
  apply (ray_lt le_rfl (by decide)).mpr
  refine ⟨ray_quiet _ _,?_⟩
  intro x y _ _
  have u : y.val < n+2 := y.isLt
  exact (hit_size x y).trans (by omega)

theorem second_gap (n) : value (ray (n+1) 1) < value (ray (n+1) 2) := by
  apply (ray_lt (by decide) le_rfl).mpr
  refine ⟨ray_quiet _ _,?_⟩
  intro x y l k
  have u : y.val < n+3 := y.isLt
  change 2 ≤ if x = y then 3 else if x.val = 0 then
    (if y.val = n+1+1 then min 3 1 else 3) else 0 at k
  apply (hit_size x y).trans
  split_ifs at k <;> omega

theorem third_gap (n) : value (ray (n+1) 2) < value (star (n+1)) := by
  apply star_lt.mpr
  refine ⟨ray_quiet _ _,?_⟩
  intro x
  let y : Fin (ray (n+1) 2).size := Fin.last (n+2)
  have s : hits x Finset.univ ⊆ hits x (Finset.Iio y) := by
    intro i m
    obtain ⟨_,l,k⟩ := hit.mp m
    have u : i.val < n+3 := i.isLt
    refine hit.mpr ⟨Finset.mem_Iio.mpr ?_,l,k⟩
    change i.val < n+2
    change 3 ≤ if x = i then 3 else if x.val = 0 then
      (if i.val = n+1+1 then min 3 2 else 3) else 0 at k
    split_ifs at k <;> omega
  exact (Finset.card_le_card s).trans ((hit_size x y).trans (by simp [y]))

#print axioms ray_lt
#print axioms ray_le
#print axioms ray_barrier
#print axioms ray_strict
#print axioms first_gap
#print axioms second_gap
#print axioms third_gap


/-! ## Exact comparison on both sides of a star -/
variable {F : Finset (Point Q)} {f : Fin P.size → Point Q}

theorem small (s : Light P n 0) (i : Fin P.size)
    (l : ∀ j ∈ I, j < P.top) : (hits i I).card ≤ n := by
  rcases (P.le_top i).lt_or_eq with u|rfl
  · have sub : hits i I ⊆ hits i (Finset.Iio P.top) :=
      fun j m => hit.mpr ⟨Finset.mem_Iio.mpr (l j (hit.mp m).1),(hit.mp m).2⟩
    exact (Finset.card_le_card sub).trans (s.2 u (Nat.zero_le _))
  have e : hits P.top I = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun j h => (P.le_top j).not_gt (hit.mp h).2.1
  rw [e];simp

theorem inside (s : Light P n 0) (p : Pool a a t W) (h : n ≤ W.card)
    (B : Finset (Fin P.size)) (top : ∀ j ∈ B, j < P.top) : Ready P a t B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|nz
    · exact ⟨fun _ => a,by simp,by simp,by simp⟩
    let i := B.min' nz
    have ib : i ∈ B := B.min'_mem nz
    have first (j) (l : j ∈ B.erase i) : i < j :=
      (B.min'_le j (Finset.mem_of_mem_erase l)).lt_of_ne (Finset.mem_erase.mp l).1.symm
    have each (J) (l : J ⊆ B.erase i) : Ready P a t J :=
      ih J ⟨l.trans (Finset.erase_subset ..),fun f => Finset.notMem_erase i B (l (f ib))⟩
        (fun j m => top j (Finset.mem_of_mem_erase (l m)))
    obtain ⟨f,v,d⟩ := pay s.1 p first each ((small s i (fun j e => top j (Finset.mem_of_mem_erase e))).trans h)
    rw [←Finset.insert_erase ib]
    exact v.start p.1 first (fun j l => (d _ l).2)


theorem up_to (s : Light P n 0) (p : Pool a a t W) (h : n ≤ W.card)
    (first : ∀ j ∈ I, x < j) (top : ∀ j ∈ I, j < P.top) : Paid x I a a t :=
  pay s.1 p first (fun J l => inside s p h J (fun j m => top j (l m))) ((small s _ top).trans h)

structure Front (P : Pat 3) (a : Point Q) (I : Finset (Fin P.size)) (F : Finset (Point Q))
    (f : Fin P.size → Point Q) : Prop where
  lt : ∀ i ∈ I, f i < a
  pair : ∀ i ∈ I, ∀ j ∈ I, i < j → f i < f j ∧ P.rel i j ≤ level (f i) (f j)
  pre : ∀ z ∈ F, z < a → ∀ i ∈ I, z < f i ∧ min 2 (level z a) ≤ level z (f i)
  post : ∀ i ∈ I, ∀ k, (∀ j ∈ I, j < k) → min 2 (P.rel i k) ≤ level (f i) a

theorem Front.append {g : Fin P.size → Point Q}
    (u : Front P a I F f) (v : Front P a J (F ∪ I.image f) g)
    (sep : ∀ i ∈ I, ∀ j ∈ J, i < j) (low : ∀ i ∈ I, ∀ j ∈ J, P.rel i j ≤ 2) :
    ∃ k, Front P a (I ∪ J) F k := by
  let m (i) := if i ∈ I then f i else g i
  have L (i) (l : i ∈ I) : m i = f i := if_pos l
  have R (i) (l : i ∈ J) : m i = g i := if_neg fun h => lt_irrefl _ (sep _ h _ l)
  refine ⟨m,?_,?_,?_,?_⟩
  · intro i e
    rcases Finset.mem_union.mp e with l|l
    · rw [L _ l];exact u.lt _ l
    rw [R _ l];exact v.lt _ l
  · intro i e j h ij
    rcases Finset.mem_union.mp e with l|l <;> rcases Finset.mem_union.mp h with r|r
    · rw [L _ l,L _ r];exact u.pair _ l _ r ij
    · rw [L _ l,R _ r]
      obtain ⟨b,c⟩ := v.pre _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f l)) (u.lt _ l) _ r
      have k := u.post _ l j (fun _ d => sep _ d _ r)
      exact ⟨b,by have := low _ l _ r;omega⟩
    · exact (ij.asymm (sep _ r _ l)).elim
    rw [R _ l,R _ r];exact v.pair _ l _ r ij
  · intro z m' za i h
    rcases Finset.mem_union.mp h with l|l
    · rw [L _ l];exact u.pre _ m' za _ l
    rw [R _ l];exact v.pre _ (Finset.mem_union_left _ m') za _ l
  intro i h k g'
  rcases Finset.mem_union.mp h with l|l
  · rw [L _ l];exact u.post _ l k (fun _ o => g' _ (Finset.mem_union_left _ o))
  rw [R _ l];exact v.post _ l k (fun _ o => g' _ (Finset.mem_union_right _ o))


/-- Reflect a finished block. The head must return at level two.
All other vertices are closed at the last high target. -/
theorem reflect_block (w : Edge a t) (F : Finset (Point Q)) (p : Paid x I a a t)
    (lo : ∀ j ∈ I, x < j)
    (closed : ∀ i ∈ I, ∀ k, (∀ j ∈ insert x I, j < k) → P.rel i k = 0) :
    ∃ f, Front P a (insert x I) F f := by
  obtain ⟨f,h,r⟩ := p
  let u (i) := if i = x then a else f i
  let B := insert x I
  have head : u x = a := if_pos rfl
  have rest (i) (l : i ∈ I) : u i = f i := if_neg (lo i l).ne'
  have loc i (l : i ∈ B) : a ≤ u i ∧ u i < t ∧ 2 ≤ level a (u i) := by
    rcases Finset.mem_insert.mp l with rfl|l
    · rw [head,diag];exact ⟨le_rfl,w.ab,by decide⟩
    rw [rest _ l];exact ⟨(h.loc _ l).1.le,(h.loc _ l).2⟩
  have pair i (l : i ∈ B) j (m0 : j ∈ B) (ij : i < j) :
      u i < u j ∧ P.rel i j ≤ level (u i) (u j) := by
    rcases Finset.mem_insert.mp m0 with rfl|m
    · rcases Finset.mem_insert.mp l with rfl|l
      · exact (lt_irrefl _ ij).elim
      exact (ij.asymm (lo _ l)).elim
    rw [rest _ m]
    rcases Finset.mem_insert.mp l with rfl|l
    · rw [head];exact r _ m
    rw [rest _ l];exact h.pair _ l _ m ij
  have inside' : ∀ i ∈ B.image u, a ≤ i ∧ i < t := by
    intro i l
    obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp l
    exact ⟨(loc _ m).1,(loc _ m).2.1⟩
  obtain ⟨g,k⟩ := Fair.copy w.ab (le_refl a) ((by decide : 1 ≤ 3).trans w.hi)
    (fun l => (lt_irrefl _ l).elim) inside' (insert a F)
  have mem i (l : i ∈ B) := Finset.mem_image_of_mem u l
  refine ⟨g ∘ u,fun i l => k.below _ (mem _ l),?_,?_,?_⟩
  · intro i l j m ij
    obtain ⟨v,e⟩ := pair _ l _ m ij
    exact ⟨k.inc _ (mem _ l) _ (mem _ m) v,e.trans (k.keep _ (mem _ l) _ (mem _ m))⟩
  · intro z v za i l
    have v' : z ∈ insert a F := Finset.mem_insert_of_mem v
    have b := (le_min (min_le_right 2 (level z a))
      ((min_le_left ..).trans (loc _ l).2.2)).trans (Fair.through za.le (loc _ l).1)
    exact ⟨k.above _ v' za _ (mem _ l),b.trans (k.pre _ v' za _ (mem _ l))⟩
  intro i l j e
  rcases Finset.mem_insert.mp l with rfl|l
  · have m := k.post _ (mem i (by simp [B])) a (by simp) le_rfl
    rw [head,back,if_pos rfl,diag] at m
    change _ ≤ level (g (u i)) a
    rw [head]
    have := w.hi
    omega
  rw [closed _ l _ e]
  exact (min_le_right ..).trans (Nat.zero_le _)

theorem build_front (s : Light P n 0) (p : Pool a a t W) (h : n ≤ W.card)
    (B : Finset (Fin P.size)) (top : ∀ j ∈ B, j < P.top) (F : Finset (Point Q)) :
    ∃ f, Front P a B F f := by
  induction B using Finset.strongInductionOn generalizing F with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|nz
    · exact ⟨fun _ => a,by simp,by simp,by simp,by simp⟩
    let x := B.min' nz
    have xb : x ∈ B := B.min'_mem nz
    have lo (j) (l : j ∈ B) : x ≤ j := B.min'_le j l
    let H := insert x (hits x B)
    have ne : H.Nonempty := ⟨x,by simp [H]⟩
    let z := H.max' ne
    have zh : z ∈ H := H.max'_mem ne
    have xz : x ≤ z := H.le_max' _ (by simp [H])
    have zb : z ∈ B := by
      rcases Finset.mem_insert.mp zh with e|u
      · exact e.symm ▸ xb
      exact (hit.mp u).1
    let L := B.filter fun i => x < i ∧ i ≤ z
    let R := B.filter fun i => z < i
    have l i (m : i ∈ L) := (Finset.mem_filter.mp m).2
    have r i (m : i ∈ R) := (Finset.mem_filter.mp m).2
    have noAcross (i) (m : i ∈ L) (j) (u : z < j) : P.rel i j = 0 := by
      have g := l i m
      rcases Finset.mem_insert.mp zh with e|v
      · exact (g.1.not_ge (g.2.trans_eq e)).elim
      exact s.1 g.1 g.2 u (hit.mp v).2.2
    have atZ : z ∈ insert x L := by
      rcases xz.eq_or_lt with e|v
      · exact Finset.mem_insert.mpr (.inl e.symm)
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨zb,v,le_rfl⟩)
    have paid := up_to s p h (I:=L) (x:=x) (fun i m => (l i m).1)
      (fun i m => top _ (Finset.mem_filter.mp m).1)
    obtain ⟨f,v⟩ := reflect_block p.1 F paid (fun i m => (l i m).1)
      (fun i m j u => noAcross _ m _ (u _ atZ))
    have rs : R ⊆ B := Finset.filter_subset ..
    obtain ⟨g,u⟩ := ih R ⟨rs,fun h => lt_irrefl _ (r _ (h zb))⟩
      (fun _ m => top _ (rs m)) (F ∪ (insert x L).image f)
    have eq : B = insert x L ∪ R := by
      ext i
      simp only [L,R,Finset.mem_union,Finset.mem_insert,Finset.mem_filter]
      have := lo i
      grind
    rw [eq]
    refine v.append u ?_ ?_
    · intro i m j y
      rcases Finset.mem_insert.mp m with rfl|m
      · exact xz.trans_lt (r _ y)
      exact (l _ m).2.trans_lt (r _ y)
    intro i m j y
    rcases Finset.mem_insert.mp m with rfl|m
    · refine le_of_not_gt fun e => (r _ y).not_ge (H.le_max' _ ?_)
      exact Finset.mem_insert_of_mem (hit.mpr ⟨rs y,xz.trans_lt (r _ y),e⟩)
    rw [noAcross _ m _ (r _ y)]
    decide


/-- Once the high edge to the actual top is fixed, the unmarked
positions as well as earlier high targets go in the open interval.
The prefix is built by reflection below its source. -/
theorem terminal (s : Light P n 0) (p : Pool a a t W) (h : n ≤ W.card)
    (xt : x < P.top) (hi : 3 ≤ P.rel x P.top) : Derives Q P := by
  let I := Finset.Ioo x P.top
  let J := Finset.Iio x
  have lo i (m : i ∈ I) := Finset.mem_Ioo.mp m
  obtain ⟨f,b,d⟩ := up_to s p h (I:=I) (x:=x) (fun i m => (lo i m).1)
    (fun i m => (lo i m).2)
  obtain ⟨g,k⟩ := build_front s p h J (fun _ m => (Finset.mem_Iio.mp m).trans xt) ∅
  let u (i : Fin P.size) := if i < x then g i else if i = x then a
    else if i = P.top then t else f i
  have root : u x = a := by simp [u]
  have last : u P.top = t := by simp [u,xt.not_gt,xt.ne']
  have mid (i) (m : i ∈ I) : u i = f i := by simp [u,(lo _ m).1.not_gt,(lo _ m).1.ne',(lo _ m).2.ne]
  have right (j) (xj : x < j) : a < u j ∧ 2 ≤ level a (u j) ∧ P.rel x j ≤ level a (u j) := by
    rcases (P.le_top j).lt_or_eq with l|rfl
    · have m : j ∈ I := Finset.mem_Ioo.mpr ⟨xj,l⟩
      rw [mid _ m]
      exact ⟨(b.loc _ m).1,(b.loc _ m).2.2,(d _ m).2⟩
    rw [last]
    exact ⟨p.1.ab,(by decide : 2 ≤ 3).trans p.1.hi,(P.le_N ..).trans p.1.hi⟩
  have pair i j (ij : i < j) : u i < u j ∧ P.rel i j ≤ level (u i) (u j) := by
    rcases lt_trichotomy i x with l|rfl|l
    · have gi : i ∈ J := Finset.mem_Iio.mpr l
      rw [show u i = g i from if_pos l]
      rcases lt_or_ge j x with r|r
      · rw [show u j = g j from if_pos r]
        exact k.pair _ gi _ (Finset.mem_Iio.mpr r) ij
      have low : P.rel i j ≤ 2 := by
        by_contra! e
        rcases (P.le_top j).lt_or_eq with v|v
        · exact (hi.not_gt (by rw [s.1 l r v e];decide))
        rw [v] at e
        have z' := (le_min e (Nat.succ_le_succ ((by decide : 2 ≤ 3).trans hi))).trans
          (P.respect l.le xt.le)
        exact hi.not_gt (by rw [s.1 l le_rfl xt z'];decide)
      have t2 := k.post _ gi _ (fun i m => (Finset.mem_Iio.mp m).trans_le r)
      rw [min_eq_right low] at t2
      rcases r.eq_or_lt with rfl|r
      · rw [root];exact ⟨k.lt _ gi,t2⟩
      exact ⟨(k.lt _ gi).trans (right _ r).1,
        (le_min t2 (low.trans (right _ r).2.1)).trans (Fair.through (k.lt _ gi).le (right _ r).1.le)⟩
    · rw [root];exact ⟨(right _ ij).1,(right _ ij).2.2⟩
    have im : i ∈ I := Finset.mem_Ioo.mpr ⟨l,ij.trans_le (P.le_top _)⟩
    rw [mid _ im]
    rcases (P.le_top j).lt_or_eq with v|rfl
    · have jm : j ∈ I := Finset.mem_Ioo.mpr ⟨l.trans ij,v⟩
      rw [mid _ jm];exact b.pair _ im _ jm ij
    rw [last]
    refine ⟨(b.loc _ im).2.1,?_⟩
    have weak : P.rel i P.top ≤ 1 := by
      by_contra! w
      have k' := (le_min hi (Nat.succ_le_succ w)).trans (P.respect l.le ij.le)
      rw [s.1 l le_rfl ij k'] at w
      omega
    rcases Nat.eq_zero_or_pos (P.rel i P.top) with e|e
    · rw [e];exact Nat.zero_le _
    exact weak.trans (b.live i im _ (fun _ m => (lo _ m).2) e)
  exact Fair.derives.mpr ⟨u,fun _ _ l => (pair _ _ l).1,fun l => (pair _ _ l).2⟩

theorem star_weak (s : Light P n 0) : Derives (star n) P := by
  by_cases k : ∃ i, i < P.top ∧ 3 ≤ P.rel i P.top
  · obtain ⟨_,l,e⟩ := k
    obtain ⟨_,_,_,p,h⟩ := pool_of_not (many n)
    exact terminal s p h l e
  apply derives_of_plus
  apply star_strict.mpr
  refine ⟨s.1,?_⟩
  intro i
  have sub : hits i Finset.univ ⊆ hits i (Finset.Iio P.top) := by
    intro j l
    obtain ⟨_,a,m⟩ := hit.mp l
    rcases (P.le_top j).lt_or_eq with d|rfl
    · exact hit.mpr ⟨Finset.mem_Iio.mpr d,a,m⟩
    exact (k ⟨_,a,m⟩).elim
  exact (Finset.card_le_card sub).trans (small s i (fun _ h => Finset.mem_Iio.mp h))


theorem next_strict (n : ℕ) : Derives (ray (n+1) 0) (plus (star n)) := by
  let f (i : Fin (star n).size) : Fin (ray (n+1) 0).size :=
    ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
  refine derives_plus_iff.mpr ⟨_,Stage.refl _,f,fun l => l,fun i => i.isLt,?_⟩
  intro i j l
  have d : j.val < n+2 := j.isLt
  simp [star,ray,f,d.ne]
  split_ifs <;> omega

theorem early_star (h : ¬Light P n 0) : Derives P (plus (star n)) :=
  (display h (by decide)).read.trans (next_strict n)

theorem through_star : value P ≤ value (star n) ↔ Light P n 0 :=
  ⟨fun l => of_not_not fun h => l.not_gt (strict_sound (early_star h)),
   fun h => sound (star_weak h)⟩

theorem derive_star : Derives (star n) P ↔ value P ≤ value (star n) :=
  ⟨sound,fun h => star_weak (through_star.mp h)⟩

theorem above_star : value (star n) < value P ↔ Derives P (plus (star n)) :=
  ⟨fun l => early_star (fun h => l.not_ge (through_star.mpr h)),strict_sound⟩

theorem trichotomy (Q : Pat 3) (n : ℕ) :
    Derives Q (plus (star n)) ∨ Derives (star n) (plus Q) ∨
      (Derives Q (star n) ∧ Derives (star n) Q) := by
  rcases lt_trichotomy (value (star n)) (value Q) with e|e|e
  · exact .inl (above_star.mp e)
  · exact .inr (.inr ⟨star_le.mp e.le,derive_star.mpr e.ge⟩)
  exact .inr (.inl (star_strict.mpr (star_lt.mp e)))

theorem plus_barrier (n : ℕ) : Barrier (plus (star n)) := by
  intro P Q l h
  rw [value_plus] at l h
  exact strict_trans (above_star.mp (succ_le_iff.mp h)) (derive_star.mpr (lt_succ_iff.mp l))

theorem star_eq : value P = value (star n) ↔ Light P n 0 ∧ ¬BelowStar P n := by
  rw [←through_star,←star_lt,not_lt]
  exact le_antisymm_iff

theorem collision_agrees (c : Collision P Q) (n : ℕ) :
    (BelowStar P n ↔ BelowStar Q n) ∧ (Light P n 0 ↔ Light Q n 0) := by
  rw [←star_lt,←star_lt,←through_star,←through_star]
  constructor
  · exact ⟨c.no_barrier (star_barrier n),fun h => c.lt.trans h⟩
  constructor
  · intro h
    rw [←lt_succ_iff,←value_plus] at h ⊢
    exact c.no_barrier (plus_barrier n) h
  exact fun h => c.lt.le.trans h

#print axioms star_weak
#print axioms through_star
#print axioms derive_star
#print axioms above_star
#print axioms trichotomy
#print axioms plus_barrier
#print axioms star_eq
#print axioms collision_agrees


/-! ## The upper end of the finite spectrum before the crossing -/
theorem ray_zero (n : ℕ) : value (ray (n+1) 0) = value (plus (star n)) := by
  refine le_antisymm (covered_le ?_) (sound (next_strict n))
  let f (i : Fin (ray (n+1) 0).size) : Fin (plus (star n)).size := ⟨i.val,i.isLt⟩
  refine ⟨f,fun e => e,?_⟩
  intro i j l
  have u : j.val < n+3 := j.isLt
  change (if i = j then 3 else if i.val = 0 then
    (if j.val = n+2 then min 3 0 else 3) else 0) ≤ _
  by_cases b : j.val < n+2
  · have a : i.val < n+2 := lt_trans (show i.val < j.val from l) b
    have m : (f i).val < (star n).size ∧ (f j).val < (star n).size := ⟨a,b⟩
    change _ ≤ if h : (f i).val < (star n).size ∧ (f j).val < (star n).size then
      (star n).rel ⟨(f i).val,h.1⟩ ⟨(f j).val,h.2⟩ else _
    rw [dif_pos m]
    simp [star,ray,f]
    split_ifs <;> omega
  rw [if_neg l.ne,if_pos (by omega : j.val = n+2)]
  simp

theorem every_ray (n : ℕ) (d : r ≤ 3) : Barrier (ray (n+1) r) := by
  rcases Nat.eq_zero_or_pos r with rfl|e
  · exact Barrier.monotone (plus_barrier n) (ray_zero n)
  rcases d.eq_or_lt with rfl|v
  · exact star_barrier (n+1)
  exact ray_barrier n e (Nat.le_of_lt_succ v)

theorem earlier (q : Quiet P) (l : value (star n) < value P) :
    ∃ x y : Fin P.size, x < y ∧ n < (hits x (Finset.Iio y)).card := by
  by_contra! h
  exact l.not_ge (through_star.mpr ⟨q,fun {_ _} u _ => h _ _ u⟩)

theorem maximal (q : Quiet P) (d : P.size ≤ n+2) : value P ≤ value (star n) := by
  by_contra! h
  obtain ⟨x,y,_,u⟩ := earlier q h
  have := hit_size x y
  omega

theorem last_four (q : Quiet P) (d : P.size ≤ n+3) (l : value (star n) < value P) :
    P.size = n+3 ∧ ∃ r ≤ 3, Derives P (ray (n+1) r) ∧ Derives (ray (n+1) r) P := by
  obtain ⟨x,y,xy,u⟩ := earlier q l
  have b := hit_size x y
  have size : P.size = n+3 := by omega
  have x0 : x.val = 0 := by omega
  have y2 : y.val = n+2 := by omega
  let r := P.rel x y
  have g : r ≤ 3 := P.le_N ..
  have z : ¬Light P n r := fun s => u.not_ge (s.2 xy le_rfl)
  refine ⟨size,r,g,(display z g).read,CofinalRules.staged ?_⟩
  have eq : hits x (Finset.Iio y) = Finset.Ioo x y := by
    apply Finset.eq_of_subset_of_card_le
    · intro i m
      exact Finset.mem_Ioo.mpr ⟨(hit.mp m).2.1,Finset.mem_Iio.mp (hit.mp m).1⟩
    rw [Fin.card_Ioo]
    omega
  let f (i : Fin P.size) : Fin (ray (n+1) r).size := ⟨i.val,i.isLt.trans_le d⟩
  refine ⟨f,fun e => e,?_⟩
  intro i j ij
  change P.rel i j ≤ if f i = f j then 3 else if i.val = 0 then
    (if j.val = n+2 then min 3 r else 3) else 0
  rw [if_neg (show f i ≠ f j from ne_of_lt (show f i < f j from ij))]
  by_cases h : i.val = 0
  · rw [if_pos h]
    split
    · rename_i e
      have ix := Fin.ext (h.trans x0.symm)
      have jy := Fin.ext (e.trans y2.symm)
      rw [ix,jy,min_eq_right g]
    exact P.le_N ..
  rw [if_neg h]
  have xi : x < i := by omega
  have iy : i < y := by omega
  have m : i ∈ hits x (Finset.Iio y) := by rw [eq];exact Finset.mem_Ioo.mpr ⟨xi,iy⟩
  exact le_of_eq (q xi le_rfl ij (hit.mp m).2.2)

theorem high_barrier (q : Quiet P) (d : P.size ≤ n+3) (l : value (star n) ≤ value P) :
    Barrier P := by
  rcases l.eq_or_lt with e|e
  · exact Barrier.monotone (star_barrier n) e.symm
  obtain ⟨_,r,g,u,v⟩ := last_four q d e
  exact Barrier.monotone (every_ray n g) ((sound v).antisymm (sound u))

#print axioms ray_zero
#print axioms every_ray
#print axioms maximal
#print axioms last_four
#print axioms high_barrier

theorem zero_gap (n) : value (ray (n+1) 0) < value (ray (n+1) 1) := by
  apply (ray_lt le_rfl (by decide)).mpr
  refine ⟨ray_quiet _ _,?_⟩
  intro x y l k
  have u : y.val < n+3 := y.isLt
  change 1 ≤ if x = y then 3 else if x.val = 0 then
    (if y.val = n+1+1 then min 3 0 else 3) else 0 at k
  apply (hit_size x y).trans
  split_ifs at k <;> omega


theorem top_order (n : ℕ) :
    value (star n) < value (ray (n+1) 0) ∧
    value (ray (n+1) 0) < value (ray (n+1) 1) ∧
    value (ray (n+1) 1) < value (ray (n+1) 2) ∧
    value (ray (n+1) 2) < value (star (n+1)) ∧
    value (star (n+1)) < value crossing :=
  ⟨strict_sound (next_strict n),zero_gap n,second_gap n,third_gap n,
    crossing_lt.mpr (ray_quiet _ _)⟩

theorem spectrum (n : ℕ) (α : Ordinal.{0}) (l : value (star n) < α) :
    (∃ P : Pat 3, P.size ≤ n+3 ∧ value P = α ∧ value P < value crossing) ↔
    ∃ r ≤ 3, value (ray (n+1) r) = α := by
  constructor
  · rintro ⟨P,d,rfl,s⟩
    obtain ⟨_,r,u,g,h⟩ := last_four (crossing_lt.mp s) d l
    exact ⟨_,u,(sound g).antisymm (sound h)⟩
  rintro ⟨r,_,rfl⟩
  exact ⟨ray (n+1) r,le_rfl,rfl,crossing_lt.mpr (ray_quiet _ _)⟩

theorem rank_star :
    (depth P < depth (star n) ↔ value P < value (star n)) ∧
    (depth (star n) < depth P ↔ value (star n) < value P) := by
  constructor
  · exact ⟨fun h => lt_of_not_ge fun v => h.not_ge (Fair.depth_anti (star_le.mp v)),
      fun h => depth_lt ((star_barrier n) h le_rfl)⟩
  exact ⟨fun h => lt_of_not_ge fun v => h.not_ge (Fair.depth_anti (derive_star.mpr v)),
    fun h => depth_lt (above_star.mp h)⟩

theorem collision_size (c : Collision P Q) (h : value Q < value crossing)
    (w : value (star n) ≤ value Q) : n+3 < Q.size := by
  by_contra! d
  exact c.bad (Barrier.hAt (high_barrier (crossing_lt.mp h) d w) rfl)

theorem collision_window (c : Collision P Q) (h : value Q < value crossing)
    (w : value (star n) ≤ value Q) (k : value Q < value (star (n+1))) :
    n+3 < Q.size ∧ value (star n) < value P ∧
      (∃ r ≤ 2, value (ray (n+1) r) ≤ value P ∧
        value Q < value (ray (n+1) (r+1))) := by
  have sp : value (star n) ≤ value P := le_of_not_gt fun l => w.not_gt (c.no_barrier (star_barrier n) l)
  have e : value (plus (star n)) ≤ value P := by
    by_contra! v
    have u := c.no_barrier (plus_barrier n) v
    rw [value_plus,lt_succ_iff] at u
    exact (u.trans sp).not_gt c.lt
  rw [value_plus,succ_le_iff] at e
  refine ⟨collision_size c h w,e,?_⟩
  rcases lt_or_ge (value P) (value (ray (n+1) 1)) with a|a
  · exact ⟨0,by decide,by rw [ray_zero,value_plus];exact succ_le_iff.mpr e,
      c.no_barrier (ray_barrier n le_rfl (by decide)) a⟩
  rcases lt_or_ge (value P) (value (ray (n+1) 2)) with b|b
  · exact ⟨1,by decide,a,c.no_barrier (ray_barrier n (by decide) le_rfl) b⟩
  exact ⟨2,le_rfl,b,k⟩

#print axioms top_order
#print axioms spectrum
#print axioms rank_star
#print axioms collision_size
#print axioms collision_window


end UpperStars
end
end LogicUnity.CrossRepo.CofinalRules

