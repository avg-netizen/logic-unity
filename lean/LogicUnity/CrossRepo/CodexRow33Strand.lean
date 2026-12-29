import LogicUnity.CrossRepo.CodexCofinalForestPairBound

/-!
# Row 33. Cofinality with arbitrarily many separate second-row marks

For the pure rules D, W, R and T⁺ at order three, the only remaining
first failures have a high edge or a crossing on the original diagram.
The index of the first such strong diagram above κ₂ gives an inclusive
interval of cofinality and rank agreement. It strictly exceeds every
finite stage obtained by iterating the full derivative on the universal
forest grade.

Main results in Marked.Interior.Iterated
* finite_reduction, sealed_cofinal
* grade_iff, depth_iff, omega_iff
* strict, omega_lub, first_obstacle, omega_agreement, omega_height
-/

namespace LogicUnity.CrossRepo.CofinalRules
open OriginalProblems.Patterns Proofs.N27 Proofs.N61 Order Ordinal
open GeminiPatOrdRefuteAllCN GeminiPatOrdRefuteAllCN.Pat RoadPatOrdNotCN

noncomputable section
variable {N : ℕ} {P Q S U V : Pat N}

namespace Marked
open Classical RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence
open DotWalls3EpsilonRoof (MarkDepth markDepth_mark markDepth_mono markDepth_cofinal markDepth_zero)
open RoadWalls3Law (Pres)
open Chart (rows3 real label fit)
open Index (wall start bound reach Strong)
open Levels (Small Mark Flat base)
open Separated (Block Draw Plain cost span gap stop weight)
open Critical (Active Rich Dense Load)
open scoped Ordinal
variable {Q P S : Pat 3} {U V : Finset (Fin Q.size)} {i j m p t : Fin Q.size}
variable {a b c d e x y z u v r s θ η ζ ξ δ : O}
variable {F G : Finset O}
variable {A B C D E : Word}

open Separated (pt strong keep mem in_gap)
open Critical (Crown Door Flexible Inherit)
variable {l o w : Fin Q.size} {n₀ : ℕ}

open Fair Local
open LineCount (Packet)
open Chart (pos)
variable {X Y Z R T J K L M : Point Q}


namespace Interior

/-- A unique step between marks and no crossing at its end. -/
structure Core (Q : Pat 3) (m j : Fin Q.size) : Prop where
  low : Critical.LowStart Q
  first : Mark Q m
  lt : m < j
  second : Q.rel m j = 2
  unique : ∀ i k, Mark Q i → i < k → 2 ≤ Q.rel i k → i = m ∧ k = j
  cut : Separated.Break j


/-! The prefix proof follows ForestPairSolo and ForestPairEndpoints.
Only the prefix data of Core enter these arguments. -/
theorem Core.mark (h : Core Q m j) : Mark Q j :=
  ⟨h.first.1.trans h.lt,(le_min h.first.2 h.second.ge).trans (Q.trans h.first.1.le h.lt.le)⟩

theorem Core.middle (h : Core Q m j) (t : i ∈ gap m j) : Q.rel i j = 0 := by
  obtain ⟨l,u⟩ := in_gap.mp t
  apply Nat.eq_zero_of_not_pos
  intro r
  have v := (le_min h.second.ge (Nat.succ_le_succ r)).trans (Q.respect l.le u.le)
  exact u.ne (h.unique _ _ h.first l v).2

theorem Core.midLow (h : Core Q m j) (t : i ∈ gap m j) : Q.rel m i ≤ 1 :=
  le_of_not_gt fun r => (in_gap.mp t).2.ne (h.unique _ _ h.first (in_gap.mp t).1 r).2

theorem Core.thin (h : Core Q m j) : Thin m j :=
  fun _ u z _ v => le_of_not_gt fun r =>
    (in_gap.mp u).1.ne' (h.unique _ _ z v r).1

theorem Core.before (h : Core Q m j) : Thin (zero Q) m :=
  fun _ u z _ v => le_of_not_gt fun r =>
    (in_gap.mp u).2.ne (h.unique _ _ z v r).1

theorem Core.gap (h : Core Q m j) (g : Gaps Q θ) (s : Double θ a x y) :
    ∃ w < y, x ≤ w ∧ Block (gap m j) a x w := by
  obtain ⟨w,l,k,t⟩ := s.middle (j.val - m.val)
  have rw := s.zone.rich.up (s.ax.trans t.lt) k
  have z := t.fill (U:=∅) s.ax.le s.zone.rich rw le_rfl
    (row_reflexive real (by decide) (by decide) _) g le_rfl h.thin (by simp)
    (by simp) (fun _ _ => .empty (by simp))
  rw [Finset.union_empty] at z
  exact ⟨_,l,t.lt.le,z⟩

theorem Core.ends (h : Core Q m j) (g : Gaps Q θ) (s : Double θ a x y) (l : b < x) :
    Block (insert m (span m j)) a b y := by
  obtain ⟨z,t,_,f,k,u⟩ := h.gap g s
  let v (i : Fin Q.size) := if i = j then y else f i
  have atJ : v j = y := if_pos rfl
  have atI (i) (p : i ∈ Separated.gap m j) : v i = f i := if_neg (in_gap.mp p).2.ne
  have split (i) (p : i ∈ span m j) : i ∈ Separated.gap m j ∨ i = j :=
    (Separated.mem.mp p).2.lt_or_eq.imp_left (fun z => in_gap.mpr ⟨(Separated.mem.mp p).1,z⟩)
  have r : Draw (span m j) v := by
    constructor
    intro o d i e w
    have a := in_gap.mpr ⟨(Separated.mem.mp d).1,w.trans_le (Separated.mem.mp e).2⟩
    rw [atI o a]
    rcases split _ e with i'|i'
    · rw [atI _ i'];exact k.pair _ a _ i' w
    subst i
    rw [atJ,h.middle a]
    exact ⟨(u _ a).2.1.trans_lt t,fun _ _ _ => by omega⟩
  have z' (i) (p : i ∈ span m j) : x < v i ∧ v i ≤ y ∧ (Mark Q i → rows3 2 a (v i)) := by
    rcases split _ p with d|d
    · rw [atI _ d];exact ⟨(u _ d).1,(u _ d).2.1.trans t.le,(u _ d).2.2⟩
    subst i
    rw [atJ];exact ⟨s.xy,le_rfl,fun _ => s.both⟩
  have rel (i) (p : i ∈ span m j) (n) (n1 : 1 ≤ n) (n2 : n ≤ Q.rel m i) :
      rows3 n x (v i) := by
    rcases split _ p with d|d
    · rw [le_antisymm (n2.trans (h.midLow d)) n1]
      exact (lawsN (by decide) real).between (Critical.down s.right) (z' _ p).1.le (z' _ p).2.1
    subst i
    rw [atJ];exact rowsN_mono real n1 (n2.trans h.second.le) (by decide) s.right
  refine ⟨_,Separated.extend r (fun _ p => (Separated.mem.mp p).1) (fun _ p => (z' _ p).1) rel,?_⟩
  intro i p
  rcases Finset.mem_insert.mp p with d|d
  · subst i;rw [if_pos rfl];exact ⟨l,s.xy.le,fun _ => s.left⟩
  rw [if_neg (Separated.mem.mp d).1.ne']
  exact ⟨l.trans (z' _ d).1,(z' _ d).2⟩

theorem Core.block (h : Core Q m j) (g : Gaps Q θ) (s : Double θ a x y) :
    Block (span (zero Q) j) a a y := by
  let U := insert m (span m j)
  have lo i (t : i ∈ U) : m ≤ i :=
    (Finset.mem_insert.mp t).elim Eq.ge (fun u => (Separated.mem.mp u).1.le)
  have cross i (t : i ∈ Separated.gap (zero Q) m) (p : ¬Mark Q i) k (z : k ∈ U) :
      Q.rel i k = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro e
    have v := (le_min e (Nat.succ_pos _)).trans (Q.respect (in_gap.mp t).2.le (lo _ z))
    exact p ⟨(in_gap.mp t).1,(le_min h.first.2 (Nat.succ_le_succ v)).trans
      (Q.respect (in_gap.mp t).1.le (in_gap.mp t).2.le)⟩
  have eq : span (zero Q) j = Separated.gap (zero Q) m ∪ U := by
    ext i
    simp only [U,Finset.mem_union,Finset.mem_insert,Separated.mem,in_gap]
    have := h.first.1
    have := h.lt
    grind
  rw [eq]
  exact (s.stock le_rfl s.ax _).fill le_rfl s.zone.rich (s.zone.rich.up s.ax s.left) s.xy.le
    (Critical.down s.right) g le_rfl h.before lo cross (fun _ l => h.ends g s l)



open Critical (Allows Extra Target)
namespace Iterated

def Strand {α : Type*} [LinearOrder α] (M : α → Prop) (x : α) : ℕ → α → Prop
  | 0, y => y = x
  | n+1, y => ∃ z, Strand M x n z ∧ z < y ∧ M y

def Seen (Q : Pat 3) (n : ℕ) := ∃ R X Y Z : Point Q, Chain R X Y ∧ R ≤ pt (zero Q) ∧
  Strand (fun t => 2 ≤ level R t) Y n Z

def Tail (Q : Pat 3) (j : Fin Q.size) : ℕ → Fin Q.size → Prop
  | 0, p => p = j
  | n+1, p => ∃ i, Tail Q j n i ∧ i < p ∧ Mark Q p ∧ Plain (gap i p) ∧ Separated.Break p

def Sealed (Q : Pat 3) (n : ℕ) := ∃ m j p, Core Q m j ∧ Tail Q j n p ∧ Plain (span p Q.top)

variable {n k : ℕ}


def Grade : ℕ → O → Prop
  | 0 => Universal
  | n+1 => fun θ => MarkDepth (Grade n) θ θ

def Paint (n : ℕ) (θ a z : O) := ∃ x y, Double θ a x y ∧ Strand (rows3 2 a) y n z ∧ z ≤ wall θ

theorem Strand.le {α : Type*} [LinearOrder α] {M : α → Prop} {x y : α}
    (s : Strand M x n y) : x ≤ y := by
  induction n generalizing y with
  | zero => rw [Strand] at s; exact s.ge
  | succ n ih =>
    rw [Strand] at s
    obtain ⟨_,t,l,_⟩ := s
    exact (ih t).trans l.le

theorem Strand.support {α : Type*} [LinearOrder α] {M : α → Prop} {x y : α}
    (s : Strand M x n y) (β : Type*) [LinearOrder β] :
    ∃ F : Finset α, x ∈ F ∧ y ∈ F ∧ (∀ z ∈ F, x ≤ z ∧ z ≤ y) ∧
      ∀ (f : α → β) (N : β → Prop), (∀ i ∈ F, ∀ j ∈ F, i < j → f i < f j) →
        (∀ i ∈ F, M i → N (f i)) → Strand N (f x) n (f y) := by
  induction n generalizing y with
  | zero =>
    rw [Strand] at s
    subst y
    exact ⟨{x},by simp,by simp,by simp,by simp [Strand]⟩
  | succ n ih =>
    rw [Strand] at s
    obtain ⟨z,t,l,m⟩ := s
    obtain ⟨F,u,v,q,r⟩ := ih t
    refine ⟨insert y F,by simp [u],by simp,?_,?_⟩
    · intro i e
      rcases Finset.mem_insert.mp e with rfl|e
      · exact ⟨t.le.trans l.le,le_rfl⟩
      exact ⟨(q _ e).1,(q _ e).2.trans l.le⟩
    intro f N a b
    have d := Finset.subset_insert y F
    rw [Strand]
    exact ⟨_,r f N (fun i u j v => a i (d u) j (d v)) (fun i u => b i (d u)),
      a _ (d v) _ (by simp) l,b _ (by simp) m⟩


theorem Grade.mono (h : Grade n θ) (l : k ≤ n) : Grade k θ := by
  induction l with
  | refl => exact h
  | step _ ih =>
    rw [Grade] at h
    exact ih (markDepth_mark h)

theorem Grade.univ (h : Grade n θ) : Universal θ := by
  exact h.mono (Nat.zero_le n)

theorem Paint.target (p : Paint n θ a z) : Target θ a z := by
  obtain ⟨x,y,h,s,l⟩ := p
  have v := (h.ax.trans h.xy).trans_le s.le
  refine ⟨v,l,h.zone.act,?_,h.zone.rich⟩
  cases n with
  | zero => rw [Strand] at s; exact s.symm ▸ h.both
  | succ n => rw [Strand] at s; exact s.choose_spec.2.2

theorem Paint.smaller (hh : Paint n θ a r) (p : Load r d z) (u : z < wall θ)
    (l : ξ < θ) :
    ∃ j, ξ < j ∧ j < θ ∧ ∃ a r z, Paint n j a r ∧ Load r d z ∧ z ≤ wall j := by
  obtain ⟨x,y,h,tails,_⟩ := hh
  obtain ⟨E,_,_,locE,draw⟩ := tails.support O
  have b := h.zone.bnd
  have c := h.universal.crown b
  obtain ⟨W,w,k⟩ := p.support
  have m := c.add l c.one
  obtain ⟨P,e⟩ := at_idx (m.trans b)
  obtain ⟨f,g,q⟩ := h.link.mid _ (e.trans_lt m) a h.ax
  let F := insert a (insert x (insert y (insert r (insert z (E ∪ (W ∪ Finset.univ.image f))))))
  have ma : a ∈ F := by simp [F]
  have mx : x ∈ F := by simp [F]
  have my : y ∈ F := by simp [F]
  have mr : r ∈ F := by simp [F]
  have mz : z ∈ F := by simp [F]
  have mem i : f i ∈ F := by simp [F]
  have sub : W ⊆ F := by intro i t;simp [F,t]
  have subE : E ⊆ F := by intro i t;simp [F,t]
  have rb := p.le.trans_lt u
  have yb := tails.le.trans_lt rb
  have xb := h.xy.trans yb
  have ay := h.ax.trans h.xy
  have ar := ay.trans_le tails.le
  have loc : ∀ t ∈ F, a ≤ t ∧ t < wall θ := by
    intro t j
    simp only [F,Finset.mem_insert,Finset.mem_union] at j
    rcases j with rfl|rfl|rfl|rfl|rfl|v|v|v
    · exact ⟨le_rfl,h.ax.trans xb⟩
    · exact ⟨h.ax.le,xb⟩
    · exact ⟨ay.le,yb⟩
    · exact ⟨ar.le,rb⟩
    · exact ⟨ar.le.trans p.le,u⟩
    · exact ⟨ay.le.trans (locE _ v).1,(locE _ v).2.trans_lt rb⟩
    · exact ⟨ar.le.trans (w _ v).1,(w _ v).2.trans_lt u⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp v
    exact ⟨(q _).1.le,(q _).2.trans xb⟩
  obtain ⟨j,t,crown,v,s,a',d⟩ := Critical.observe_link h.link ma mx my loc
  have i : idx P ≤ j := (Index.stable P (t.trans b)).mpr
    ((value_le_in (by decide) real (Critical.move g s mem)).trans (d _ (mem _)))
  have o := s.rel _ mx _ my h.xy 2 (by decide) (by decide) h.right
  refine ⟨_,(lt_add_one _).trans_le (e.ge.trans i),t,_,_,_,
    ⟨_,_,⟨⟨t.trans b,Crown.eps crown,a'.active,a'.rich⟩,a'.ax,a'.xy,a'.high,a'.left,o⟩,
      draw v (rows3 2 (v a)) (fun i u j w => s.mono _ (subE u) _ (subE w)) ?_,d _ mr⟩,
    k _ mr sub _ s,d _ mz⟩
  intro i u m
  exact s.rel _ ma _ (subE u) (ay.trans_le (locE _ u).1) 2 (by decide) (by decide) m

theorem Paint.depth_of (h : Paint n θ a r) (p : Load r d z) (u : z ≤ wall θ)
    (base : ∀ {θ a r}, Paint n θ a r → Grade n θ) : MarkDepth (Grade n) d θ := by
  induction d using WellFoundedLT.induction generalizing θ a r z with
  | ind d ih =>
    rw [MarkDepth]
    refine ⟨base h,?_⟩
    intro e l ξ v
    have b := h.choose_spec.choose_spec.1.zone.bnd
    obtain ⟨z',p',t⟩ := (h.target.allows b p u).lower b (p.small u) l
    obtain ⟨j,i,lt,_,_,_,h',g,k⟩ := h.smaller p' t v
    exact ⟨_,i,lt,ih _ l h' g k⟩

theorem Paint.grade (h : Paint n θ a r) : Grade n θ := by
  induction n generalizing θ a r with
  | zero => exact h.choose_spec.choose_spec.1.universal
  | succ n ih =>
    obtain ⟨x,y,d,s,e⟩ := h
    rw [Strand] at s
    obtain ⟨t,f,l,m⟩ := s
    have p : Paint n θ a t := ⟨x,y,d,f,l.le.trans e⟩
    have v : Extra θ t := ⟨_,l,e,d.zone.rich.up (p.target.lt.trans l) m⟩
    change MarkDepth (Grade n) θ θ
    rw [MarkDepth]
    refine ⟨ih p,?_⟩
    intro j g b u
    obtain ⟨_,w,k⟩ := Allows.lower (d:=θ) (.inl v) d.zone.bnd le_rfl g
    obtain ⟨_,i,lt,_,_,_,r',y',z'⟩ := p.smaller w k u
    exact ⟨_,i,lt,r'.depth_of y' z' (fun h => ih h)⟩

theorem Paint.depth (h : Paint n θ a r) (p : Load r d z) (u : z ≤ wall θ) :
    MarkDepth (Grade n) d θ := h.depth_of p u (fun t => t.grade)


theorem Strand.take {α : Type*} [LinearOrder α] {M : α → Prop} {x y : α}
    (s : Strand M x n y) (l : k ≤ n) : ∃ z, Strand M x k z ∧ z ≤ y := by
  induction l generalizing y with
  | refl => exact ⟨_,s,le_rfl⟩
  | step _ ih =>
    rw [Strand] at s
    obtain ⟨_,t,u,_⟩ := s
    obtain ⟨_,v,h⟩ := ih t
    exact ⟨_,v,h.trans u.le⟩

theorem Seen.chart (h : Seen Q n) (q : Strong Q) :
    ∃ a z, Paint n (idx Q) a z ∧ a ≤ base Q := by
  obtain ⟨R,X,Y,Z,s,lo,l⟩ := h
  obtain ⟨E,_,_,u,v⟩ := l.support O
  refine ⟨_,_,⟨_,_,s.chart lo q,v pos (rows3 2 (pos R)) (fun _ _ _ _ v => Chart.mono Q v) ?_,
      Critical.past _⟩,((Chart.mono Q).monotone lo).trans_eq (Chart.at_put (P:=Q) (n:=0) (zero Q))⟩
  intro i t m
  exact (Chart.exact_rows _ _ (by decide) (by decide)).mpr
    ⟨(s.xy.trans s.yz).le.trans (u _ t).1,m⟩

theorem Paint.take (h : Paint n θ a z) (l : k ≤ n) : ∃ t, Paint k θ a t ∧ t ≤ z := by
  obtain ⟨x,y,d,s,w⟩ := h
  obtain ⟨_,u,v⟩ := s.take l
  exact ⟨_,⟨_,_,d,u,v.trans w⟩,v⟩

theorem Paint.more (h : Paint (n+1) θ a z) :
    ∃ t, Paint n θ a t ∧ t < z ∧ rows3 2 a z := by
  obtain ⟨_,_,d,s,w⟩ := h
  rw [Strand] at s
  obtain ⟨_,f,l,m⟩ := s
  exact ⟨_,⟨_,_,d,f,l.le.trans w⟩,l,m⟩

theorem Paint.extra (h : Paint (n+1) θ a z) :
    ∃ t, Paint n θ a t ∧ Extra θ t := by
  obtain ⟨_,p,l,m⟩ := h.more
  exact ⟨_,p,_,l,h.choose_spec.choose_spec.2.2,p.target.rich.up (p.target.lt.trans l) m⟩

theorem strand_demand (h : Chain R X Y) (lo : R ≤ pt (zero Q))
    (u : Strand (fun t => 2 ≤ level R t) Y n T) (q : Strong Q)
    (p : Packet T d Z) (l : Z < last Q) (b : e < reach Q) :
    ∃ i, e < i ∧ i < reach Q ∧ MarkDepth (Grade n) d i := by
  obtain ⟨S,hs,r⟩ := LineCount.larger q b
  obtain ⟨w,g⟩ := h.src.span hs h.xy (le_last _) h.first h.xy
  obtain ⟨W,v,c⟩ := Critical.moved_load (A:=R) p
  obtain ⟨D,dy,dt,dl,ds⟩ := u.support O
  let F := insert R (insert X (D ∪ (W ∪ Finset.univ.image w.f)))
  have ma : R ∈ F := by simp [F]
  have mx : X ∈ F := by simp [F]
  have md : D ⊆ F := by intro i t; simp [F,t]
  have my := md dy
  have mt := md dt
  have mw : W ⊆ F := by intro i t; simp [F,t]
  have m i : w.f i ∈ F := by simp [F]
  have tl := p.le.trans_lt l
  have yl := u.le.trans_lt tl
  have xl := h.yz.trans yl
  have ay := h.xy.trans h.yz
  have at' := ay.trans_le u.le
  have loc : In R (last Q) F := by
    intro t j
    simp only [F,Finset.mem_insert,Finset.mem_union] at j
    rcases j with rfl|rfl|a|a|a
    · exact ⟨le_rfl,h.src.top⟩
    · exact ⟨h.xy.le,xl⟩
    · exact ⟨ay.le.trans (dl _ a).1,(dl _ a).2.trans_lt tl⟩
    · exact ⟨at'.le.trans (v _ a).1,(v _ a).2.trans_lt l⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
    exact ⟨(g i).1.le,(g i).2.trans xl⟩
  obtain ⟨P,f,t,o,k⟩ := Local.observe h.src.hit ma loc
  have tr := (h.stream lo).trace k ma mx my
  have a : Strong P := ⟨o,_,tr.mark⟩
  have ml := tr.link a
  have v' : Double (idx P) (base P) (label P (f X)) (label P (f Y)) :=
    ⟨home a,ml.ax,ml.xy,ml.high,ml.left,(fit P).2 tr.lt.le (by decide)
      (h.second.trans_eq (k.level_at _ mx _ my).symm)⟩
  have run : Strand (rows3 2 (base P)) (label P (f Y)) n (label P (f T)) := by
    apply ds (fun i => label P (f i))
    · intro i hi j hj lt
      exact (fit P).1 (k.inc _ (md hi) _ (md hj) lt)
    intro i hi level'
    have lt := k.inc _ ma _ (md hi) (ay.trans_le (dl i hi).1)
    rw [k.first] at lt
    apply (fit P).2 lt.le (by decide)
    rw [←k.first,k.level_at _ ma _ (md hi)]
    exact level'
  have th : Paint n (idx P) (base P) (label P (f T)) :=
    ⟨_,_,v',run,((fit P).1.monotone (P.le_top _)).trans_eq (Levels.last _)⟩
  exact ⟨_,r.trans_le (Critical.lowerTrace k w m),Index.reached t,th.depth (c _ _ _ mt mw k)
    (((fit P).1.monotone (P.le_top _)).trans_eq (Levels.last _))⟩

/-- The mark after a tail is read from the same source as the
original pair, but the block now starts at the previous endpoint. -/
theorem tail_last_block (ji : j < i) (plain : Plain (gap j i)) (endMark : Mark Q i)
    (g : Gaps Q θ) (t : Double θ a x y) (yu : y ≤ u) (l : u < z)
    (v : rows3 2 a z) : Block (span j i) a u z := by
  have rich := t.zone.rich.up ((t.ax.trans t.xy).trans (yu.trans_lt l)) v
  have eq : span j i = Separated.gap j i ∪ {i} := by
    ext i
    rw [Separated.mem,Finset.mem_union,in_gap,Finset.mem_singleton]
    grind
  rw [eq]
  apply gap_join plain (by simp) _ rich (g _ _) l le_rfl
  · intro b bz
    refine ⟨fun _ => z,⟨?_⟩,fun _ _ => ⟨bz,le_rfl,fun _ => v⟩⟩
    simp
  intro r hr i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact no_cross plain endMark hr le_rfl

theorem tail_cut (h : Core Q m j) (t : Tail Q j n p) : Separated.Break p := by
  cases n with
  | zero =>
    rw [Tail] at t
    exact t.symm ▸ h.cut
  | succ n =>
    rw [Tail] at t
    obtain ⟨_,_,_,_,_,cut⟩ := t
    exact cut

theorem tail_build (h : Core Q m j) (t : Tail Q j n p) (g : Gaps Q θ) (r : Paint n θ a z) :
    Block (span (zero Q) p) a a z := by
  induction n generalizing p z with
  | zero =>
    obtain ⟨x,y,d,s,_⟩ := r
    rw [Tail] at t
    rw [Strand] at s
    rw [t,s]
    exact h.block g d
  | succ n ih =>
    rw [Tail] at t
    obtain ⟨i,pre,ip,mark,plain,_⟩ := t
    obtain ⟨x,y,d,s,b⟩ := r
    rw [Strand] at s
    obtain ⟨u,last',uz,v⟩ := s
    have done := ih pre ⟨x,y,d,last',uz.le.trans b⟩
    have next := tail_last_block ip plain mark g d last'.le uz v
    have cut := tail_cut h pre
    refine done.join next ((d.ax.trans d.xy).le.trans last'.le) le_rfl uz.le ?_ ?_ ?_
    · intro k
      rw [Separated.mem,Separated.mem,Separated.mem]
      have e : zero Q ≤ i := Nat.zero_le _
      grind
    · intro k w l f
      exact (Separated.mem.mp w).2.trans_lt (Separated.mem.mp f).1
    intro k w l f
    exact cut _ (Separated.mem.mp w).1 (Separated.mem.mp w).2 _ (Separated.mem.mp f).1

theorem tail_read (h : Core Q m j) (t : Tail Q j n p) (q : Strong Q) :
    Paint n (idx Q) (base Q) (label Q p) := by
  induction n generalizing p with
  | zero =>
    rw [Tail] at t
    subst p
    have b := ((fit Q).1.monotone (Q.le_top j)).trans_eq (Levels.last _)
    refine ⟨label Q m,label Q j,⟨home q,(fit Q).1 h.first.1,(fit Q).1 h.lt,b,
      (fit Q).2 h.first.1.le (by decide) h.first.2,(fit Q).2 h.lt.le (by decide) h.second.ge⟩,
      ?_,b⟩
    rw [Strand]
  | succ n ih =>
    rw [Tail] at t
    obtain ⟨i,pre,ip,mark,_,_⟩ := t
    obtain ⟨x,y,d,s,_⟩ := ih pre
    refine ⟨x,y,d,?_,((fit Q).1.monotone (Q.le_top _)).trans_eq (Levels.last _)⟩
    rw [Strand]
    exact ⟨_,s,(fit Q).1 ip,(fit Q).2 mark.1.le (by decide) mark.2⟩

#print axioms tail_cut
#print axioms tail_build
#print axioms tail_read

/-- Copy the same mark over each most recent endpoint. No simultaneous
choice of infinitely many points is required. -/
theorem strand_repeat (v : R < T) (b : T ≤ J) (l : J < Z) (e : 1 ≤ level T Z)
    (mark : 2 ≤ level R J) (below : Y < T) (n : ℕ) :
    ∃ W, Strand (fun r => 2 ≤ level R r) Y n W ∧ W < T := by
  have loc : In T Z {J} := by simpa [In] using And.intro b l
  induction n with
  | zero => exact ⟨Y,by rw [Strand],below⟩
  | succ n ih =>
    obtain ⟨W,h,d⟩ := ih
    obtain ⟨f,g⟩ := Fair.copy (b.trans_lt l) (le_refl T) e
      (fun r => (lt_irrefl _ r).elim) loc {R,W}
    refine ⟨f J,?_,g.below _ (by simp)⟩
    rw [Strand]
    exact ⟨W,h,g.above _ (by simp) d _ (by simp),
      mark.trans (g.pre _ (by simp) v _ (by simp))⟩

theorem strand_after (s : Chain R X Y) (lo : R ≤ pt (zero Q))
    (v : R < T) (b : T ≤ J) (l : J < Z) (e : 1 ≤ level T Z)
    (mark : 2 ≤ level R J) (below : Y < T) : ∀ n, Seen Q n := by
  intro n
  obtain ⟨W,h,_⟩ := strand_repeat v b l e mark below n
  exact ⟨R,X,Y,W,s,lo,h⟩

/-- A crossing edge can first copy the whole pair, or just its
second member. Either way the pair then ends before the edge. -/
theorem strand_cross (s : Chain R X Y) (lo : R ≤ pt (zero Q))
    (v : R < T) (b : T ≤ Y) (l : Y < Z) (e : 1 ≤ level T Z) : ∀ n, Seen Q n := by
  have tz := b.trans_lt l
  rcases le_or_gt T X with k|k
  · have loc : In T Z {X,Y} := by
      intro i h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨k,s.yz.trans l⟩
      rw [Finset.mem_singleton.mp h];exact ⟨b,l⟩
    obtain ⟨f,g⟩ := Fair.copy tz (le_refl T) e (fun r => (lt_irrefl _ r).elim) loc {R}
    have h : Chain R (f X) (f Y) := ⟨s.src,g.above _ (by simp) v _ (by simp),
      g.inc _ (by simp) _ (by simp) s.yz,s.first.trans (g.pre _ (by simp) v _ (by simp)),
      s.second.trans (g.keep _ (by simp) _ (by simp))⟩
    exact strand_after h lo v b l e s.both (g.below _ (by simp))
  have loc : In T Z {Y} := by simpa [In] using And.intro b l
  obtain ⟨f,g⟩ := Fair.copy tz (le_refl T) e (fun r => (lt_irrefl _ r).elim) loc {X}
  have h : Chain R X (f Y) := ⟨s.src,s.xy,g.above _ (by simp) k _ (by simp),s.first,
    s.second.trans (g.pre _ (by simp) k _ (by simp))⟩
  exact strand_after h lo v b l e s.both (g.below _ (by simp))

theorem strand_high (s : Chain R X Y) (lo : R ≤ pt (zero Q)) (g : 3 ≤ level X Y) :
    ∀ n, Seen Q n := by
  have loc : In X Y {X} := by simpa [In] using s.yz
  obtain ⟨f,b⟩ := Fair.copy s.yz (le_refl X) ((by decide : 1 ≤ 2).trans s.second)
    (fun r => (lt_irrefl _ r).elim) loc {R,X}
  have k : 2 ≤ Fair.back X Y X := by simp [Fair.back];omega
  have m := (le_min k (le_min s.second (by rw [diag];decide : 2 ≤ level X X))).trans
    (b.post _ (by simp) _ (by simp) le_rfl)
  have a : Chain R (f X) X := ⟨s.src,b.above _ (by simp) s.xy _ (by simp),b.below _ (by simp),
    s.first.trans (b.pre _ (by simp) s.xy _ (by simp)),m⟩
  exact strand_cross a lo s.xy le_rfl s.yz ((by decide : 1 ≤ 2).trans s.second)

theorem high_all (q : Connected Q) (l : zero Q < i) (w : 3 ≤ Q.rel (zero Q) i) :
    ∀ n, Seen Q n := by
  let p := initial Q
  let x := p.f (zero Q)
  let d := p.f i
  let b := p.f Q.top
  have xd : x < d := p.inc l
  have db : d ≤ b := p.inc.monotone (Q.le_top _)
  have e : 3 ≤ level x d := w.trans (p.rel l)
  have t : 1 ≤ level x b := q.trans (p.rel (l.trans_le (Q.le_top _)))
  have loc : In x d {x} := by simpa [In] using xd
  let F : Finset (Point Q) := {x,d,b}
  obtain ⟨g,k⟩ := Fair.copy xd (le_refl x) ((by decide : 1 ≤ 3).trans e)
    (fun r => (lt_irrefl _ r).elim) loc F
  have zx := k.below x (by simp)
  have back : 2 ≤ Fair.back x d x := by simp [Fair.back];omega
  have m : 2 ≤ level (g x) x := (le_min back (le_min ((by decide : 2 ≤ 3).trans e)
    (by rw [diag];decide))).trans (k.post _ (by simp) _ (by simp [F]) le_rfl)
  have u : 1 ≤ level (g x) b := (le_min ((by decide : 1 ≤ 2).trans back)
    (le_min ((by decide : 1 ≤ 3).trans e) t)).trans
      (k.post _ (by simp) _ (by simp [F]) (xd.le.trans db))
  have r : Room (g x) b := ⟨zx.trans (xd.trans_le db),u,_,zx,xd.le.trans db,m⟩
  have s : Chain (g x) x d :=
    ⟨source_above p zx r,zx,xd,m,(by decide : 2 ≤ 3).trans e⟩
  exact strand_high s zx.le e

/-- Choose the last reachable endpoint. A first new mark after it
would allow one more step, contradicting maximality. -/
theorem tail_complete (C : Core Q m j) (br : ∀ p, j < p → Mark Q p → Separated.Break p) :
    ∃ n, Sealed Q n := by
  let U := Finset.univ.filter (fun p => j ≤ p ∧ ∃ n, Tail Q j n p)
  have start : U.Nonempty := by
    have init : Tail Q j 0 j := by rw [Tail]
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,0,init⟩⟩
  let p := U.max' start
  obtain ⟨le,n,h⟩ := (Finset.mem_filter.mp (Finset.max'_mem U start)).2
  change j ≤ p at le
  change Tail Q j n p at h
  refine ⟨n,m,j,p,C,h,?_⟩
  intro i hi mi
  let V := Finset.univ.filter (fun t => p < t ∧ Mark Q t)
  have next : V.Nonempty := ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Separated.mem.mp hi).1,mi⟩⟩
  let t := V.min' next
  obtain ⟨pt',mt⟩ := (Finset.mem_filter.mp (Finset.min'_mem V next)).2
  change p < t at pt'
  change Mark Q t at mt
  have g : Plain (gap p t) := by
    intro r hr mr
    obtain ⟨pr,rt⟩ := in_gap.mp hr
    exact rt.not_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pr,mr⟩))
  have jt := le.trans_lt pt'
  have ext : Tail Q j (n+1) t := by
    rw [Tail]
    exact ⟨p,h,pt',mt,g,br _ jt mt⟩
  have tU : t ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,jt.le,n+1,ext⟩
  exact pt'.not_ge (Finset.le_max' _ _ tU)

/-- A test on the original finite input. A step ends at j. A crossing
can go past j or past some later mark p, starting anywhere above zero. -/
def Obstacle (Q : Pat 3) :=
  (∃ i, zero Q < i ∧ 3 ≤ Q.rel (zero Q) i) ∨
  ∃ m j, StepAt Q m j ∧ (3 ≤ Q.rel m j ∨
    ∃ p, j ≤ p ∧ Mark Q p ∧ ¬Separated.Break p)

theorem Obstacle.seen (h : Obstacle Q) (q : Strong Q) : ∀ n, Seen Q n := by
  by_cases z : ∃ i, zero Q < i ∧ 3 ≤ Q.rel (zero Q) i
  · obtain ⟨_,l,v⟩ := z
    exact high_all q.1 l v
  have l : Critical.LowStart Q := fun i r => le_of_not_gt fun g => z ⟨i,r,g⟩
  obtain ⟨m,j,t,v⟩ := h.resolve_left z
  have c := t.chain q l
  rcases v with v|⟨p,b,mp,u⟩
  · exact strand_high c le_rfl (v.trans (keep t.2.1.le))
  unfold Separated.Break at u
  push Not at u
  obtain ⟨i,zi,ip,k,pk,e⟩ := u
  have e' : 1 ≤ level (pt i) (pt k) := Nat.le_trans (Nat.pos_of_ne_zero e) (keep (ip.trans pk.le))
  rcases le_or_gt i j with ij|ji
  · exact strand_cross c le_rfl (strong zi) (strong.monotone ij) (strong (b.trans_lt pk)) e'
  exact strand_after c le_rfl (strong zi) (strong.monotone ip) (strong pk) e'
    (mp.2.trans (keep mp.1.le)) (strong ji)

theorem no_obstacle (_q : Strong Q) (t : Turn Q) (no : ¬Obstacle Q) : ∃ n, Sealed Q n := by
  have l : Critical.LowStart Q := fun _ z => le_of_not_gt fun g => no (.inl ⟨_,z,g⟩)
  have any : ∃ m j, StepAt Q m j := by
    rcases t with ⟨_,v,g⟩|⟨m,j,u,e,f⟩
    · exact ((l _ v).not_gt g).elim
    exact ⟨_,_,u,e,f⟩
  let F := Finset.univ.filter (fun j => ∃ m, StepAt Q m j)
  have hd : F.Nonempty := by
    obtain ⟨m,j,p⟩ := any
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,p⟩⟩
  let j := F.min' hd
  obtain ⟨m,h⟩ := (Finset.mem_filter.mp (Finset.min'_mem F hd)).2
  change StepAt Q m j at h
  have bot {r k} (p : StepAt Q r k) : j ≤ k :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,p⟩)
  have br : Separated.Break j := of_not_not fun b => no (.inr ⟨_,_,h,.inr ⟨j,le_rfl,h.mark,b⟩⟩)
  have later : ∀ p, j < p → Mark Q p → Separated.Break p :=
    fun p jp mp => of_not_not fun b => no (.inr ⟨_,_,h,.inr ⟨p,jp.le,mp,b⟩⟩)
  refine tail_complete (m:=m) ⟨l,h.1,h.2.1,le_antisymm (le_of_not_gt fun g =>
    no (.inr ⟨_,_,h,.inl g⟩)) h.2.2,?_,br⟩ later
  intro i k mi ik edge
  have jk : j ≤ k := bot ⟨mi,ik,edge⟩
  have ij : i ≤ j := by
    refine le_of_not_gt fun ji => ?_
    rw [later i ji mi i mi.1 le_rfl k ik] at edge
    omega
  have eq : k = j := by
    refine le_antisymm (le_of_not_gt fun z => ?_) jk
    rw [br i mi.1 ij k z] at edge
    omega
  subst k
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy i m with a|a|a
  · have p : StepAt Q i m :=
      ⟨mi,a,(le_min edge (Nat.le_succ_of_le h.2.2)).trans (Q.respect a.le h.2.1.le)⟩
    exact (h.2.1.not_ge (bot p)).elim
  · exact a
  have p : StepAt Q m i :=
    ⟨h.1,a,(le_min h.2.2 (Nat.le_succ_of_le edge)).trans (Q.respect a.le ik.le)⟩
  exact (ik.not_ge (bot p)).elim


theorem split_all (q : Strong Q) (t : Turn Q) : (∀ n, Seen Q n) ∨ ∃ n, Sealed Q n := by
  by_cases h : Obstacle Q
  · exact .inl (h.seen q)
  exact .inr (no_obstacle q t h)

#print axioms high_all
#print axioms split_all


theorem strand_grade (s : Chain R X Y) (lo : R ≤ pt (zero Q))
    (u : Strand (fun t => 2 ≤ level R t) Y n T) (q : Strong Q) : Grade n (reach Q) := by
  induction n generalizing T with
  | zero => exact s.universal q
  | succ n ih =>
    rw [Strand] at u
    obtain ⟨Z,k,l,m⟩ := u
    change MarkDepth (Grade n) (reach Q) (reach Q)
    rw [MarkDepth]
    refine ⟨ih k,?_⟩
    intro e v b t
    obtain ⟨S,g,w⟩ := Index.below.mp v
    obtain ⟨p,a⟩ := s.src.span g (((s.xy.trans s.yz).trans_le k.le).trans l) (le_last _) m l
    obtain ⟨i,r,z,h⟩ := strand_demand s lo k q (.full p (a _).1)
      ((a _).2.trans_le (le_last _)) t
    exact ⟨_,r,z,markDepth_mono h (w.trans le_add_self)⟩

theorem tail_fair (_h : Core Q m j) (t : Tail Q j n p) :
    Strand (fun r => 2 ≤ level (pt (zero Q)) r) (pt j) n (pt p) := by
  induction n generalizing p with
  | zero => rw [Tail] at t;rw [Strand,t]
  | succ n ih =>
    rw [Tail] at t
    obtain ⟨_,a,l,m,_⟩ := t
    rw [Strand]
    exact ⟨_,ih a,strong l,m.2.trans (keep m.1.le)⟩

theorem tail_demand (h : Core Q m j) (t : Tail Q j n p) (q : Strong Q) (s : Small Q) :
    MarkDepth (Grade n) (cost (span p Q.top)) (reach Q) := by
  have b : StepAt Q m j := ⟨h.first,h.lt,h.second.ge⟩
  have c := b.chain q h.low
  have f := tail_fair h t
  rw [MarkDepth]
  refine ⟨strand_grade c le_rfl f q,?_⟩
  intro e l u v
  obtain ⟨_,_,i,_,w,z⟩ := (Separated.content s (Q.le_top p)).2 e l
  obtain ⟨_,a,r,y⟩ := strand_demand c le_rfl f q w z v
  exact ⟨_,a,r,markDepth_mono y i⟩

theorem assemble (h : Core Q m j) (t : Tail Q j n p) (g : Gaps Q θ)
    (r : Paint n θ a z) (s : Block (span p Q.top) a z (wall θ)) :
    ∃ f, FitsIn rows3 Q f ∧ f (zero Q)=a ∧ f Q.top ≤ wall θ :=
  (Separated.join_tail (tail_cut h t) (tail_build h t g r) s r.target.lt.le
    r.choose_spec.choose_spec.2.2).produceLow h.low r.choose_spec.choose_spec.1.zone.act.le r.choose_spec.choose_spec.1.zone.act

theorem upper (h : Core Q m j) (t : Tail Q j n p) (v : Plain (span p Q.top)) (g : Gaps Q θ)
    (r : Paint n θ a z) (s : Allows θ z (cost (span p Q.top)))
    (l : cost (span p Q.top) < θ) : idx Q ≤ θ := by
  obtain ⟨_,f,_,u⟩ := assemble h t g r (s.place l v a)
  exact (Index.stable _ r.choose_spec.choose_spec.1.zone.bnd).mpr ((value_le_in (by decide) real f).trans u)


theorem available_all (b : θ < bound) (r : MarkDepth (Grade n) d θ) :
    ∃ a z, Paint n θ a z ∧ Allows θ z d := by
  induction θ using WellFoundedLT.induction generalizing n d with
  | ind θ ih =>
    obtain ⟨Q,rfl,s⟩ := Critical.short b
    have e : Grade n (idx Q) := markDepth_mark r
    obtain ⟨q,t⟩ := turn_short s e.univ
    rcases split_all q t with u|⟨k,m,j,p,h,f,l⟩
    · obtain ⟨_,_,h,_⟩ := (u (n+1)).chart q
      obtain ⟨_,v,w⟩ := h.extra
      exact ⟨_,_,v,.inl w⟩
    have x := tail_read h f q
    rcases lt_trichotomy n k with i|i|i
    · obtain ⟨_,v,_⟩ := x.take (Nat.succ_le_iff.mpr i)
      obtain ⟨_,w,y⟩ := v.extra
      exact ⟨_,_,w,.inl y⟩
    · subst k
      have a : cost (span p Q.top) < idx Q := short_cost s q Separated.zero_out
      rcases le_or_gt d (cost (span p Q.top)) with v|v
      · exact ⟨_,_,x,(x.target.allows b (Critical.load_label p) le_rfl).mono v (a.trans b)⟩
      obtain ⟨_,v',w⟩ := (gaps_idx q).limit
      obtain ⟨_,j',g,y⟩ := markDepth_cofinal r v (max_lt v' a)
      obtain ⟨_,_,z,k'⟩ := ih _ g (g.trans b) y
      exact (g.not_ge (upper h f l (w _ (max_lt_iff.mp j').1) z k' (max_lt_iff.mp j').2)).elim
    have r' : MarkDepth (Grade k) (idx Q) (idx Q) := e.mono (Nat.succ_le_iff.mpr i)
    have a : cost (span p Q.top) < idx Q := short_cost s q Separated.zero_out
    obtain ⟨_,v,w⟩ := (gaps_idx q).limit
    obtain ⟨_,j',g,y⟩ := markDepth_cofinal r' a (max_lt v a)
    obtain ⟨_,_,z,k'⟩ := ih _ g (g.trans b) y
    exact (g.not_ge (upper h f l (w _ (max_lt_iff.mp j').1) z k' (max_lt_iff.mp j').2)).elim

theorem tail_required (h : Core Q m j) (t : Tail Q j n p) (v : Plain (span p Q.top))
    (q : Strong Q) (s : Small Q) (r : Grade (n+1) (idx Q)) :
    cost (span p Q.top) = idx Q := by
  refine ((Separated.span_cost q s).trans (Index.ceiling _)).eq_or_lt.resolve_right ?_
  intro l
  change MarkDepth (Grade n) (idx Q) (idx Q) at r
  obtain ⟨_,g,w⟩ := (gaps_idx q).limit
  obtain ⟨i,a,b,y⟩ := markDepth_cofinal r l (max_lt g l)
  obtain ⟨_,_,z,x⟩ := available_all (b.trans (idx_lt _)) y
  exact b.not_ge (upper h t v (w _ (max_lt_iff.mp a).1) z x (max_lt_iff.mp a).2)

#print axioms available_all
#print axioms strand_grade
#print axioms tail_demand

theorem paint_reflect {w : O} (p : Paint n θ a z) (l : z < w) (m : rows3 2 a w) (u : b < a) :
    ∃ a' z', b < a' ∧ z' < a ∧ Paint n θ a' z' := by
  obtain ⟨x,y,d,s,_⟩ := p
  obtain ⟨F,fy,fz,loc,copy⟩ := s.support O
  let G := insert a (insert x F)
  have sub : F ⊆ G := by intro i h; simp [G,h]
  have ga : a ∈ G := by simp [G]
  have gx : x ∈ G := by simp [G]
  have ay := d.ax.trans d.xy
  have yw := s.le.trans_lt l
  have good : ∀ i ∈ G, a ≤ i ∧ i < w := by
    intro i gi
    simp only [G,Finset.mem_insert] at gi
    rcases gi with rfl|rfl|fi
    · exact ⟨le_rfl,ay.trans yw⟩
    · exact ⟨d.ax.le,d.xy.trans yw⟩
    exact ⟨ay.le.trans (loc _ fi).1,(loc _ fi).2.trans_lt l⟩
  obtain ⟨f,v,h,_,q⟩ := reflectSet (ay.trans yw) (by decide : 1 ≤ 2) (by decide) m u u G ga good
  have first := q (by decide) _ ga (Critical.down m)
  refine ⟨f a,f z,(h _ ga).1,(h _ (sub fz)).2,f x,f y,?_,?_,
    (h _ (sub fz)).2.le.trans d.zone.act.le⟩
  · exact ⟨⟨d.zone.bnd,d.zone.eps,d.zone.act.back first,d.zone.rich.back (h _ ga).2 first⟩,
      v.1 _ ga _ gx d.ax,v.1 _ gx _ (sub fy) d.xy,(h _ (sub fy)).2.le.trans d.zone.act.le,
      v.rel _ ga _ gx d.ax 2 (by decide) (by decide) d.left,
      v.rel _ gx _ (sub fy) d.xy 2 (by decide) (by decide) d.right⟩
  exact copy f (rows3 2 (f a)) (fun _ i _ j => v.1 _ (sub i) _ (sub j)) fun _ i r =>
    v.rel _ ga _ (sub i) (ay.trans_le (loc _ i).1) 2 (by decide) (by decide) r


def GateAt (n : ℕ) (θ v : O) :=
  Gate θ v ∧ ∀ b < v, ∃ a z, b < a ∧ z < v ∧ Paint n θ a z

theorem paint_gate (_q : Strong Q) (h : Paint (n+1) (idx Q) a z) (l : a ≤ base Q) :
    Flexible Q (idx Q) (GateAt n) := by
  obtain ⟨_,t,u,v⟩ := h.more
  have d := t.choose_spec.choose_spec.1
  exact ⟨_,d.door,⟨d.gate,fun _ k => paint_reflect t u v k⟩,fun _ b =>
    ⟨_,fit Q,b.trans_le l,(Levels.last _).le⟩⟩

theorem pass (h : Core Q m j) (t : Tail Q j k p) (r : Plain (span p Q.top)) (l : k ≤ n)
    (q : Strong Q) (c : Crown (reach Q)) (ih : Inherit Q (reach Q) (GateAt n))
    (e : cost (span p Q.top) = reach Q) : Flexible Q (reach Q) (GateAt n) := by
  obtain ⟨v,u,g,b⟩ := ih.span c r e
  refine ⟨v,u,g,?_⟩
  intro a x
  obtain ⟨_,_,w,r',z⟩ := g.2 _ x
  obtain ⟨_,d,o⟩ := z.take l
  obtain ⟨_,f,f0,hf⟩ := assemble h t (gaps q) d (b _ _ (o.trans_lt r'))
  exact ⟨_,f,w.trans_eq f0.symm,hf⟩

theorem flexible_at (h : Grade (n+1) (idx Q)) (s : Small Q) (u : HAt Q) :
    Flexible Q (idx Q) (GateAt n) := by
  induction Q using (measure (@Pat.size 3)).wf.induction with
  | h Q ih =>
    have c := h.univ.crown (idx_lt Q)
    have v : Inherit Q (idx Q) (GateAt n) := by
      intro P l d e
      rw [←e]
      exact ih P l (e.symm ▸ h) (fun _ a b => s _ (a.trans l) (d.trans b)) (s _ l d)
    rcases last_component (by decide) Q with conn|⟨p,l,g,_⟩
    swap
    · exact Critical.after_split l g (v.tail l (c.split_eq l g))
    by_cases q : Strong Q
    · have eq := (Index.ceiling Q).antisymm (Index.success.mp u)
      by_cases r : Turn Q
      · rcases split_all q r with y|⟨k,m,j,p,z,t,f⟩
        · obtain ⟨_,_,a,b⟩ := (y (n+1)).chart q
          exact paint_gate q a b
        rcases le_or_gt k n with l|l
        · have a := tail_required z t f q s (h.mono (Nat.succ_le_succ l))
          rw [←eq] at v c a ⊢
          exact pass z t f l q c v a
        obtain ⟨_,a,_⟩ := (tail_read z t q).take (Nat.succ_le_iff.mpr l)
        exact paint_gate q a le_rfl
      obtain ⟨_,_,t⟩ := form q
      have f := t.full q s r h.univ eq
      rw [←eq] at v c ⊢
      exact f.pass (fun g => g.1) q s r c v
    have low : ∀ i, zero Q < i → Q.rel (zero Q) i ≤ 1 :=
      fun _ a => le_of_not_gt fun b => q ⟨conn,_,a,b⟩
    exact Critical.after_weak c.big low (v.tail (p:=second c.big)
      Nat.zero_lt_one (c.weak_eq c.big low))

theorem sealed_cofinal (h : Sealed Q n) (q : Strong Q) (s : Small Q) : HAt Q := by
  obtain ⟨m,j,p,b,t,f⟩ := h
  have r := tail_demand b t q s
  have k : cost (span p Q.top) ≤ reach Q := Separated.span_cost q s
  apply Index.success.mpr
  rcases k.eq_or_lt with e|l
  · rw [e] at r
    change Grade (n+1) (reach Q) at r
    have v : Inherit Q (reach Q) (GateAt n) := by
      intro P u d a
      rw [←a]
      exact flexible_at (a.symm ▸ r) (fun _ i g => s _ (i.trans u) (d.trans g)) (s _ u d)
    have c := r.univ.crown (Index.small Q)
    exact (Index.stable _ (Index.small _)).mpr (pass b t f le_rfl q c v e).le
  obtain ⟨_,_,y,v⟩ := available_all (Index.small Q) r
  exact upper b t f (gaps q) y v l

theorem bad_all (q : Strong Q) (s : Small Q) (b : ¬HAt Q) : ∀ n, Seen Q n := by
  rcases split_all q (bad_turn q s b) with h|⟨_,p⟩
  · exact h
  exact (b (sealed_cofinal p q s)).elim

theorem all_reduction : H 3 ↔
    ∀ Q : Pat 3, Strong Q → Small Q → Turn Q → (∀ n, Seen Q n) → HAt Q := by
  rw [reduction]
  exact ⟨fun h _ q s t _ => h _ q s t,fun h _ q s t =>
    of_not_not fun b => b (h _ q s t (bad_all q s b))⟩

#print axioms flexible_at
#print axioms sealed_cofinal
#print axioms all_reduction


theorem grade_iff (b : θ < bound) :
    Grade n θ ↔ ∃ a z, Paint n θ a z := by
  constructor
  · intro h
    have r : MarkDepth (Grade n) 0 θ := by
      rw [MarkDepth]
      exact ⟨h,fun _ v => (not_lt_zero v).elim⟩
    obtain ⟨_,_,t,_⟩ := available_all b r
    exact ⟨_,_,t⟩
  rintro ⟨_,_,t⟩
  exact t.grade

theorem depth_iff (b : θ < bound) (l : d ≤ θ) :
    MarkDepth (Grade n) d θ ↔ ∃ a z, Paint n θ a z ∧ Allows θ z d := by
  refine ⟨available_all b,?_⟩
  rintro ⟨a,z,h,e⟩
  rcases e with m|⟨m,u⟩
  · rw [MarkDepth]
    refine ⟨h.grade,?_⟩
    intro e v ξ w
    obtain ⟨_,p,t⟩ := Allows.lower (d:=d) (.inl m) b l v
    obtain ⟨_,j,r,_,_,_,k,y,f⟩ := h.smaller p t w
    exact ⟨_,j,r,k.depth y f⟩
  exact h.depth (m.load (l.trans_lt b)) u

def OmegaGrade (θ : O) := ∀ n, Grade n θ

theorem bad_omega (q : Strong Q) (s : Small Q) (b : ¬HAt Q) :
    OmegaGrade (reach Q) ∧ OmegaGrade (idx Q) := by
  have a := bad_all q s b
  constructor
  · intro n
    obtain ⟨_,_,_,_,h,l,t⟩ := a n
    exact strand_grade h l t q
  intro n
  obtain ⟨_,_,p,_⟩ := (a n).chart q
  exact p.grade

def Above (M : O → Prop) (θ : O) :=
  canonicalAnswer 2 < θ ∧ θ < bound ∧ M θ

theorem seed : Above OmegaGrade (idx (Nest.test 1)) := by
  have q : Strong (Nest.test 1) :=
    ⟨by unfold Connected;decide,(Nest.test 1).top,by decide,by decide⟩
  have h := high_all q.1 (i:=(Nest.test 1).top) (by decide) (by decide)
  refine ⟨Separated.nest_seed.symm.trans_lt
      (idx_lt_iff.mpr (Nest.increasing Nat.zero_lt_one)),idx_lt _,?_⟩
  intro n
  obtain ⟨_,_,p,_⟩ := (h n).chart q
  exact p.grade

theorem first_of (M : O → Prop) (u : ∀ i, OmegaGrade i → M i) :
    ∃ i, IsLeast {j | Above M j} i := by
  obtain ⟨i,h,m⟩ := (wellFounded_lt (α:=O)).has_min {j | Above M j}
    ⟨_,seed.1,seed.2.1,u _ seed.2.2⟩
  exact ⟨_,h,fun _ e => le_of_not_gt (m _ e)⟩

def startAt (n : ℕ) := Classical.choose (first_of (Grade n) (fun _ h => h n))
def startOmega := Classical.choose (first_of OmegaGrade (fun _ h => h))

theorem least_at (n : ℕ) : IsLeast {j | Above (Grade n) j} (startAt n) :=
  Classical.choose_spec (first_of (Grade n) (fun _ h => h n))

theorem least_omega : IsLeast {j | Above OmegaGrade j} startOmega :=
  Classical.choose_spec (first_of OmegaGrade (fun _ h => h))

theorem strict : StrictMono startAt := by
  apply strictMono_nat_of_lt_succ
  intro n
  have g : Above (Grade (n+1)) (startAt (n+1)) := (least_at _).1
  have p := g.2.2.univ.crown g.2.1
  have d : MarkDepth (Grade n) (startAt (n+1)) (startAt (n+1)) := g.2.2
  obtain ⟨_,v,l,u⟩ := markDepth_cofinal d p.pos g.1
  exact ((least_at n).2 ⟨v,l.trans g.2.1,markDepth_mark u⟩).trans_lt l

theorem below_omega (n : ℕ) : startAt n < startOmega :=
  (strict (Nat.lt_succ_self n)).trans_le ((least_at _).2
    ⟨least_omega.1.1,least_omega.1.2.1,least_omega.1.2.2 (n+1)⟩)

theorem pair_eq : startAt 1 = pairFloor :=
  le_antisymm ((least_at 1).2 pair_at) (pair_min.2 (least_at 1).1)

theorem longer : pairFloor < startOmega := pair_eq ▸ below_omega 1

theorem omega_interval : Critical.Verified startOmega := by
  refine ⟨least_omega.1.2.1,?_⟩
  intro Q b
  obtain ⟨P,d,t,q,s,_⟩ := failure b
  exact (least_omega.2 ⟨Separated.edge_below t,Index.small _,(bad_omega q s t).1⟩).trans
    (Separated.monotone d)

theorem through_omega (h : idx Q ≤ startOmega) : HAt Q := omega_interval.through h

theorem omega_agreement (Q : Pat 3) :
    min (depth Q) startOmega = min (idx Q) startOmega :=
  omega_interval.agree Q le_rfl

theorem omega_height : startOmega < heightRules 3 := omega_interval.height

#print axioms grade_iff
#print axioms depth_iff
#print axioms bad_omega
#print axioms strict
#print axioms below_omega
#print axioms longer
#print axioms omega_interval
#print axioms through_omega
#print axioms omega_agreement
#print axioms omega_height

theorem bad_obstacle (q : Strong Q) (s : Small Q) (b : ¬HAt Q) : Obstacle Q := by
  by_contra no
  obtain ⟨_,h⟩ := no_obstacle q (bad_turn q s b) no
  exact b (sealed_cofinal h q s)

theorem finite_reduction : H 3 ↔
    ∀ Q : Pat 3, Strong Q → Small Q → Obstacle Q → HAt Q := by
  constructor
  · intro h Q q s _
    exact fun _ => h _ _
  rw [reduction]
  exact fun h _ q s _ => of_not_not fun b => b (h _ q s (bad_obstacle q s b))

theorem obstacle_short (s : Critical.Short Q) (h : OmegaGrade (idx Q)) :
    Strong Q ∧ Obstacle Q := by
  obtain ⟨q,t⟩ := turn_short s (h 0)
  refine ⟨q,?_⟩
  by_contra no
  obtain ⟨n,m,j,p,c,f,l⟩ := no_obstacle q t no
  have r : MarkDepth (Grade n) (idx Q) (idx Q) := h (n+1)
  have a : cost (span p Q.top) < idx Q := short_cost s q Separated.zero_out
  obtain ⟨_,v,w⟩ := (gaps_idx q).limit
  obtain ⟨_,j',g,y⟩ := markDepth_cofinal r a (max_lt v a)
  obtain ⟨_,_,z,k'⟩ := available_all (g.trans (idx_lt _)) y
  exact g.not_ge (upper c f l (w _ (max_lt_iff.mp j').1) z k' (max_lt_iff.mp j').2)

theorem omega_iff (b : θ < bound) :
    OmegaGrade θ ↔ ∃ P : Pat 3, idx P = θ ∧ Strong P ∧ Obstacle P := by
  constructor
  · intro h
    obtain ⟨P,rfl,s⟩ := Critical.short b
    exact ⟨P,rfl,obstacle_short s h⟩
  rintro ⟨P,rfl,q,o⟩ n
  obtain ⟨_,_,p,_⟩ := (o.seen q n).chart q
  exact p.grade

theorem first_obstacle : IsLeast
    {i | canonicalAnswer 2 < i ∧ ∃ P : Pat 3, idx P = i ∧ Strong P ∧ Obstacle P} startOmega := by
  refine ⟨⟨least_omega.1.1,(omega_iff least_omega.1.2.1).mp least_omega.1.2.2⟩,?_⟩
  rintro i ⟨v,P,rfl,q,o⟩
  exact least_omega.2 ⟨v,idx_lt _,(omega_iff (idx_lt _)).mpr ⟨P,rfl,q,o⟩⟩

#print axioms finite_reduction
#print axioms obstacle_short
#print axioms omega_iff
#print axioms first_obstacle

theorem omega_collision (b : ¬H 3) :
    ∃ P Q : Pat 3, Collision P Q ∧ Strong Q ∧ Small Q ∧ Obstacle Q ∧
      OmegaGrade (idx P) ∧ OmegaGrade (idx Q) ∧ OmegaGrade (depth Q) := by
  obtain ⟨P,Q,w,q,s,_⟩ := Critical.collision b
  obtain ⟨u,v⟩ := bad_omega q s w.bad
  rw [Index.at_failure w] at u
  exact ⟨_,_,w,q,s,bad_obstacle q s w.bad,u,v,by rw [w.right_rank];exact u⟩

#print axioms pair_eq
#print axioms omega_collision

/-! The new threshold is precisely the supremum of the successive stages. -/
theorem omega_closed (p : 0 < θ)
    (r : ∀ n : ℕ, ∀ b < θ, ∃ i, b < i ∧ i < θ ∧ Grade n i) : OmegaGrade θ := by
  have lim : Order.IsSuccLimit θ := by
    rw [Order.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨not_isMin_of_lt p,?_⟩
    intro b l
    obtain ⟨_,v,t,_⟩ := r 0 _ l
    exact (Order.succ_le_of_lt v).trans_lt t
  have eps : ω ^ θ = θ := by
    refine le_antisymm (((isNormal_opow one_lt_omega0).le_iff_forall_le lim).mpr ?_)
      (Ordinal.right_le_opow θ one_lt_omega0)
    intro b l
    obtain ⟨_,v,t,h⟩ := r 0 _ l
    exact ((opow_le_opow_right omega0_pos v.le).trans_eq
      (h.univ .nil trivial).eps).trans t.le
  intro n
  induction n with
  | zero =>
    change Universal θ
    intro A _
    apply introGrade eps
    intro B v u _ d g b l
    have m := (Word.valid p).mp v
    obtain ⟨i,e,t,h⟩ := r 0 _ (max_lt m (max_lt g l))
    obtain ⟨a,k⟩ := max_lt_iff.mp e
    have f := (Word.valid (A:=B) (zero_le.trans_lt a)).mpr a
    exact ⟨i,(max_lt_iff.mp k).2,t,markDepth_mono (h.univ.depth f u) (max_lt_iff.mp k).1.le⟩
  | succ n ih =>
    change MarkDepth (Grade n) θ θ
    rw [MarkDepth]
    refine ⟨ih,?_⟩
    intro d g b l
    obtain ⟨i,e,t,h⟩ := r (n+1) _ (max_lt g l)
    have f : MarkDepth (Grade n) i i := h
    exact ⟨i,(max_lt_iff.mp e).2,t,markDepth_mono f (max_lt_iff.mp e).1.le⟩

theorem omega_lub : IsLUB (Set.range startAt) startOmega := by
  have u : startOmega ∈ upperBounds (Set.range startAt) := by
    rintro _ ⟨n,rfl⟩
    exact (below_omega _).le
  obtain ⟨θ,v,w⟩ := (wellFounded_lt (α:=O)).has_min
    (upperBounds (Set.range startAt)) ⟨_,u⟩
  have least : IsLUB (Set.range startAt) θ := ⟨v,fun _ h => le_of_not_gt (w _ h)⟩
  have l (n : ℕ) : startAt n < θ :=
    (strict (Nat.lt_succ_self n)).trans_le (v (Set.mem_range_self _))
  have high := (least_at 0).1.1.trans (l 0)
  have h : OmegaGrade θ := by
    apply omega_closed (zero_le.trans_lt high)
    intro n b k
    have a : ∃ m, b < startAt m := by
      by_contra! z
      exact k.not_ge (least.2 (by rintro _ ⟨m,rfl⟩;exact z m))
    obtain ⟨m,r⟩ := a
    exact ⟨_,r.trans_le (strict.monotone (le_max_left m n)),l _,
      (least_at _).1.2.2.mono (le_max_right m n)⟩
  have e : θ = startOmega := (least.2 u).antisymm
    (least_omega.2 ⟨high,(least.2 u).trans_lt least_omega.1.2.1,h⟩)
  exact e ▸ least

#print axioms omega_closed
#print axioms omega_lub


end Iterated
end Interior
end Marked
end
end LogicUnity.CrossRepo.CofinalRules

