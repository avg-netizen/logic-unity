import LogicUnity.CrossRepo.BOPathRoute

/-!
# The exact first strict step

Count M calls on the literal route. The first step after the neutral
prefix is determined by the data, including its complete raw input.
All indices are bounded by the largest target entry.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


def neutral : Pat → List ℕ → ℕ
  | _,[] => 0
  | P,i::zs => if Raw.case P = .M then 1 + neutral ((rawStep P i).getD P) zs else 0

def Flat (P : Pat) (a : O) (n : ℕ) : Prop := ∀ j, j ≤ n →
    ∃ Q, walk rawStep P (List.replicate j 0) = some Q ∧ HasRankRaw Q a ∧
      (j < n → Raw.case Q = .M)

theorem Flat.extend (f : Flat Q a n) (r : HasRankRaw P a)
    (tag : Raw.case P = .M) (e : rawStep P 0 = some Q) : Flat P a (1+n) := by
  intro j h
  cases j with
  | zero => exact ⟨P,rfl,r,fun _ => tag⟩
  | succ j =>
    obtain ⟨D,w,t,u⟩ := f j (by omega)
    exact ⟨D,by simp [List.replicate_succ,walk,e,w],t,fun l => u (by omega)⟩

def First (P U : Pat) (a b : O) (zs : List ℕ) (n : ℕ) : Prop :=
  Flat P a n ∧ ∃ i js Q R c,
    zs = List.replicate n 0 ++ i::js ∧
    walk rawStep P (List.replicate n 0) = some Q ∧ HasRankRaw Q a ∧ Raw.case Q ≠ .M ∧
    rawStep Q i = some R ∧ HasRankRaw R c ∧ b ≤ c ∧ c < a ∧ walk rawStep R js = some U

theorem first (p : Root P) (w : walk rawStep P zs = some U)
    (r : HasRankRaw P a) (t : HasRankRaw U b) (lt : b < a) :
    First P U a b zs (neutral P zs) := by
  induction zs generalizing P with
  | nil =>
    have eq : P = U := Option.some.inj w
    subst U
    exact (lt.ne (hasRankRaw_unique t r)).elim
  | cons i js ih =>
    obtain ⟨Q,e,v⟩ := Option.bind_eq_some_iff.mp w
    have q := p.child e
    obtain ⟨c,u⟩ := q.ranked
    by_cases tag : Raw.case P = .M
    · have h : i=0 ∧ c=a := by
        rcases p.decrease e r u with y|y|y
        · exact y.2
        · rw [tag] at y; cases y.1
        · rw [tag] at y; cases y.1
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨f,j,ks,D,R,d,eq,g,k,m,z,o,l,b',w'⟩ := ih q v u
      simp only [neutral,if_pos tag,e,Option.getD_some]
      exact ⟨f.extend r tag e,j,ks,D,R,d,
        by rw [Nat.add_comm 1,List.replicate_succ,List.cons_append]; exact congrArg (0 :: ·) eq,
        by rw [Nat.add_comm 1,List.replicate_succ];simp [walk,e,g],
        k,m,z,o,l,b',w'⟩
    · simp only [neutral,if_neg tag]
      refine ⟨?_,i,js,P,Q,c,rfl,rfl,r,tag,e,u,Result.le (xs:=js) ⟨_,v,t⟩ u,
        (p.strict_iff e r u).mpr tag,v⟩
      intro j h
      have e : j=0 := by omega
      subst j
      exact ⟨P,rfl,r,by omega⟩

theorem First.unique {T : Pat} (f : First P U a b zs n)
    (g : First P T a x xs k) : n = k := by
  have le {T V : Pat} {u v : O} {is js : List ℕ} {i j : ℕ} (d : First P T a u is i)
      (e : First P V a v js j) : j ≤ i := by
    obtain ⟨_,_,_,A,_,_,_,w,_,h,_⟩ := d
    by_contra! l
    obtain ⟨D,w',_,m⟩ := e.1 i l.le
    have eq := Option.some.inj (w.symm.trans w')
    exact h (eq.symm ▸ m l)
  exact le_antisymm (le g f) (le f g)

theorem down_spec (p : Root P) (wx : walk rawStep P xs = some R)
    (wy : walk rawStep P ys = some U) (r : HasRankRaw R a) (t : HasRankRaw U b) :
    (descend P p xs ys = none ↔ a ≤ b) ∧
    ∀ zs, descend P p xs ys = some zs →
      walk rawStep R zs = some U ∧ bound zs ≤ bound ys ∧
        First R U a b zs (neutral R zs) := by
  have g := earlier_iff p (show Result P ys b from ⟨_,wy,t⟩) (show Result P xs a from ⟨_,wx,r⟩)
  unfold descend
  split
  · rename_i V W h k
    have e := Option.some.inj (wx.symm.trans h)
    have f := Option.some.inj (wy.symm.trans k)
    subst V W
    split
    · rename_i c
      have lt := g.mp c
      simp only [reduceCtorEq,false_iff,not_le,Option.some.injEq]
      refine ⟨lt,?_⟩
      rintro _ rfl
      obtain ⟨w,_,l,_⟩ := route_spec p wx wy c
      exact ⟨w,l,first (p.reached (ConeDownJointStack.walk_iff.mp ⟨_,wx⟩)) w r t lt⟩
    · rename_i c
      simp [not_lt.mp (mt g.mpr c)]
  · simp_all

theorem boDown_spec (wx : walk rawStep Named.bo xs = some R)
    (wy : walk rawStep Named.bo ys = some U) (r : HasRankRaw R a) (t : HasRankRaw U b) :
    (boDown xs ys = none ↔ a ≤ b) ∧
    ∀ zs, boDown xs ys = some zs →
      walk rawStep R zs = some U ∧ bound zs ≤ bound ys ∧
        First R U a b zs (neutral R zs) := down_spec bo wx wy r t


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.first
#print axioms LogicUnity.CrossRepo.BOPath.First.unique
#print axioms LogicUnity.CrossRepo.BOPath.down_spec
#print axioms LogicUnity.CrossRepo.BOPath.boDown_spec

