import LogicUnity.CrossRepo.RawRelativeClosure
import LogicUnity.Lanes.AstraA7.Floor

/-! Live addresses below the five-row limit. A W6 row pointing to j
closes links and levels ending at or above j. It leaves j itself
available as a target. A pair can only occur immediately after its root. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableCopy RawMacroLeaves

abbrev R := Row × ℕ
def w4 (x y k : ℕ) : R := ([x,y,k,k+1],1)
def w5 (x y z k : ℕ) : R := ([x,y,z,k,k+1],2)
def w6 (x y z j k : ℕ) : R := ([x,y,z,j,k,k+1],3)
def w7 (x y z i : ℕ) : R := ([x,y,z,i,i+1,i+2,i+3],3)

def gate (r : R) : ℕ := if r.1.length = 6 then fromEnd r.1 3 else fromEnd r.1 2
def High (n : ℕ) (B : Pat) := ∀ r ∈ B, n ≤ gate r

/-- A link can be used for a W4 entry, a level for a W5 or W6,
and an aim for the fourth name of a W6. -/
inductive Key where
  | link (x y : ℕ)
  | level (x y z : ℕ)
  | aim (j : ℕ)

def Key.endAt : Key → ℕ
  | .link _ y => y
  | .level _ _ z => z
  | .aim j => j

def Key.bound : Key → ℕ
  | .link _ y => y+1
  | .level _ _ z => z+1
  | .aim j => j

def Key.rename (f : ℕ → ℕ) : Key → Key
  | .link x y => .link (f x) (f y)
  | .level x y z => .level (f x) (f y) (f z)
  | .aim j => .aim (f j)

def Key.onNames (S : ℕ → Prop) : Key → Prop
  | .link x y => S x ∧ S y
  | .level x y z => S x ∧ S y ∧ S z
  | .aim j => S j

/-- Evidence that a four-entry row is an entry, as opposed to a pair. -/
def Points (H : Pat) (x y : ℕ) : Prop :=
  ∃ a b c, w6 a b c x y ∈ H

inductive Born (H : Pat) : R → Key → Prop
  | base : Born H (w4 0 1 2) (.level 0 1 2)
  | entry {x y k} : Points H x y → Born H (w4 x y k) (.level x y k)
  | start {x y k} : Points H x y → Born H (w4 x y k) (.aim k)
  | root {x y z k} : Born H (w5 x y z k) (.aim k)
  | node {x y z j k} : Born H (w6 x y z j k) (.aim k)
  | edge {x y z j k} : Born H (w6 x y z j k) (.link j k)

/-- A key was introduced at its last address and survived every
subsequent gate. The bound on links and levels is strict at a W6
pointer. The bound on aims allows equality. -/
def Live (P : Pat) (a : Key) : Prop :=
  ∃ H r B, P = H ++ [r] ++ B ∧ H.length+1 = a.endAt ∧ Born H r a ∧ High a.bound B

def LastRoot (P : Pat) (z i : ℕ) : Prop := ∃ H x y, P = H ++ [w5 x y z i]

inductive Line (P : Pat) : R → Prop
  | entry {x y k} : P.length+1=k → Live P (.link x y) → Line P (w4 x y k)
  | root {x y z k} : P.length+1=k → Live P (.level x y z) → Line P (w5 x y z k)
  | node {x y z j k} : P.length+1=k → Live P (.level x y z) → z<j →
      Live P (.aim j) → Line P (w6 x y z j k)
  | pair {z i} : P.length=i → LastRoot P z i → Line P (w4 z i (i+1))

/-- Cap-free prefixes, including the base. -/
inductive Book : Pat → Prop
  | base : Book base
  | snoc {P r} : Book P → Line P r → Book (P ++ [r])

/-- A cap may occur only as the final row after its root and node. -/
inductive G : Pat → Prop
  | plain {P} : Book P → G P
  | cap {P x y z i} : Book P → P.length+1=i → Live P (.level x y z) →
      G (P ++ [w5 x y z i] ++ [w6 x y z i (i+1)] ++ [w7 x y z i])

variable {P Q H B : Pat} {r : R} {a : Key} {x y z i j k n m : ℕ}

theorem High.mono (h : High n B) (le : m ≤ n) : High m B :=
  fun t ht => le.trans (h t ht)

theorem High.app : High n (P++Q) ↔ High n P ∧ High n Q := by
  simp [High]; grind

theorem Live.more (l : Live P a) (h : High a.bound B) : Live (P++B) a := by
  obtain ⟨U,t,V,rfl,e,b,s⟩ := l
  exact ⟨U,t,V++B,List.append_assoc ..,e,b,High.app.mpr ⟨s,h⟩⟩

theorem Live.add (l : Live P a) (h : a.bound ≤ gate r) : Live (P++[r]) a :=
  l.more (by simpa [High])

theorem Live.fresh (e : P.length+1=a.endAt) (b : Born P r a) : Live (P++[r]) a :=
  ⟨P,r,[],by simp,e,b,by simp [High]⟩

theorem Live.le (l : Live P a) : a.endAt ≤ P.length := by
  obtain ⟨U,t,V,rfl,e,_⟩ := l
  simp only [List.length_append,List.length_singleton]; omega

theorem Live.split (l : Live (P++B) a) (h : a.endAt ≤ P.length) :
    Live P a ∧ High a.bound B := by
  obtain ⟨U,t,V,e,d,b,s⟩ := l
  have le : (U++[t]).length ≤ P.length := by simp; omega
  rcases List.append_eq_append_iff.mp e with ⟨D,eq,eq'⟩|⟨D,eq,eq'⟩
  · have : D=[] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length eq; simp at this le; omega)
    subst D; simp at eq eq'
    subst P; subst V
    exact ⟨.fresh d b,s⟩
  subst P; subst V
  exact ⟨⟨U,t,D,rfl,d,b,(High.app.mp s).1⟩,(High.app.mp s).2⟩

theorem Live.last (l : Live (P++[r]) a) :
    Born P r a ∧ P.length+1=a.endAt ∨ Live P a ∧ a.bound ≤ gate r := by
  by_cases h : a.endAt ≤ P.length
  · exact .inr ⟨(l.split h).1,(l.split h).2 _ (by simp)⟩
  obtain ⟨U,t,V,e,d,b,s⟩ := l
  have := congrArg List.length e
  simp at this
  have v : V=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst V; simp at e
  obtain ⟨rfl,rfl⟩ := e
  exact .inl ⟨b,d⟩

theorem Live.points (l : Live P (.link x y)) : Points P x y := by
  obtain ⟨U,t,V,rfl,d,b,s⟩ := l
  cases b with
  | @edge a b c => exact ⟨a,b,c,by simp⟩

theorem Book.starts (b : Book P) : Raw.base <+: P := by
  induction b with
  | base => exact List.prefix_refl _
  | snoc _ _ ih => exact ih.trans (List.prefix_append ..)

theorem Book.size (b : Book P) : 2 ≤ P.length := b.starts.length_le

theorem Book.unsnoc (b : Book (P++[r])) (h : 2 ≤ P.length) : Book P ∧ Line P r := by
  generalize e : P++[r]=Q at b
  cases b with
  | base => have := congrArg List.length e; simp [Raw.base] at this; omega
  | snoc t u => simp at e; obtain ⟨rfl,rfl⟩ := e; exact ⟨t,u⟩

theorem Book.pre (b : Book Q) (p : P <+: Q) (h : 2 ≤ P.length) : Book P := by
  obtain ⟨B,rfl⟩ := p
  induction B using List.reverseRecOn with
  | nil => simpa using b
  | append_singleton B r ih =>
    rw [← List.append_assoc] at b
    exact ih (b.unsnoc (by simp; omega)).1

theorem Live.line (b : Book P) (l : Live P a) (h : 3 ≤ a.endAt) :
    ∃ H r B, P = H ++ [r] ++ B ∧ H.length+1 = a.endAt ∧ Born H r a ∧
      High a.bound B ∧ Book H ∧ Line H r := by
  obtain ⟨U,t,V,rfl,d,g,s⟩ := l
  have u := (b.pre (List.prefix_append (U++[t]) V) (by simp; omega)).unsnoc (by omega)
  exact ⟨U,t,V,rfl,d,g,s,u⟩

theorem Live.baseCases (b : Book P) (l : Live P a) (h : a.endAt < 3) :
    a = .level 0 1 2 := by
  obtain ⟨U,t,V,rfl,d,g,s⟩ := l
  have inc := b.starts
  obtain ⟨T,e⟩ := inc
  have : (U++[t]) <+: Raw.base := by
    rcases List.append_eq_append_iff.mp e with ⟨D,q,_⟩|⟨D,q,_⟩
    · have : D=[] := List.eq_nil_of_length_eq_zero (by
        have := congrArg List.length q; simp [Raw.base] at this; omega)
      subst D; simp at q; exact ⟨[],by simp [q]⟩
    · exact ⟨D,q.symm⟩
  have tm := this.sublist.subset (show t ∈ U++[t] by simp)
  have um : U ⊆ Raw.base := fun _ m => this.sublist.subset (by simp [m])
  have no : ∀ x y, ¬Points U x y := by
    rintro x y ⟨a,b,c,m⟩; simpa [Raw.base,w6] using um m
  cases g with
  | base => rfl
  | entry p | start p => exact absurd p (no _ _)
  | _ => simp [Raw.base,w5,w6] at tm

theorem Live.edgeInfo (b : Book P) (l : Live P (.link x y)) :
    ∃ H a b' c B, P = H ++ [w6 a b' c x y] ++ B ∧ H.length+1=y ∧
      High (y+1) B ∧ Book H ∧ Live H (.level a b' c) ∧ c<x ∧ Live H (.aim x) := by
  have h : 3 ≤ y := by
    by_contra! bad; cases l.baseCases b bad
  obtain ⟨U,t,V,rfl,d,g,s,u,r⟩ := l.line b h
  cases g with
  | @edge a b' c =>
    cases r with
    | node _ v o j => exact ⟨U,a,b',c,V,rfl,d,s,u,v,o,j⟩

theorem Live.aimLo (b : Book P) (l : Live P (.aim j)) : 3 ≤ j := by
  by_contra! bad; cases l.baseCases b bad

theorem Live.edgeOrd (b : Book P) (l : Live P (.link x y)) : 3 ≤ x ∧ x < y := by
  obtain ⟨U,_,_,_,_,_,e,_,u,_,_,t⟩ := l.edgeInfo b
  exact ⟨t.aimLo u,by have : x ≤ U.length := t.le; omega⟩

theorem Book.member (b : Book P) (t : r ∈ P) :
    ∃ H B, P=H++[r]++B ∧ H.length+1=fromEnd r.1 2 := by
  induction b with
  | base =>
    simp [Raw.base] at t
    rcases t with rfl|rfl
    · exact ⟨[],[w4 0 1 2],rfl,rfl⟩
    · exact ⟨[([0,1,2],1)],[],rfl,rfl⟩
  | @snoc P s b l ih =>
    rcases List.mem_append.mp t with m|m
    · obtain ⟨H,B,e,d⟩ := ih m
      exact ⟨H,B++[s],by rw [e,List.append_assoc],d⟩
    · obtain rfl := List.mem_singleton.mp m
      refine ⟨P,[],by simp,?_⟩
      cases l with
      | pair e _ => exact congrArg (·+1) e
      | _ => assumption

theorem Book.unique {s : R} (b : Book P) (t : r ∈ P) (v : s ∈ P)
    (e : fromEnd r.1 2 = fromEnd s.1 2) : r=s := by
  obtain ⟨H,B,q,d⟩ := b.member t
  obtain ⟨U,V,w,f⟩ := b.member v
  exact (List.append_singleton_inj.mp (List.append_inj_left (q.symm.trans w)
    (by simp; omega))).2

theorem Live.levelInfo (b : Book P) (l : Live P (.level x y z)) :
    (x=0 ∧ y=1 ∧ z=2) ∨
    ∃ H B, P=H++[w4 x y z]++B ∧ H.length+1=z ∧ High (z+1) B ∧ Book H ∧
      Live H (.link x y) := by
  by_cases h : z<3
  · cases l.baseCases b h; exact .inl ⟨rfl,rfl,rfl⟩
  obtain ⟨U,t,V,rfl,d,g,s,u,r⟩ := l.line b (show 3 ≤ z by omega)
  cases g with
  | base => omega
  | entry p =>
    cases r with
    | entry _ v => exact .inr ⟨U,V,rfl,d,s,u,v⟩
    | pair _ v =>
      obtain ⟨a,b,c,t⟩ := p
      obtain ⟨D,f,g,rfl⟩ := v
      have eq := u.unique t (show w5 f g x y ∈ D++[w5 f g x y] from by simp) rfl
      simp [w5,w6] at eq

theorem Live.ord (b : Book P) (l : Live P (.level x y z)) : x < y ∧ y < z := by
  rcases l.levelInfo b with ⟨rfl,rfl,rfl⟩|⟨U,_,_,d,_,u,v⟩
  · decide
  · exact ⟨(v.edgeOrd u).2,by have : y ≤ U.length := v.le; omega⟩

theorem Live.bounds (b : Book P) (l : Live P a) :
    a.endAt ≤ P.length ∧ a.bound ≤ P.length+1 ∧ a.onNames (· ≤ a.endAt) := by
  have h := l.le
  cases a with
  | link => have := l.edgeOrd b; simp [Key.bound,Key.endAt,Key.onNames] at *; omega
  | level => have := l.ord b; simp [Key.bound,Key.endAt,Key.onNames] at *; omega
  | aim => simp [Key.bound,Key.endAt,Key.onNames] at *; omega

theorem LastRoot.noPoints (b : Book P) (p : LastRoot P z i) : ¬ Points P z i := by
  obtain ⟨D,f,g,rfl⟩ := p
  rintro ⟨a,c,d,t⟩
  have eq := b.unique t (show w5 f g z i ∈ D++[w5 f g z i] from by simp) rfl
  simp [w5,w6] at eq

theorem Live.seed : Live Raw.base (.level 0 1 2) :=
  Live.fresh (P:=[([0,1,2],1)]) rfl .base

theorem Live.entryRow (b : Book P) (l : Live P (.level x y z)) : w4 x y z ∈ P := by
  rcases l.levelInfo b with ⟨rfl,rfl,rfl⟩|⟨U,V,rfl,_⟩
  · exact b.starts.sublist.subset (by simp [Raw.base,w4])
  · simp

theorem Book.stable (b : Book P) : Stable P := by
  induction b with
  | base =>
    intro D t m s; simp [Raw.base] at m
    rcases m with rfl|rfl <;> contradiction
  | @snoc P r b l ih =>
    intro D t m s
    rcases List.mem_append.mp m with m|m
    · rw [List.append_assoc]; exact ih _ _ m s
    obtain rfl := List.mem_singleton.mp m
    cases l with
    | @root x y z k e v =>
      obtain ⟨H,B,q,d⟩ := b.member (v.entryRow b)
      subst P
      apply triv_of_predecessor (r:=w5 x y z k) (v.ord b).2
      unfold predecessor
      simp only [List.append_assoc]
      rw [show gapHi (w5 x y z k) - 1 = H.length by exact Nat.sub_eq_of_eq_add d.symm,
        List.getD_eq_getElem?_getD]
      simp
      exact le_rfl
    | _ => simp [w4,w6,suitable] at s

end LogicUnity.Lanes.AstraA9
