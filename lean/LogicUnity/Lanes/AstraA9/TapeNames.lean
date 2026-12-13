import LogicUnity.Lanes.AstraA9.TapeBO

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier
open RawAffineTransient RawRelativeClosure RawUnderExact LogicUnity.Lanes.AstraA7
variable {P Q H : Pat} {r t : R} {c : Clause} {x y z i j k : ℕ}

/-- Entries before the lower cut. -/
def names (r : R) := r.1.take (r.1.length-(r.2+2))

def MovesName (P : Pat) (r : R) (x : ℕ) :=
  Band.moved r x ∧ ∃ t ∈ spanRows P r, x∈t.1

def Hits (P : Pat) (r : R) := ∃ t ∈ spanRows P r, names r ⊆ t.1

theorem hits_at (p : Book P) (m : t∈P) (lo : fromEnd t.1 2=cutLo r)
    (lt : cutLo r<cutHi r) (sub : names r ⊆ t.1) : Hits P r := by
  obtain ⟨H,B,rfl,d⟩ := p.member m
  refine ⟨t,?_,sub⟩
  rw [spanRows,show cutLo r-1=H.length by omega,List.append_assoc,List.drop_left,
    show cutHi r-cutLo r=cutHi r-cutLo r-1+1 by omega,List.singleton_append,List.take_succ_cons]
  simp

theorem Live.hits_link (p : Book P) (l : Live P (.link x y)) (eq : cutLo r=y)
    (lt : cutLo r<cutHi r) (one : names r=[x]) : Hits P r := by
  obtain ⟨a,b,c,t⟩ := l.points
  exact hits_at p t eq.symm lt (by simp [one,w6])

theorem Live.hits_level (p : Book P) (l : Live P (.level x y z)) (eq : cutLo r=z)
    (lt : cutLo r<cutHi r) (two : names r=[x,y]) : Hits P r := by
  obtain ⟨t,m,w⟩ := l.entryRow p
  exact hits_at p m (by cases w <;> exact eq.symm) lt
    (by cases w <;> simp [two,w4,face])

theorem Rule.hits (t : Rule c P r Q) (m : Raw.case (P++[r])=.M)
    (lt : cutLo r<cutHi r) : Hits P r ∧ 1≤(names r).length ∧ (names r).length≤2 := by
  refine ⟨?_,by cases t <;> simp [names,w4,w5,w6,seven,face]⟩
  cases t with
  | entry p _ l => exact l.hits_link p rfl lt rfl
  | pair p e l =>
    exact hits_at (p.snoc (.root e l)) (List.mem_singleton_self _ |> List.mem_append_right _)
      rfl lt (by simp [names,w4,w5])
  | root p _ l | node p _ l _ _ =>
    rcases l.levelInfo p with ⟨rfl,rfl,rfl⟩|⟨U,B,g,rfl,d,w,q,a,t⟩
    · obtain ⟨D,rfl⟩ := p.starts
      simp [w5,w6,Raw.case,kind] at m
      split_ifs at m
    have yz := (l.ord p).2
    have link := (a.add (r:=g) (by cases t <;> exact yz)).more
      (w.mono (by simp only [Key.bound];omega))
    exact link.hits_link p rfl lt rfl
  | cap p _ l _ _ | faceRow p _ l _ _ _ _ => exact l.hits_level p rfl lt rfl

theorem names_at (u : Under (Stages.startTape 2) (P++[r])) (m : Raw.case (P++[r])=.M) :
    Hits P r ∧ 1≤(names r).length ∧
      ((names r).length≤2 ∨ (P=eight ∧ r=nine ∧ names r=[0,1,2])) := by
  obtain ⟨v,_,g⟩ := under_two _ u
  have lt := (cuts (rowAt_last v)).1
  generalize eq : P++[r]=X at g
  cases g with
  | book b =>
    rw [←eq] at b
    obtain ⟨k,V,t,Q,d,h⟩ := b.rule m
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp d
    obtain ⟨a,b,c⟩ := h.hits m lt
    exact ⟨a,b,.inl c⟩
  | first =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (eq.trans opening.1)
    exact ⟨⟨w5 0 1 2 3,by decide,by decide⟩,by decide,.inl (by decide)⟩
  | next =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (show P++[r]=six++[w4 3 5 7] from eq)
    exact ⟨⟨w6 0 1 2 3 5,by decide,by decide⟩,by decide,.inl (by decide)⟩
  | last =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (show P++[r]=eight++[nine] from eq)
    exact ⟨⟨w5 0 1 2 3,by decide,by decide⟩,by decide,.inr ⟨rfl,rfl,rfl⟩⟩

theorem moves_iff (u : Under (Stages.startTape 2) (P++[r])) (m : Raw.case (P++[r])=.M)
    (x : ℕ) : MovesName P r x ↔ x∈names r := by
  obtain ⟨v,s,_⟩ := under_two _ u
  obtain ⟨⟨t,ms,sub⟩,len,_⟩ := names_at u m
  have w := rowAt_last v
  let j := r.1.length-(r.2+2)
  have hi : j<r.1.length := by have := w.step_fits;unfold j;omega
  have pos : 0<j := by simp [names] at len;unfold j;omega
  have inc := List.pairwise_iff_getElem.mp w.increasing
  have atj : cutLo r=r.1[j] := List.getD_eq_getElem _ _ hi
  have at0 : r.1.headD 0=r.1[0] := by
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
  have big : 2<(P++[r]).length := by
    by_contra! bad
    simp [Raw.case,le_antisymm bad v.base_len] at m
  have vp : Valid P := by simpa using v.dropLast big
  have h := inc 0 j (by omega) hi pos
  have f := AstraA8.Five.fits_of_copy v vp (by omega)
    (Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.possible m)
  constructor
  · rintro ⟨⟨low,lt⟩,a,ha,hx⟩
    obtain ⟨y,ap⟩ := f _ ha _ hx
    have mem : x∈r.1 := by
      unfold apEntry at ap
      erw [if_neg (show ¬cutHi r<x by have := cuts w;omega),if_neg (not_lt.mpr low),
        if_pos lt] at ap
      split at ap
      · assumption
      contradiction
    obtain ⟨i,d,rfl⟩ := List.getElem_of_mem mem
    have ij : i<j := by
      by_contra! b
      rcases b.eq_or_lt with rfl|e
      · omega
      have := inc j i hi d e
      omega
    have mm : i<(r.1.take j).length := by simp;omega
    change r.1[i]∈r.1.take j
    simpa only [List.getElem_take] using List.getElem_mem mm
  intro a
  refine ⟨?_,t,ms,sub a⟩
  change x∈r.1.take j at a
  obtain ⟨i,b,rfl⟩ := List.getElem_of_mem a
  rw [List.getElem_take]
  rw [List.length_take] at b
  have d : i<j := by omega
  have l : i<r.1.length := by omega
  refine ⟨?_,(inc i j l hi d).trans_eq atj.symm⟩
  rw [at0]
  rcases Nat.eq_zero_or_pos i with rfl|p
  · exact le_rfl
  exact (inc _ _ _ l p).le

end LogicUnity.Lanes.AstraA9.Tape
