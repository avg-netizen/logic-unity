import LogicUnity.Lanes.AstraA8.HistoryBufferedSelfRead

/-! A terminal run of dormant donor saves can always be
placed in new root slots above the real archive. No
unused slot is demanded in a fixed receiving tape. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ Λ Dorm : List ℕ} {W : Pat} {q : R} {f : ℕ→ℕ}

def rootSlots (n : ℕ) : ℕ→List ℕ
  | 0=>[]
  | k+1=>(n+k+1)::rootSlots n k

def rootBuffer (n : ℕ) : ℕ→Pat
  | 0=>[]
  | k+1=>rootBuffer n k++[nodeRow 0 (n+k+1)]

@[simp] theorem rootBuffer_length (n k : ℕ) : (rootBuffer n k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rootBuffer,ih]

theorem rootBuffer_roots {n k : ℕ} {t : R} (m : t∈rootBuffer n k) :
    ∃ a b,t=([0,1,2,a,b],2) := by
  induction k with
  | zero => simp [rootBuffer] at m
  | succ k ih =>
    rw [rootBuffer,List.mem_append] at m
    rcases m with m|m
    · exact ih m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,_,rfl⟩

theorem append_rootSlots (w : Unbounded.Tape W) (u : Real Unbounded.Tape Γ W) (k : ℕ) :
    Unbounded.Tape (W++rootBuffer W.length k) ∧
      Real Unbounded.Tape (rootSlots W.length k++Γ) (W++rootBuffer W.length k) := by
  induction k with
  | zero => simpa [rootBuffer,rootSlots] using And.intro w u
  | succ k ih =>
    let B := W++rootBuffer W.length k
    let t := nodeRow 0 (W.length+k+1)
    have len : B.length=W.length+k := by simp [B]
    obtain ⟨vB,uB⟩ := ih
    have row : RowAt (B.length+1) t := by
      rw [len]
      refine ⟨?_,by change 3≤5;decide,rfl,rfl,?_⟩
      · change List.Pairwise (·<·) [0,1,2,W.length+k+1,W.length+k+1+1]
        have z := w.1.base_len
        simp
        omega
      change StepAllowed 5 2
      exact .inl (by decide)
    have vC : Unbounded.Tape (B++[t]) := by
      refine ⟨valid_snoc vB.1 row,clean_app vB.2 ?_⟩
      intro r mem
      obtain rfl := List.mem_singleton.mp mem
      exact .inl ⟨_,_,rfl⟩
    have cert : Block Unbounded.Tape (rootSlots W.length k++Γ) (B.length+1) [t] := by
      apply Unbounded.simple_row (Or.inl (by change 0<3;decide))
      intro r m x mx
      obtain rfl := List.mem_singleton.mp m
      change x∈[0,1,2,W.length+k+1,W.length+k+1+1] at mx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
      rcases mx with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact .inl (by decide) | exact .inr (.inr (.inl (by rw [len] <;> omega)))
    have rC := Real.cons Unbounded.policy uB vB.1.base_len cert (by simp) vC
    rw [rootBuffer,←List.append_assoc,rootSlots,List.cons_append]
    change Unbounded.Tape (B++[t]) ∧ Real Unbounded.Tape
      ((W.length+k+1)::rootSlots W.length k++Γ) (B++[t])
    rw [←len]
    exact ⟨vC,rC⟩

/-- The newest dormant list is ordered by its real
carrier addresses, not by the order in which a search
happens to discover those numbers. -/
def parkedSlot (n : ℕ) (Dorm : List ℕ) (x : ℕ) : ℕ :=
  n+(Dorm.length-Dorm.idxOf x)

private theorem parkedSlot_bounds {n x : ℕ} (m : x∈Dorm) :
    n<parkedSlot n Dorm x ∧ parkedSlot n Dorm x≤n+Dorm.length := by
  have top := List.idxOf_lt_length_iff.mpr m
  unfold parkedSlot
  omega

private theorem parkedSlot_tail {n x z : ℕ} (no : x≠z) :
    parkedSlot n (z::Dorm) x=parkedSlot n Dorm x := by
  unfold parkedSlot
  rw [List.length_cons,List.idxOf_cons_ne _ (Ne.symm no)]
  omega

theorem parkedSlot_order {n : ℕ} (descending : List.Pairwise (·>·) Dorm)
    {x y : ℕ} (a : x∈Dorm) (b : y∈Dorm) (lt : x < y) :
    parkedSlot n Dorm x<parkedSlot n Dorm y := by
  induction Dorm with
  | nil => simp at a
  | cons z Dorm ih =>
    obtain ⟨above,older⟩ := List.pairwise_cons.mp descending
    rcases List.mem_cons.mp a with rfl|a
    · rcases List.mem_cons.mp b with rfl|b
      · omega
      have z := above y b
      omega
    have ne : x≠z := (above _ a).ne
    rw [parkedSlot_tail ne]
    rcases List.mem_cons.mp b with rfl|b
    · have bound := (parkedSlot_bounds (n:=n) a).2
      unfold parkedSlot
      simp only [List.length_cons,List.idxOf_cons_self,Nat.sub_zero]
      omega
    rw [parkedSlot_tail (above _ b).ne]
    exact ih older a b

theorem parkedSlot_list {n : ℕ} (descending : List.Pairwise (·>·) Dorm) :
    Dorm.map (parkedSlot n Dorm)=rootSlots n Dorm.length := by
  induction Dorm with
  | nil => rfl
  | cons z Dorm ih =>
    obtain ⟨above,older⟩ := List.pairwise_cons.mp descending
    rw [List.map_cons,List.length_cons,rootSlots]
    have e : parkedSlot n (z::Dorm) z=n+Dorm.length+1 := by
      unfold parkedSlot
      simp only [List.length_cons,List.idxOf_cons_self,Nat.sub_zero]
      omega
    rw [e,←ih older]
    exact congrArg (fun L=> (n+Dorm.length+1)::L)
      (List.map_congr_left (fun a m=>parkedSlot_tail (above a m).ne))

def activeOldNames (Λ : List ℕ) (W : Pat) (q : R) (x : ℕ) : Prop :=
  x≤2 ∨ x∈Λ ∨ ∃ t∈spanRows W q,x∈t.1

/-- Exact conditions on the retained real archive. No
order is assumed on dead old coordinates beyond what
its actually tested names require. -/
structure ParkingBase (Λ : List ℕ) (W : Pat) (q : R) (f : ℕ→ℕ) : Prop where
  fixes : ∀ x≤2,f x=x
  older : ∀ x∈Λ,x<cutLo q
  within : ∀ x, activeOldNames Λ W q x → x<cutLo q → f x≤W.length
  order : ∀ {a b}, activeOldNames Λ W q a → activeOldNames Λ W q b →
    b<cutLo q → a<b → f a<f b
  read : ∀ t∈spanRows W q,∀ x∈t.1,x<cutLo q → f x=act q x

def placeDormant (Dorm : List ℕ) (n c : ℕ) (f : ℕ→ℕ) (x : ℕ) : ℕ :=
  if c≤x then x+(n+Dorm.length-(c-1))
  else if x∈Dorm then parkedSlot n Dorm x else f x

private theorem place_old_live
    (disjoint : ∀ z∈Dorm,∀ x,activeOldNames Λ W q x → x<cutLo q → x<z)
    {x : ℕ} (read : activeOldNames Λ W q x) (low : x<cutLo q) :
    placeDormant Dorm W.length (cutLo q) f x=f x := by
  unfold placeDormant
  rw [if_neg (not_le.mpr low),if_neg (fun m=>lt_irrefl x (disjoint x m x read low))]

private theorem place_old_parked
    (dormBound : ∀ z∈Dorm,z<cutLo q) {x : ℕ} (m : x∈Dorm) :
    placeDormant Dorm W.length (cutLo q) f x=parkedSlot W.length Dorm x := by
  unfold placeDormant
  rw [if_neg (not_le.mpr (dormBound _ m)),if_pos m]

/-- All dormant saves *above every actively used old
name* have an exact uniform parking placement. Dormant
slots interspersed among live old names remain a
different issue. -/
theorem Real.park_dormant_self_read
    (donor : Real Unbounded.Tape (cutLo q::(Dorm++Λ)) W)
    (receiving : Real Unbounded.Tape (Λ.map f) W)
    (w : Unbounded.Tape W) (tape : Unbounded.Tape (W++[q]))
    (high : 3≤hd q) (fit : Fits q (spanRows W q)) (base : ParkingBase Λ W q f)
    (descending : List.Pairwise (·>·) Dorm)
    (dormBound : ∀ z∈Dorm,z<cutLo q)
    (disjoint : ∀ z∈Dorm,∀ x,activeOldNames Λ W q x → x<cutLo q → x<z) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y ∧
      Real Unbounded.Tape (Λ.map f) Y ∧ Receipts Y (Λ.map f)=Receipts W (Λ.map f) := by
  let I := rootBuffer W.length Dorm.length
  let m := placeDormant Dorm W.length (cutLo q) f
  have il : I.length=Dorm.length := rootBuffer_length ..
  have n : (W++I).length=W.length+Dorm.length := by rw [List.length_append,il]
  obtain ⟨buffer,recv⟩ := append_rootSlots w receiving Dorm.length
  have row := rowAt_last tape.1
  have cub := (cuts row).2
  have clu := (cuts row).1
  have c : 3≤cutLo q := high.trans (head_le_cut row.increasing row.step_fits)
  have low_cases {x : ℕ} (names : SelfReadNames (Dorm++Λ) W q x) (old : x<cutLo q) :
      x∈Dorm ∨ activeOldNames Λ W q x := by
    rcases names with xs|mem|top|ref
    · exact .inr (.inl xs)
    · rcases List.mem_append.mp mem with mem|mem
      · exact .inl mem
      exact .inr (.inr (.inl mem))
    · omega
    exact .inr (.inr (.inr ref))
  have F : Ren (cutLo q-1) (W++I).length (SelfReadNames (Dorm++Λ) W q) m := by
    refine ⟨by omega,by omega,fun _ z=>.inl z,?_,fun _ z=>.inr (.inr (.inl (by omega))),?_,?_⟩
    · intro x sm
      exact (place_old_live disjoint (.inl sm) (by omega)).trans (base.fixes _ sm)
    · intro x b
      unfold m placeDormant
      rw [if_pos (by omega),n]
    intro a b ma mb ab
    by_cases highb : cutLo q≤b
    · by_cases higha : cutLo q≤a
      · unfold m placeDormant
        rw [if_pos higha,if_pos highb]
        omega
      have alow : a<cutLo q := by omega
      have small : m a≤W.length+Dorm.length := by
        rcases low_cases ma alow with parked|live
        · change placeDormant Dorm W.length (cutLo q) f a≤_
          rw [place_old_parked dormBound parked]
          exact (parkedSlot_bounds parked).2
        change placeDormant Dorm W.length (cutLo q) f a≤_
        rw [place_old_live disjoint live alow]
        exact (base.within a live alow).trans (by omega)
      have rb : m b=b+(W.length+Dorm.length-(cutLo q-1)) := if_pos highb
      rw [rb]
      omega
    have blo : b<cutLo q := by omega
    have alo : a<cutLo q := by omega
    rcases low_cases ma alo with ap|aa <;> rcases low_cases mb blo with bp|bb
    · change placeDormant Dorm W.length (cutLo q) f a<placeDormant Dorm W.length (cutLo q) f b
      rw [place_old_parked dormBound ap,place_old_parked dormBound bp]
      exact parkedSlot_order descending ap bp ab
    · exact ((disjoint _ ap b bb blo).not_ge ab.le).elim
    · change placeDormant Dorm W.length (cutLo q) f a<placeDormant Dorm W.length (cutLo q) f b
      rw [place_old_live disjoint aa alo,place_old_parked dormBound bp]
      exact (base.within _ aa alo).trans_lt (parkedSlot_bounds bp).1
    · change placeDormant Dorm W.length (cutLo q) f a<placeDormant Dorm W.length (cutLo q) f b
      rw [place_old_live disjoint aa alo,place_old_live disjoint bb blo]
      exact base.order aa bb blo ab
  have mapped : (Dorm++Λ).map m=rootSlots W.length Dorm.length++Λ.map f := by
    rw [List.map_append,←parkedSlot_list descending]
    congr 1
    · exact List.map_congr_left (fun _ inD=>place_old_parked dormBound inD)
    exact List.map_congr_left (fun _ inL=>place_old_live disjoint (.inr (.inl inL)) (base.older _ inL))
  have out : ∀ t∈spanRows W q,∀ x∈t.1,m x=insertShift W (W++I) (act q x) := by
    intro t mt x mx
    by_cases inside : x<cutLo q
    · have active : activeOldNames Λ W q x := .inr (.inr ⟨t,mt,mx⟩)
      have atOld := base.within x active inside
      have same := base.read t mt x mx inside
      change placeDormant Dorm W.length (cutLo q) f x=_
      rw [place_old_live disjoint active inside,←same]
      unfold insertShift Raw.sh
      rw [if_pos (by omega)]
    · have h : cutLo q≤x := by omega
      unfold m placeDormant
      rw [if_pos h,act,if_neg inside,row.own]
      unfold insertShift Raw.sh
      rw [if_neg (by omega),n]
      omega
  have keep : ∀ x∈Λ.map f,x≤W.length := by
    intro x mem
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp mem
    exact base.within _ (.inr (.inl ym)) (base.older _ ym)
  exact Real.clean_buffered_self_read donor (mapped.symm ▸ recv) tape buffer high fit
    (fun _ z=>rootBuffer_roots z) F out mapped keep

#print axioms append_rootSlots
#print axioms Real.park_dormant_self_read
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
