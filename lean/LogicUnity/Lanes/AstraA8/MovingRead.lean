import LogicUnity.Lanes.AstraA8.Stationary

/-! The last loss of the support comparison at the moving address
must be an affine read of the old suffix. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

theorem BoundedFrom.survives (h : BoundedFrom n k q P) (lost : ¬BoundedFrom n k q Q)
    (sub : P<+:W) (next : Q<+:W) : P<+:Q ∧ P.length<Q.length := by
  have lt := lt_of_not_ge (fun le=>lost (h.pre (List.prefix_of_prefix_length_le next sub le)))
  exact ⟨List.prefix_of_prefix_length_le sub next lt.le,lt⟩

theorem BoundedFrom.last_loss (h : BoundedFrom K.length k q P)
    (s : Six P) (pre : K<+:P) (a : A K) (le : k≤K.length)
    (d : Below P Q) (bad : ¬A Q) (lost : ¬BoundedFrom K.length k q Q) :
    ∃ U V, Below P U ∧ StepR rawStep V U ∧ Below V Q ∧ ReadsGap K.length k U ∧
      BoundedFrom K.length k q U ∧ ¬BoundedFrom K.length k q V ∧
      U.dropLast<+:Q ∧ U.dropLast.length<Q.length := by
  induction d with
  | self => exact (lost h).elim
  | pre reach p b ih =>
    have u := Below.six s reach
    obtain ⟨U,V,l,g,r,j,w,n,keep,_⟩ := ih (fun ok=>bad (acc_pre u.1 u.2.1 ok b p))
      (fun c=>lost (c.pre p))
    exact ⟨U,V,l,g,.pre r p b,j,w,n,
      (w.pre (List.dropLast_prefix _)).survives lost keep p⟩
  | @step U V reach go ih =>
    have n : ¬A U := fun ok=>bad (ok.inv go)
    have u := Below.six s reach
    have sub := stable_step_prefix u.1 (clean_stable u.1 u.2.1) go
    by_cases ok : BoundedFrom K.length k q U
    · obtain ⟨u,_,lt,_⟩ := Below.live s pre a reach n
      exact ⟨U,V,reach,go,.self,Classical.byContradiction fun no=>
        lost (ok.step u lt le no go),ok,lost,
        (ok.pre (List.dropLast_prefix _)).survives lost sub (List.prefix_refl _)⟩
    obtain ⟨T,Z,l,g,r,j,w,f,keep,lt⟩ := ih n ok
    have kv := (List.prefix_of_prefix_length_le keep (List.dropLast_prefix U)
      (by rw [List.length_dropLast (xs:=U)];omega)).trans sub
    exact ⟨T,Z,l,g,.step r go,j,w,f,
      (w.pre (List.dropLast_prefix _)).survives lost kv (List.prefix_refl _)⟩

theorem MovingName.used (e : MovingName i y x) (bad : ¬A y.output) :
    Uses x i ∧ x.op.f i≤x.op.K.length := by
  obtain ⟨j,l,u,d⟩ := e.1.1.changed bad
  have eq : j=i := Classical.byContradiction fun ne=>d (e.2.2.2.2 _ l ne)
  subst j
  refine ⟨u,?_⟩
  obtain ⟨r,m,t⟩ := u
  exact x.test.ren.low (x.test.supported r m i t) l

theorem MovingName.cap (e : MovingName i y x) {j : ℕ} (l : j≤x.op.H.length) :
    x.op.f j≤x.op.H.length+1 ∨ j=i := by
  obtain ⟨li,_,high,same⟩ := e.2
  have eq := e.1.1.2.2.2.1
  have a := x.test.ren.le
  have pos : 0<x.arg.length := by
    obtain ⟨t,m,_⟩ := e.1.1.2.1.1
    exact List.length_pos_of_mem m
  rw [x.out_len] at high
  by_cases ne : j=i
  · exact .inr ne
  left
  by_contra! more
  rw [same _ l ne] at more
  exact ne (e.1.1.1.singleLate j i (by rw [←eq];omega) (by rw [←eq];omega)
    (by rw [←eq];omega) (by rw [←eq];omega))

theorem MovingName.ceiling (e : MovingName i y x) (d : Below x.output (W++[q]))
    (bad : ¬A (W++[q])) (le : src q≤x.op.K.length) : src q≤x.op.f i := by
  by_contra! more
  let t : R := ([src q],0)
  have h : BoundedTail x.op.K.length t x.output := by
    apply Checked.frozen (n:=src q) (by simp [t]) le
    intro j l _ hi
    have late := e.2.2.1
    rcases e.cap l with sm|rfl <;> omega
  have pre : x.op.K<+:x.output := List.prefix_append ..
  obtain ⟨u,_,lt,_⟩ := Below.live x.six pre x.test.start d bad
  obtain ⟨a,m,_,no,_⟩ := (h.below x.six pre x.test.start d bad).last (by simp at lt;omega)
  have eq : a=src q := List.mem_singleton.mp m
  exact no (eq.symm ▸ src_mem (rowAt_last u.1))

theorem MovingName.initial (e : MovingName i y x) (l : k<x.op.f i) (b : k≤x.op.K.length)
    (m : n∈q.1) (sm : n≤x.op.H.length+1) (lo : x.op.H.length+1≤k)
    (h : ∀ j, j≤y.op.H.length → n≤y.op.f j → n<y.op.f j ∧ y.op.f j∈q.1) :
    BoundedFrom x.op.K.length k q x.output := by
  rw [BoundedFrom,Checked.output,Op.out,List.drop_left]
  intro r mr
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mr
  have prop (a) (ma : a∈(mapRow x.op.f t).1) (na : n≤a) (le : a≤k) :
      n<a ∧ a∈q.1 := by
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp ma
    have ext : j≤x.op.H.length := by
      by_contra! big
      rw [x.test.ren.shift _ big] at le
      omega
    have ne : j≠i := by rintro rfl;omega
    rw [e.2.2.2.2 j ext ne] at na ⊢
    exact h j (by rw [←e.1.1.2.2.2.1];exact ext) na
  exact ⟨n,m,by omega,fun u=>(prop _ u le_rfl (by omega)).1.false,
    fun a ma d le=>(prop a ma d.le le).2⟩

/-- A witness on the actual Below path. No assumption about rank
of the prefix before the intervening read. -/
def SimpleRead (P Q K : Pat) (p : ℕ) (q : R) :=
  ∃ T r V, Below P (T++[r]) ∧ StepR rawStep V (T++[r]) ∧ Below V Q ∧
    K<+:T ∧ src r=p ∧ (hd r<3 ∨ hd r=p) ∧
    BoundedFrom K.length (p-1) q (T++[r]) ∧ ¬BoundedFrom K.length (p-1) q V ∧
    T<+:Q ∧ T.length<Q.length

theorem MovingName.read (e : MovingName i y x) (bad : ¬A y.output)
    (d : Below x.output (W++[q])) (v : Below (W++[q]) y.output)
    (m : n∈q.1) (sm : n≤x.op.H.length+1)
    (h : ∀ j, j≤y.op.H.length → n≤y.op.f j → n<y.op.f j ∧ y.op.f j∈q.1) :
    SimpleRead x.output (W++[q]) x.op.K (x.op.f i) q := by
  have b := (e.used bad).2
  have l := e.2.2.1
  have init := e.initial (k:=x.op.f i-1) (by omega) (by omega) m sm (by omega) h
  have pre : x.op.K<+:x.output := List.prefix_append ..
  have s := Below.six x.six d
  have no : ¬A (W++[q]) := fun ok=>bad (below_rank s.1 s.2.1 ok v).2.2.1
  have lt := (Below.live x.six pre x.test.start d no).2.2.1
  obtain ⟨_,V,g,step,path,⟨T,r,rfl,a,j,c⟩,old,new,keep⟩ :=
    init.last_loss x.six pre x.test.start (by omega) d no
      (fun ok=>Lower.irrefl (ok.last (by simp at lt;omega)))
  rw [List.dropLast_concat] at keep
  have u := Below.six x.six g
  have fail : ¬A (T++[r]) := fun ok=>no (below_rank u.1 u.2.1 ok (Below.chain
    (.step .self step) path)).2.2.1
  obtain ⟨_,sub,len,_⟩ := Below.live x.six pre x.test.start g fail
  have lim := e.ceiling g fail a
  have low := hd_src (rowAt_last u.1)
  exact ⟨T,r,V,g,step,path,List.prefix_of_prefix_length_le sub (List.prefix_append ..)
    (by simp at len;omega),by omega,by omega,old,new,keep⟩

#print axioms BoundedFrom.survives
#print axioms BoundedFrom.last_loss
#print axioms MovingName.used
#print axioms MovingName.cap
#print axioms MovingName.ceiling
#print axioms MovingName.initial
#print axioms MovingName.read
end LogicUnity.Lanes.AstraA8.Transform
