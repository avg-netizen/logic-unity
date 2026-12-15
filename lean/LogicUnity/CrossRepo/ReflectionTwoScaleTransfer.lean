import LogicUnity.CrossRepo.ReflectionTwoScaleInitial

/-! Transfer of a structured endpoint footprint to any strictly
ordered ordinal realization of the same marked pairs. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleTransfer
open Ordinal Order TwoScaleCore LeastFiniteCoords TwoScaleAllocator TwoScaleMinimum TwoScaleInitial
abbrev O := Ordinal.{0}

def Keeps (f : Coord → O) (p : Pack) : Prop :=
  ∀ x∈p.pairs, Ends (f x.1) (f x.2)

def Above (f : Coord → O) (t : O) (p : Pack) : Prop :=
  ∀ x∈p.pts, t < f x

def Increasing (f : Coord → O) (p : Pack) : Prop :=
  (p.pts.map f).Pairwise (· < ·)

def GoodBlock : Block → Prop
  | .flat _ => True
  | .long body => ∃ n, Flat.pair n∈body

def Good : List Block → Prop := fun plan => ∀ b∈plan, GoodBlock b

theorem flat_cursor_mem (t : Coord) (a : Flat) : (flatAtom t a).last∈(flatAtom t a).pts := by
  cases a <;> simp [flatAtom]

theorem cursor_mem (t : Coord) (a : Block) : (atom t a).last∈(atom t a).pts := by
  cases a with
  | flat a => exact flat_cursor_mem t a
  | long body => simp [atom]

theorem concat_split {f : Coord → O} {t : O} {p q : Pack} (mem : p.last∈p.pts)
    (above : Above f t (concat p q)) (inc : Increasing f (concat p q))
    (kept : Keeps f (concat p q)) :
    Above f t p ∧ Increasing f p ∧ Keeps f p ∧
      Above f (f p.last) q ∧ Increasing f q ∧ Keeps f q := by
  have sorted : (p.pts.map f ++ q.pts.map f).Pairwise (· < ·) := by
    simpa only [Increasing,concat,List.map_append] using inc
  obtain ⟨lp,rp,cross⟩ := List.pairwise_append.mp sorted
  exact ⟨fun x xm => above _ (List.mem_append_left _ xm),lp,
    fun x xm => kept _ (List.mem_append_left _ xm),
    fun y ym => cross _ (List.mem_map_of_mem (f := f) mem) _ (List.mem_map_of_mem (f := f) ym),rp,
    fun x xm => kept _ (List.mem_append_right _ xm)⟩

theorem flat_atom_alt {f : Coord → O} {t : Coord} {a : Flat}
    (above : Above f (f t) (flatAtom t a)) (inc : Increasing f (flatAtom t a))
    (kept : Keeps f (flatAtom t a)) :
    AltAtom (f t) a ((flatAtom t a).pts.map f) (f (flatAtom t a).last) := by
  cases a with
  | free =>
    exact AltAtom.free (above (nextFree t) (by simp [flatAtom]))
  | pair n =>
    let a := nextSmall t
    let z := endSmall t
    let mid := (List.range (n+1)).map (fun i => {a with offset := i+1})
    have sorted : ((f a::mid.map f)++[f z]).Pairwise (· < ·) := by
      simpa only [Increasing,flatAtom,List.map_append,List.map_cons,List.map_nil] using inc
    obtain ⟨left,_,cross⟩ := List.pairwise_append.mp sorted
    have h : f t < f a := above a (by simp [flatAtom,a])
    have e : Ends (f a) (f z) := kept (a,z) (by simp [flatAtom,a,z])
    change AltAtom (f t) (.pair n) (((a::mid)++[z]).map f) (f z)
    rw [List.map_append,List.map_cons,List.map_cons,List.map_nil]
    exact AltAtom.pair h e (by simp [mid]) left
      (fun p pm => cross p (List.mem_cons_of_mem _ pm) _ (by simp))

theorem flat_alt {f : Coord → O} {t : Coord} {plan : List Flat}
    (above : Above f (f t) (flatPack t plan)) (inc : Increasing f (flatPack t plan))
    (kept : Keeps f (flatPack t plan)) :
    AltFlat (f t) plan ((flatPack t plan).pts.map f) (f (flatPack t plan).last) := by
  induction plan generalizing t with
  | nil => exact AltFlat.nil (f t)
  | cons a as ih =>
    obtain ⟨b1,i1,k1,b2,i2,k2⟩ := concat_split (flat_cursor_mem t a) above inc kept
    change AltFlat (f t) (a::as)
      (((flatAtom t a).pts++(flatPack (flatAtom t a).last as).pts).map f) _
    rw [List.map_append]
    exact AltFlat.cons (flat_atom_alt b1 i1 k1) (ih b2 i2 k2)

theorem atom_alt {f : Coord → O} {t : Coord} {b : Block}
    (good : GoodBlock b)
    (above : Above f (f t) (atom t b)) (inc : Increasing f (atom t b))
    (kept : Keeps f (atom t b)) :
    AltBlock (f t) b ((atom t b).pts.map f) (f (atom t b).last) := by
  cases b with
  | flat a => exact AltBlock.flat (flat_atom_alt above inc kept)
  | long body =>
    let a := nextLarge t
    let z := endLarge t
    let mid := flatPack a body
    have sorted : ((f a::mid.pts.map f)++[f z]).Pairwise (· < ·) := by
      simpa only [Increasing,atom,List.map_append,List.map_cons,List.map_nil] using inc
    obtain ⟨left,_,cross⟩ := List.pairwise_append.mp sorted
    obtain ⟨sub,inner⟩ := List.pairwise_cons.mp left
    have h : f t < f a := above a (by simp [atom,a])
    have e : Ends (f a) (f z) := kept (a,z) (by simp [atom,a,z])
    have valid := flat_alt
      (f:=f) (t:=a) (plan:=body)
      (fun u um => sub _ (List.mem_map_of_mem (f := f) um)) inner
      (fun p pm => kept _ (List.mem_cons_of_mem _ pm))
    change AltBlock (f t) (.long body) (((a::mid.pts)++[z]).map f) (f z)
    rw [List.map_append,List.map_cons,List.map_cons,List.map_nil]
    exact AltBlock.long h e valid good (fun u um => ⟨sub _ um,cross _ (List.mem_cons_of_mem _ um) _ (by simp)⟩)

theorem pack_alt {f : Coord → O} {t : Coord} {plan : List Block}
    (good : Good plan)
    (above : Above f (f t) (pack t plan)) (inc : Increasing f (pack t plan))
    (kept : Keeps f (pack t plan)) :
    AltPack (f t) plan ((pack t plan).pts.map f) (f (pack t plan).last) := by
  induction plan generalizing t with
  | nil => exact AltPack.nil (f t)
  | cons a as ih =>
    obtain ⟨b1,i1,k1,b2,i2,k2⟩ := concat_split (cursor_mem t a) above inc kept
    change AltPack (f t) (a::as)
      (((atom t a).pts++(pack (atom t a).last as).pts).map f) _
    rw [List.map_append]
    exact AltPack.cons (atom_alt (good _ List.mem_cons_self) b1 i1 k1)
      (ih (fun b h => good b (List.mem_cons_of_mem _ h)) b2 i2 k2)

private theorem active_start_alt {f : Coord → O} {plan : List Block}
    (good : Good plan)
    (markedHead : ∃ a xs z, (pack zeroCoord plan).pts=a::xs ∧ (a,z)∈(pack zeroCoord plan).pairs)
    (inc : Increasing f (pack zeroCoord plan))
    (kept : Keeps f (pack zeroCoord plan)) :
    ∃ v, AltPack 0 plan ((pack zeroCoord plan).pts.map f) v := by
  let f' (x : Coord) := if x=zeroCoord then 0 else f x
  let P := pack zeroCoord plan
  have valid := pack_valid zeroCoord plan
  have same (x : Coord) (xm : x∈P.pts) : f' x=f x := by
    have h := (valid.walls x xm).1
    rw [zero_val] at h
    have ne : x≠zeroCoord := fun e => (ne_of_gt h) (e ▸ zero_val)
    simp [f',ne]
  have maps : P.pts.map f'=P.pts.map f := List.map_congr_left same
  have inc' : Increasing f' P := by
    unfold Increasing
    rw [maps]
    exact inc
  have kept' : Keeps f' P := by
    intro p pm
    obtain ⟨h,c,_⟩ := valid.marks p pm
    rw [same _ h,same _ c]
    exact kept p pm
  have above : Above f' (f' zeroCoord) P := by
    intro x xm
    rw [same _ xm]
    have fz : f' zeroCoord=0 := by simp [f']
    rw [fz]
    obtain ⟨a,tail,z,shape,ep⟩ := markedHead
    have ap := LeastSignedSupport.head_positive (kept _ ep)
    have order : (f a::tail.map f).Pairwise (· < ·) := by
      have h : (P.pts.map f).Pairwise (· < ·) := inc
      rw [shape,List.map_cons] at h
      exact h
    rw [shape] at xm
    rcases List.mem_cons.mp xm with e|rest
    · exact e.symm ▸ ap
    · exact ap.trans ((List.pairwise_cons.mp order).1 _ (List.mem_map_of_mem (f:=f) rest))
  have alt := pack_alt good above inc' kept'
  have ez : f' zeroCoord=0 := by simp [f']
  change AltPack (f' zeroCoord) plan (P.pts.map f') (f' P.last) at alt
  rw [ez,maps] at alt
  exact ⟨_,alt⟩

theorem start_alt_map {f : Coord → O} {plan : List Block}
    (good : Good plan) (inc : Increasing f (start plan)) (kept : Keeps f (start plan)) :
    ∃ v, AltStart plan ((start plan).pts.map f) v := by
  cases plan with
  | nil => exact ⟨0,AltStart.nil⟩
  | cons a rest =>
    cases a with
    | long body =>
      obtain ⟨v,alt⟩ := active_start_alt good (by
        refine ⟨nextLarge zeroCoord,((flatPack (nextLarge zeroCoord) body).pts++[endLarge zeroCoord])++
          (pack (endLarge zeroCoord) rest).pts,endLarge zeroCoord,?_,?_⟩
        · rfl
        · simp [pack,concat,atom]) inc kept
      exact ⟨v,AltStart.long alt⟩
    | flat b =>
      cases b with
      | pair n =>
        obtain ⟨v,alt⟩ := active_start_alt good (by
          refine ⟨nextSmall zeroCoord,((List.range (n+1)).map
            (fun i => {nextSmall zeroCoord with offset := i+1})++[endSmall zeroCoord])++
            (pack (endSmall zeroCoord) rest).pts,endSmall zeroCoord,?_,?_⟩
          · rfl
          · simp [pack,concat,atom,flatAtom]) inc kept
        exact ⟨v,AltStart.ordinary alt⟩
      | free =>
        have h : (f zeroCoord::(pack zeroCoord rest).pts.map f).Pairwise (· < ·) := inc
        obtain ⟨first,tail⟩ := List.pairwise_cons.mp h
        have alt := pack_alt (f:=f) (t:=zeroCoord) (plan:=rest)
          (fun b bm => good b (List.mem_cons_of_mem _ bm))
          (fun p pm => first _ (List.mem_map_of_mem (f:=f) pm)) tail kept
        exact ⟨_,AltStart.free alt⟩

/-- With the footprint matched, the allocator is pointwise least
among any truth-preserving ordinal assignments to its distinct pins. -/
theorem start_le_of_footprint {f : Coord → O} {plan : List Block}
    (good : Good plan) (inc : Increasing f (start plan)) (kept : Keeps f (start plan)) :
    Pointwise (start plan).pts ((start plan).pts.map f) := by
  obtain ⟨_,alt⟩ := start_alt_map good inc kept
  exact (start_le alt).1

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleTransfer

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleTransfer.pack_alt

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.TwoScaleTransfer.start_le_of_footprint
