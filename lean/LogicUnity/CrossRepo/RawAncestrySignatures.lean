import LogicUnity.CrossRepo.RawSpineCompletion
import LogicUnity.CrossRepo.RawCappedSpine

/-! In the absence of M, deletion discards a row and E
copies literal suffixes by an affine shift. Neither can
create a new chain of row-width/step pairs along the
predecessor pointers. In particular, an eventually
M-free obstruction has only finitely many ancestral
signatures across its entire infinite spine. -/
namespace LogicUnity.CrossRepo.RawAncestrySignatures

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy RawPersistentPrefix RawCallOrder RawMacroLeaves
open LogicUnity.CrossRepo.RawInfiniteDichotomy

def rowShape (P : Pat) (x : ℕ) : ℕ×ℕ :=
  let r := P.getD (x-1) ([],0)
  ⟨r.1.length,r.2⟩

def signature (P : Pat) (x : ℕ) : List (ℕ×ℕ) :=
  if z : x=0 then []
  else if h : predecessor P x<x then rowShape P x::signature P (predecessor P x)
  else []
termination_by x

theorem signature_zero (P : Pat) : signature P 0=[] := by rw [signature]; simp

theorem signature_succ (P : Pat) {x : ℕ} (pos : 0<x) (low : predecessor P x<x) :
    signature P x=rowShape P x::signature P (predecessor P x) := by
  rw [signature,dif_neg pos.ne',dif_pos low]

theorem row_at_prefix {P Q : Pat} (keep : P<+:Q) {x : ℕ} (pos : 0<x) (inP : x≤P.length) :
    P.getD (x-1) ([],0)=Q.getD (x-1) ([],0) := by
  have LT : x-1<P.length := by omega
  rw [List.getD_eq_getElem _ _ LT,List.getD_eq_getElem _ _ (LT.trans_le keep.length_le),keep.getElem LT]
  rfl

theorem signature_prefix {P Q : Pat} (good : Valid Q) (keep : P<+:Q) :
    ∀ x,x≤P.length→signature P x=signature Q x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x use =>
    intro fit
    by_cases z : x=0
    · subst x; simp [signature_zero]
    have pos : 0<x := Nat.pos_of_ne_zero z
    have ph := row_at_prefix keep pos fit
    have pred : predecessor P x=predecessor Q x := by unfold predecessor; rw [ph]
    have d := predecessor_lt good pos (fit.trans keep.length_le)
    rw [signature_succ P pos (pred.symm ▸ d),signature_succ Q pos d,pred,
      use _ d (d.le.trans fit)]
    unfold rowShape
    rw [ph]

theorem shifted_shape {U B X : Pat} (keep : U<+:X)
    {x : ℕ} (pos : 0<x) (fit : x≤(U++B).length) :
    let a := U.length+1
    let d := X.length-U.length
    let f := sh a d
    rowShape (X++B.map (mapRow f)) (f x)=rowShape (U++B) x := by
  intro a d f
  by_cases lo : x<a
  · have fSame : f x=x := if_pos lo
    have keptU : U<+:X++B.map (mapRow f) := keep.trans (List.prefix_append ..)
    have ix : x≤U.length := by dsimp [a] at lo; omega
    have o := row_at_prefix (List.prefix_append U B) pos ix
    have v := row_at_prefix keptU pos ix
    rw [fSame]
    simp only [rowShape,←v,←o]
  · have fx : f x=x+d := if_neg lo
    have le := keep.length_le
    have inside : U.length ≤ x-1 := by dsimp [a] at lo; omega
    have after : X.length≤f x-1 := by rw [fx]; dsimp [a,d] at lo ⊢; omega
    have places : f x-1-X.length=x-1-U.length := by rw [fx]; dsimp [d]; omega
    have j : x-1-U.length<B.length := by simp only [List.length_append] at fit; omega
    have qbig : f x-1<(X++B.map (mapRow f)).length := by
      simp only [List.length_append,List.length_map]
      rw [fx]
      dsimp [d]
      omega
    unfold rowShape
    rw [List.getD_eq_getElem _ _ qbig,List.getElem_append_right after,
      List.getElem_map,List.getD_eq_getElem _ _ (by omega : x-1<(U++B).length),
      List.getElem_append_right inside]
    have pick : B[f x-1-X.length]=B[x-1-U.length] := by congr 1
    simp [pick,mapRow]

theorem shifted_signature {U B X : Pat} (v : Valid (U++B)) (keep : U<+:X) :
    let a := U.length+1
    let d := X.length-U.length
    let f := sh a d
    ∀ x,x≤(U++B).length→signature (X++B.map (mapRow f)) (f x)=signature (U++B) x := by
  intro a d f x
  induction x using Nat.strong_induction_on with
  | h x use =>
    intro fit
    have z : f 0=0 := if_pos (by dsimp [a]; omega)
    by_cases e : x=0
    · subst x; rw [z,signature_zero,signature_zero]
    have pos : 0<x := Nat.pos_of_ne_zero e
    have d₀ := predecessor_lt v pos fit
    have exactP := predecessor_after_copy (D:=[]) v keep pos fit
    simp only [List.append_nil] at exactP
    have p :
        predecessor (X++B.map (mapRow f)) (f x)=f (predecessor (U++B) x) := exactP
    have lt : predecessor (X++B.map (mapRow f)) (f x)<f x := p.symm ▸ shift_mono a d d₀
    have positive : 0<f x := z ▸ shift_mono a d pos
    rw [signature_succ _ positive lt,signature_succ _ pos d₀,p,shifted_shape keep pos fit,
      use _ d₀ (d₀.le.trans fit)]

/-- All signatures in Q occur at actual earlier rows in P
(or at the empty predecessor, address zero). -/
def From (Q P : Pat) : Prop :=
  ∀ x,x≤Q.length→∃ y,y≤P.length ∧ signature Q x=signature P y

theorem From.trans {P Q R : Pat} (q : From Q P) (r : From R Q) : From R P := by
  intro x fit
  obtain ⟨y,old,e⟩ := r x fit
  obtain ⟨z,prev,g⟩ := q y old
  exact ⟨z,prev,e.trans g⟩

theorem from_prefix {P Q : Pat} (v : Valid Q) (h : P<+:Q) : From P Q :=
  fun x fit=>⟨x,fit.trans h.length_le,signature_prefix v h x fit⟩

theorem affine_Estep {P : Pat} (v : Valid P) {a : ℕ} (pos : 0<a) (inP : a≤P.length) :
    let U := P.take (a-1)
    let B := P.drop (a-1)
    Estep a P=some (P++B.map (mapRow (sh a B.length))) := by
  intro U B
  have shape : P=U++B := (List.take_append_drop _ _).symm
  have u : U.length+1=a := by
    dsimp [U]
    rw [List.length_take,Nat.min_eq_left (by omega : a-1≤P.length)]
    omega
  have span : P.length=U.length+B.length := by rw [←List.length_append,←shape]
  have addr1 : P.length+1=a+B.length := by omega
  have addr2 : P.length+2=a+B.length+1 := by omega
  have copies : optMap (fun r : Row×ℕ=>(ap r.1 [a,P.length+1,P.length+2] 1).map (fun s=>(s,r.2))) B =
      some (B.map (mapRow (sh a B.length))) := by
    apply optMap_eq_map
    intro r hr
    have bound (x : ℕ) (hx : x∈r.1) : x≤a+B.length := by
      have inFull := List.mem_append_right U hr
      rw [←shape] at inFull
      obtain ⟨i,length,atRow⟩ := List.getElem_of_mem inFull
      have h := v.rows i length
      rw [atRow] at h
      have xL := h.entry_le hx
      omega
    rw [addr1,addr2,ap_shift pos bound]
    rfl
  have cp := copied_snoc u span v.base_len copies
  unfold Estep
  rw [←shape] at cp
  exact cp

theorem estep_from {P Q : Pat} {a : ℕ} (v : Valid P) (pos : 0<a) (inP : a≤P.length)
    (step : Estep a P=some Q) : From Q P := by
  let U := P.take (a-1)
  let B := P.drop (a-1)
  have shape : U++B=P := List.take_append_drop _ _
  have u : U.length+1=a := by dsimp [U]; simp [Nat.min_eq_left (show a-1≤P.length by omega)]; omega
  let f := sh a B.length
  have result : Q=P++B.map (mapRow f) := Option.some.inj (step.symm.trans (affine_Estep v pos inP))
  obtain ⟨R,raw,rv,_⟩ := estep_total v pos inP
  have good : Valid Q := Option.some.inj (step.symm.trans raw) ▸ rv
  have pref : P<+:Q := result.symm ▸ List.prefix_append ..
  have len : Q.length=P.length+B.length := by simp [result]
  have sum : P.length=U.length+B.length := by rw [←List.length_append,shape]
  intro x fit
  by_cases l : x≤P.length
  · exact ⟨x,l,(signature_prefix good pref x l).symm⟩
  · let y := x-B.length
    have old : y≤P.length := by dsimp [y]; omega
    have high : a≤y := by dsimp [y]; omega
    have fx : f y=x := by
      change sh a B.length y=x
      rw [sh,if_neg (not_lt.mpr high)]
      dsimp [y]
      omega
    have aF : sh (U.length+1) (P.length-U.length)=f := by rw [u,show P.length-U.length=B.length by omega]
    have h := shifted_signature (X:=P) (shape.symm ▸ v) (List.prefix_append U B |> (shape ▸ ·)) y
      (shape.symm ▸ old)
    rw [aF,fx,shape,←result] at h
    exact ⟨y,old,h⟩

theorem eiter_from {P Q : Pat} {a : ℕ} (v : Valid P) (pos : 0<a) (inP : a≤P.length)
    {m : ℕ} (step : Eiter a m P=some Q) : From Q P := by
  induction m generalizing P with
  | zero =>
    simp only [Eiter,Option.some.injEq] at step
    subst Q
    exact fun x fit=>⟨x,fit,rfl⟩
  | succ m ih =>
    obtain ⟨R,first,next⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨D,e,dvalid,more⟩ := estep_total v pos inP
    have same : R=D := Option.some.inj (first.symm.trans e)
    subst D
    have ahead : a≤R.length := by omega
    exact (estep_from v pos inP first).trans (ih dvalid ahead next)

theorem no_M_step_from {P Q : Pat} (v : Valid P) (step : StepR rawStep Q P)
    (skip : case P≠.M) : From Q P := by
  obtain ⟨i,go⟩ := step
  cases cl : case P with
  | zero => simp [rawStep,cl] at go
  | del =>
    have q : P.dropLast=Q := (show i=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using go).2
    exact q ▸ from_prefix v (List.dropLast_prefix _)
  | successor =>
    have q : P.dropLast=Q := (show i=0 ∧ P.dropLast=Q by simpa [rawStep,cl] using go).2
    exact q ▸ from_prefix v (List.dropLast_prefix _)
  | M => exact (skip cl).elim
  | limit =>
    have e : E P (i+1)=some Q := by simpa [rawStep,cl] using go
    obtain ⟨r,found,pos,inP⟩ := limit_terminal v cl
    have g : 2<P.length := by
      by_contra! size
      have b := v.base_len
      have h : P.length=2 := by omega
      simp [case,h] at cl
    have eq : Eiter (fromEnd r.1 3) (i+1) P.dropLast=some Q := by simpa [E,found] using e
    exact (from_prefix v (List.dropLast_prefix P)).trans (eiter_from (v.dropLast g) pos inP eq)

theorem eventual_signature (w : ℕ→Pat) (s : ℕ→Row×ℕ) (good : ∀ n,Valid (w n))
    (move : ∀ n,StepR rawStep (w (n+1)) (w n))
    (steady : ∀ k,∃ N,∀ n,N≤n→(w n).take k=List.ofFn (fun i : Fin k=>s i))
    {N : ℕ} (closed : ∀ n,N≤n→case (w n)≠.M) :
    ∀ k,From (List.ofFn (fun i : Fin k=>s i)) (w N) := by
  have retain : ∀ n,N≤n→From (w n) (w N) := by
    intro n le
    induction n,le using Nat.le_induction with
    | base => exact fun x fit=>⟨x,fit,rfl⟩
    | succ n earlier ih => exact ih.trans (no_M_step_from (good n) (move n) (closed n earlier))
  intro k
  obtain ⟨t,steadyT⟩ := steady k
  let n := max t N
  have p : List.ofFn (fun i : Fin k=>s i)<+:w n :=
    (steadyT n (le_max_left ..)) ▸ List.take_prefix ..
  exact (retain n (le_max_right ..)).trans (from_prefix (good n) p)

/-- A growing obstruction either keeps completing the
spine, or after its last M inherits a finite dictionary
of predecessor signatures from one actual earlier tape. -/
def ConstrainedSpineFrom (P : Pat) : Prop :=
  ∃ (w : ℕ→Pat) (s : ℕ→Row×ℕ),w 0=P ∧ Grows w ∧
    (∀ n,StepR rawStep (w (n+1)) (w n)) ∧
    (∀ i,RowAt (i+1) (s i)) ∧
    (∀ k,∃ N,∀ n,N≤n→(w n).take k=List.ofFn (fun i : Fin k=>s i)) ∧
    ((∀ k,LogicUnity.Lanes.AstraA2.Stable (List.ofFn (fun i : Fin k=>s i))) ∨
      ∃ N,∀ k,From (List.ofFn (fun i : Fin k=>s i)) (w N))

theorem constrain_spine {P : Pat} (v : Valid P) (path : SpineFrom P) :
    ConstrainedSpineFrom P := by
  obtain ⟨w,s,start,grow,calls,rows,steady⟩ := path
  refine ⟨w,s,start,grow,calls,rows,steady,?_⟩
  have good (n : ℕ) : Valid (w n) := by
    induction n with
    | zero => exact start.symm ▸ v
    | succ n ih =>
      obtain ⟨i,step⟩ := calls n
      exact raw_call_valid ih step
  by_cases many : ∀ n,∃ m≥n,case (w m)=.M
  · left
    apply RawSpineCompletion.spine_complete w s good grow steady
    intro n
    obtain ⟨m,late,mat⟩ := many n
    obtain ⟨i,go⟩ := calls m
    have e : i=0 ∧ M (w m)=some (w (m+1)) := by simpa [rawStep,mat] using go
    exact ⟨m,late,e.2⟩
  · right
    push Not at many
    obtain ⟨N,silent⟩ := many
    exact ⟨N,eventual_signature w s good calls steady silent⟩

theorem ranked_iff_no_constrained_spine {P : Pat} (v : Valid P)
    (caps : RawCappedSpine.EveryCap P) :
    Ranked P ↔ ¬ConstrainedSpineFrom P := by
  rw [RawCappedSpine.ranked_iff_no_spine_after_caps v caps]
  constructor
  · rintro notSpine ⟨w,s,start,grow,calls,rows,steady,_⟩
    exact notSpine ⟨w,s,start,grow,calls,rows,steady⟩
  · exact fun notConstrained spine=>notConstrained (constrain_spine v spine)

end LogicUnity.CrossRepo.RawAncestrySignatures

#print axioms LogicUnity.CrossRepo.RawAncestrySignatures.eventual_signature
