import LogicUnity.CrossRepo.RawFrozenSuffixCopy

/-! Every positive E index transports across the frozen suffix
boundary. No finite cap on the number of literal copies is used. -/
namespace LogicUnity.CrossRepo.RawFrozenSuffixCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawAffineTransient

private theorem copied_high {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (ht : High t.1)
    {x y : Row} (rel : List.Forall₂ (fun a b=>apEntry t.1 t.2 a=some b) x y) (hx : High x) :
    High y := by
  induction rel with
  | nil => simp [High]
  | @cons x y xs ys xy rel ih =>
    have hi := sends_high u ht (hx _ (List.mem_cons_self ..)) xy
    have hh := ih (fun z mz=>hx _ (List.mem_cons_of_mem _ mz))
    intro z mz
    rcases List.mem_cons.mp mz with rfl|mz
    · exact hi
    · exact hh _ mz

private theorem remap_low_front {t : Row×ℕ} {i step : ℕ} (u : RowAt i t) (ht : High t.1)
    {x : Row} {r : Row×ℕ} (e : remap t ([0,1,2]++x,step)=some r) :
    ∃ y, List.Forall₂ (fun a b=>apEntry t.1 t.2 a=some b) x y ∧ r=([0,1,2]++y,step) := by
  unfold remap at e
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
  unfold ap at hz
  split at hz
  · contradiction
  have h0 := keep_low u ht (by decide : 0<3)
  have h1 := keep_low u ht (by decide : 1<3)
  have h2 := keep_low u ht (by decide : 2<3)
  change optMap _ (0::1::2::x)=some z at hz
  cases h : optMap (apEntry t.1 t.2) x with
  | none => simp [optMap,h0,h1,h2,h] at hz
  | some y =>
    have out : [0,1,2]++y=z := by simpa [optMap,h0,h1,h2,h] using hz
    exact ⟨y,optMap_rel _ h,by rw [out]⟩

theorem remap_shell {t s r : Row×ℕ} {i : ℕ} (u : RowAt i t) (ht : High t.1)
    (hs : Shell s) (e : remap t s=some r) : Shell r := by
  cases hs with
  | high hh =>
    unfold remap at e
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
    exact .high (copied_high u ht (ap_rel hz) hh)
  | root len hh =>
    obtain ⟨y,rel,rfl⟩ := remap_low_front u ht e
    exact .root (rel.length_eq.symm.trans len) (copied_high u ht rel hh)
  | node len hh =>
    obtain ⟨y,rel,rfl⟩ := remap_low_front u ht e
    exact .node (rel.length_eq.symm.trans len) (copied_high u ht rel hh)

private theorem shells_of_map {t : Row×ℕ} {i : ℕ} (u : RowAt i t) (ht : High t.1)
    {X Y : Pat} (rel : List.Forall₂ (fun r s=>remap t r=some s) X Y)
    (src : Isolated X) : Isolated Y := by
  induction rel with
  | nil => intro r m; contradiction
  | cons run _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl|here
    · exact remap_shell u ht (src _ (List.mem_cons_self ..)) run
    · exact ih (fun p mp=>src p (List.mem_cons_of_mem _ mp)) r here

theorem copiedBody_isolated {D C : Pat} {t : Row×ℕ} (v : Valid (base++D++[t]))
    (hi : High t.1) (s : Isolated D) (e : copiedBody D t=some C) : Isolated C := by
  let z := rowAt_last v
  have lo : 3 ≤ cutLo t := high_fromEnd hi (by omega) z.step_fits
  have incl : ∀ r∈spanRows (base++D) t,r∈D := by
    unfold spanRows
    rw [List.drop_append,List.drop_of_length_le (by change 2 ≤ cutLo t-1;omega),List.nil_append]
    exact fun r hit=>List.mem_of_mem_drop (List.mem_of_mem_take hit)
  have src : ∀ r∈spanRows (base++D) t,Shell r := fun r m=>s r (incl r m)
  exact shells_of_map z hi (optMap_rel (remap t) e) src

theorem isolated_append {X Y : Pat} (x : Isolated X) (y : Isolated Y) : Isolated (X++Y) :=
  fun r m=>(List.mem_append.mp m).elim (x r) (y r)

private theorem valid_snoc {P : Pat} {t : Row×ℕ} (v : Valid P) (r : RowAt (P.length+1) t) :
    Valid (P++[t]) := by
  refine ⟨v.starts.trans (List.prefix_append ..),?_⟩
  intro i b
  by_cases low : i<P.length
  · simpa only [List.getElem_append_left low] using v.rows i low
  have eq : i=P.length := by simp only [List.length_append,List.length_singleton] at b;omega
  subst i
  simpa using r

private def growRow (a j : ℕ) : Row×ℕ := ([a,j,j+1],1)

private theorem grow_row_at {a j : ℕ} (lt : a<j) :
    RowAt j (growRow a j) := by
  refine ⟨?_,(show 3 ≤ 3 by decide),rfl,rfl,(show StepAllowed 3 1 by simp [StepAllowed])⟩
  simp [growRow,Increasing,List.pairwise_cons]
  omega

private theorem grow_row_high {a j : ℕ} (ha : 3 ≤ a) (lt : a<j) : High (growRow a j).1 := by
  intro x m
  simp only [growRow,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> omega

private theorem grow_row_shift {a j d : ℕ} (ha : 3 ≤ a) (lt : a<j) :
    mapRow (sh 3 d) (growRow a j)=growRow (a+d) (j+d) := by
  simp [growRow,mapRow,sh,show ¬a<3 by omega,show ¬j<3 by omega,
    show ¬j+1<3 by omega,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem extend_at_cut {U D : Pat} {a : ℕ} (u : Valid U) (v : Valid (base++D))
    (ha : 3 ≤ a) (fit : a<(base++D).length+1) :
    let d := U.length-2
    let t := growRow a ((base++D).length+1)
    Estep a (base++D)=(copiedBody D t).map (base++D++·) ∧
      Estep (a+d) (inflate U D)=(copiedBody D t).map (fun W=>inflate U (D++W)) := by
  intro d t
  have rr := grow_row_at fit
  have vr := valid_snoc v (show RowAt ((base++D).length+1) t from rr)
  have high := grow_row_high ha fit
  refine ⟨copy_at_base vr high,?_⟩
  have eq : (inflate U D).length+1=(base++D).length+1+d := by
    have n := u.base_len
    simp only [inflate,Lift,List.length_append,List.length_map,show base.length=2 from rfl,d]
    omega
  unfold Estep
  change copied (inflate U D++[growRow (a+d) ((inflate U D).length+1)])=_
  rw [eq,←grow_row_shift (d:=d) ha fit]
  exact copy_at_inflation u vr high

/-- A common literal suffix computed by each E copy.
The constraints are inherited at every successful round, even
if the copied portion is not itself affine. -/
theorem iterate_at_cut {U D : Pat} {a : ℕ} (u : Valid U) (v : Valid (base++D))
    (iso : Isolated D) (ha : 3 ≤ a) (fit : a<(base++D).length+1) (m : ℕ) :
    ∃ out : Option Pat,
      Eiter a m (base++D)=out.map (base++·) ∧
      Eiter (a+(U.length-2)) m (inflate U D)=out.map (inflate U) ∧
      ∀ Y,out=some Y→Isolated Y := by
  induction m generalizing D with
  | zero => exact ⟨some D,rfl,rfl,fun Y e=>Option.some.inj e ▸ iso⟩
  | succ m ih =>
    let t := growRow a ((base++D).length+1)
    have e := extend_at_cut u v ha fit
    change Estep a (base++D)=(copiedBody D t).map (base++D++·) ∧
      Estep (a+(U.length-2)) (inflate U D)=(copiedBody D t).map (fun W=>inflate U (D++W)) at e
    simp only [Eiter,e.1,e.2]
    cases h : copiedBody D t with
    | none => exact ⟨none,rfl,rfl,by simp⟩
    | some W =>
      have vt := valid_snoc v (grow_row_at fit)
      have caseCopy : copied (base++D++[t])=some (base++(D++W)) := by
        rw [copy_at_base vt (grow_row_high ha fit),h,Option.map_some,List.append_assoc]
      have valid := copied_valid vt caseCopy
      have hW := copiedBody_isolated vt (grow_row_high ha fit) iso h
      have k : a<(base++(D++W)).length+1 := by simp only [List.length_append] at fit ⊢;omega
      simpa only [Option.map_some,Option.bind_some,List.append_assoc] using
        ih valid (isolated_append iso hW) k

#print axioms iterate_at_cut
end LogicUnity.CrossRepo.RawFrozenSuffixCopy
