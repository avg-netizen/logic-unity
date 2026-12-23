import LogicUnity.CrossRepo.DotCrossRootJunkColorRank
import LogicUnity.CrossRepo.RawAffineTransient
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawAffineTransient

/-- A failed copy has a finite source-pin certificate. It is tied to
an actual source address rather than to the present last-row test. -/
def BadPin (r : Row×ℕ) (x : ℕ) : Prop := r.1.headD 0≤x ∧ x<cutLo r ∧ x∉r.1

def Blocked (P : Pat) (r : Row×ℕ) : Prop := cutLo r=0 ∨
  ∃ j s x,cutLo r≤j+1 ∧ j+1<cutHi r ∧ P[j]?=some s ∧ x∈s.1 ∧ BadPin r x

theorem optMap_none_iff {α β : Type} (f : α→Option β) (xs : List α) :
    optMap f xs=none↔∃ x∈xs,f x=none := by
  induction xs with
  | nil => simp [optMap]
  | cons x xs IH =>
    cases E : f x with
    | none => simp [optMap,E]
    | some y =>
      cases H : optMap f xs with
      | none =>
        have J := IH.mp H
        constructor
        · intro _;exact ⟨J.choose,List.mem_cons_of_mem _ J.choose_spec.1,J.choose_spec.2⟩
        · intro _;simp [optMap,E,H]
      | some ys =>
        constructor
        · simp [optMap,E,H]
        · rintro ⟨z,M,Q⟩
          rcases List.mem_cons.mp M with rfl|M
          · rw [E] at Q;contradiction
          · have L := IH.mpr ⟨z,M,Q⟩
            rw [H] at L;contradiction

theorem span_member {P : Pat} {r s : Row×ℕ} (L : 0<cutLo r) (H : cutHi r≤P.length) :
    s∈spanRows P r ↔ ∃ j,cutLo r≤j+1 ∧ j+1<cutHi r ∧ P[j]?=some s := by
  constructor
  · intro M
    obtain ⟨k,fit,E⟩:=List.getElem_of_mem M
    obtain ⟨J,F⟩:=span_get k fit
    have K : k<cutHi r-cutLo r := by rwa [span_length L H] at fit
    refine ⟨cutLo r-1+k,by omega,by omega,?_⟩
    rw [List.getElem?_eq_getElem J,←F,E]
  · rintro ⟨j,A,B,E⟩
    let k:=j-(cutLo r-1)
    have fit : k<(spanRows P r).length := by rw [span_length L H];dsimp [k];omega
    obtain ⟨J,F⟩:=span_get k fit
    have J' : cutLo r-1+k=j := by dsimp [k];omega
    have J0 : (spanRows P r)[k]=s := by
      have E' : P[cutLo r-1+k]?=some s := by rw [J',E]
      rw [List.getElem?_eq_getElem J] at E'
      exact F.trans (Option.some.inj E')
    exact J0 ▸ List.getElem_mem fit

theorem apEntry_none {r : Row×ℕ} {x : ℕ} (H : x≤cutHi r) :
    apEntry r.1 r.2 x=none↔BadPin r x := by
  unfold apEntry BadPin cutHi cutLo at *
  rw [if_neg (not_lt.mpr H)]
  split_ifs <;> simp_all <;> omega

theorem remap_none {n : ℕ} {r s : Row×ℕ} (R : RowAt n r) (pos : 0<cutLo r)
    (H : ∀ x∈s.1,x≤cutHi r) : remap r s=none↔∃ x∈s.1,BadPin r x := by
  unfold remap ap
  rw [if_neg (by have :=R.step_fits;change 0<fromEnd r.1 (r.2+2) at pos;omega)]
  have E : (optMap (apEntry r.1 r.2) s.1).map (fun t=>(t,s.2))=none↔optMap (apEntry r.1 r.2) s.1=none := by
    cases optMap (apEntry r.1 r.2) s.1 <;> simp
  rw [E,optMap_none_iff]
  constructor
  · rintro ⟨x,M,Z⟩
    exact ⟨x,M,(apEntry_none (H x M)).mp Z⟩
  · rintro ⟨x,M,Z⟩
    exact ⟨x,M,(apEntry_none (H x M)).mpr Z⟩

theorem source_bound {P : Pat} {r s : Row×ℕ} (V : Valid P) (R : RowAt P.length r)
    (pos : 0<cutLo r) (M : s∈spanRows P r) : ∀ x∈s.1,x≤cutHi r := by
  obtain ⟨j,L,H,E⟩:=(span_member pos (cuts R).2).mp M
  have fit : j<P.length := by have := (cuts R).2;omega
  rw [List.getElem?_eq_getElem fit] at E
  have row := V.rows j fit
  rw [Option.some.inj E] at row
  intro x X
  have := row.entry_le X
  omega

/-- Exact failure criterion for a valid non-base last row.
No search over raw call trees is involved. -/
theorem blocked_iff {Z : Pat} {r : Row×ℕ} (V : Valid (Z++[r])) (L : 2<(Z++[r]).length) :
    copied (Z++[r])=none↔Blocked (Z++[r]) r := by
  have R : RowAt (Z++[r]).length r := by simpa using rowAt_last V
  have fit:=R.step_fits
  have cut:=cuts R
  have C : copied (Z++[r])=copiedWith (Z++[r]) r.1 r.2 := by
    obtain ⟨s,l⟩:=r
    exact copied_concat (by simp at L;omega)
  rw [C]
  change (if r.1.length<r.2+2 ∨ cutLo r<1 then none else
    (optMap (remap r) (spanRows (Z++[r]) r)).map ((Z++[r]).dropLast++·))=none↔Blocked (Z++[r]) r
  by_cases z : cutLo r=0
  · rw [if_pos (by omega)]
    exact ⟨fun _=>.inl z,fun _=>rfl⟩
  · have pos : 0<cutLo r := by omega
    rw [if_neg (by omega)]
    have E : (optMap (remap r) (spanRows (Z++[r]) r)).map ((Z++[r]).dropLast++·)=none↔
        optMap (remap r) (spanRows (Z++[r]) r)=none := by cases optMap (remap r) (spanRows (Z++[r]) r) <;> simp
    rw [E,optMap_none_iff]
    constructor
    · rintro ⟨s,M,H⟩
      obtain ⟨x,X,B⟩:=(remap_none R pos (source_bound V R pos M)).mp H
      obtain ⟨j,A,D,F⟩:=(span_member pos cut.2).mp M
      exact .inr ⟨j,s,x,A,D,F,X,B⟩
    · rintro (Z|⟨j,s,x,A,D,F,X,B⟩)
      · contradiction
      · have M := (span_member pos cut.2).mpr ⟨j,A,D,F⟩
        exact ⟨s,M,(remap_none R pos (source_bound V R pos M)).mpr ⟨x,X,B⟩⟩

#print axioms blocked_iff
end LogicUnity.CrossRepo.DotCrossRootJunkWord
