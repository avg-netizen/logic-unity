
import LogicUnity.CrossRepo.DotIClosureShiftNativeTrace
import LogicUnity.CrossRepo.ImageCoreExchangeChain

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a t b c d p q x : Ω} {f : Ω→Ω} {xs zs : List Ω} {l : ℕ}

theorem shift_range (s : IntervalShift a t b f) {z : Ω} :
    z∈Set.range f ↔ z<a ∨ t≤z := by
  constructor
  · rintro ⟨u,rfl⟩
    rcases lt_or_ge u a with ua|au
    · exact .inl ((s.fixed _ (.inl ua)).trans_lt ua)
    exact .inr (s.first.symm.trans_le (s.strict.monotone au))
  · rintro (z|z)
    · exact ⟨_,s.fixed _ (.inl z)⟩
    obtain ⟨u,_,h⟩:=s.onto _ z
    exact ⟨u,h⟩

theorem shift_missing (s : IntervalShift a t b f) {z : Ω} :
    z∉Set.range f ↔ a≤z ∧ z<t := by
  rw [shift_range s,not_or,not_lt,not_le]

def DefectAt (f : Ω→Ω) (c : Ω) :=
  ∃ xs l,¬(Fact (xs++[c]) l ↔ Fact (xs.map f++[f c]) l)

theorem defect_of_lost (s : IntervalShift a t b f) (h : LostOn a b d f zs l) :
    ∃ c<d,DefectAt f c := by
  have ne : zs≠[] := by
    intro e
    have sh := (fact_shape h.2.2.1).2.2
    simp [e] at sh
  let c := zs.getLast ne
  have cd := h.1 c (List.getLast_mem ne)
  have T : Fact (zs.dropLast++[c]) l := by
    change Fact ((zs.dropLast)++[zs.getLast ne]) l
    rw [List.dropLast_append_getLast ne]
    exact h.2.2.1
  have N : ¬Fact (zs.dropLast.map f++[f c]) l := by
    intro A
    have A' : Fact ((zs.dropLast++[c]).map f) l := by simpa using A
    change Fact ((zs.dropLast++[zs.getLast ne]).map f) l at A'
    rw [List.dropLast_append_getLast ne] at A'
    exact h.2.2.2 A'
  exact ⟨c,cd,zs.dropLast,l,fun Q=>N (Q.mp T)⟩

/-- At the least changed roof, all earlier finite signed native
facts are EXACT on the range, even if both signs change elsewhere. -/
theorem least_defect (s : IntervalShift a t b f) (H : ∃ c<d,DefectAt f c) :
    ∃ c<d,a≤c ∧ LowerExact f c ∧
      ∃ xs l,LossPath f c xs l ∨ GainPath f c xs l := by
  classical
  obtain ⟨c₀,cd₀,F₀⟩:=H
  obtain ⟨c,F,Min⟩:=(@wellFounded_lt Ω _ _).has_min {z|DefectAt f z} ⟨c₀,F₀⟩
  have cd := (le_of_not_gt fun h=>Min _ F₀ h).trans_lt cd₀
  have E : LowerExact f c := by
    intro zs n low
    have no (z : Ω) (zc : z<c) : ¬DefectAt f z := fun D=>Min _ D zc
    by_cases ne : zs=[]
    · subst zs; constructor <;> intro h <;> have sh := (fact_shape h).2.2 <;> simp at sh
    let z := zs.getLast ne
    have zb := low _ (List.getLast_mem ne)
    have W := not_exists.mp (no _ zb) zs.dropLast
    have Q := not_not.mp (not_exists.mp W n)
    have Q' : Fact (zs.dropLast++[zs.getLast ne]) n ↔
      Fact ((zs.dropLast++[zs.getLast ne]).map f) n := by simpa only [List.map_append,List.map_singleton] using Q
    rwa [List.dropLast_append_getLast ne] at Q'
  obtain ⟨ys,n,F⟩:=F
  have ac : a≤c := by
    by_contra! ca
    have fc := s.fixed _ (.inl ca)
    apply F
    constructor
    · intro T
      have Y : ∀ z∈ys,z<a := fun z hz=>(before_last T _ hz).trans ca
      have eq : ys.map f=ys := (List.map_congr_left (g:=id) (fun z hz=>s.fixed _ (.inl (Y _ hz)))).trans (List.map_id _)
      simpa only [eq,fc] using T
    · intro T
      have Y : ∀ z∈ys,z<a := by
        intro z hz
        have Q := before_last T _ (List.mem_map_of_mem hz)
        exact (s.strict.lt_iff_lt.mp Q).trans ca
      have eq : ys.map f=ys := (List.map_congr_left (g:=id) (fun z hz=>s.fixed _ (.inl (Y _ hz)))).trans (List.map_id _)
      simpa only [eq,fc] using T
  refine ⟨c,cd,ac,E,ys,n,?_⟩
  by_cases T : Fact (ys++[c]) n
  · exact .inl (loss_path s.strict E T (fun Q=>F ⟨fun _=>Q,fun _=>T⟩))
  exact .inr (gain_path s.strict E T (Classical.byContradiction (fun Q=>F
    ⟨fun A=>(T A).elim,fun A=>(Q A).elim⟩)))

/-- A native hole at a minimal changed roof is genuinely confined
to the omitted interval. There is no arbitrary completion budget. -/
theorem LossPath.lands (s : IntervalShift a t b f) (L : LossPath f c xs l) :
    (∃ ys n, BasicInputHole f c ys n) ∨
    (∃ (ys : List Ω) (n : ℕ) (v : Ω), a≤v ∧ v<t ∧ Suitable (ys.map f++[f c]) n ∧
      ReqAt (ys.map f++[f c]) n [v] ∧
      ∀ w,Answer (BelowR Fact (f c)) (ys.map f++[f c]) n [v] [w] →
        BadOne (f c) (extendPair (ys.map f) n v w) (n+1)) := by
  induction L with
  | input _ h=>exact .inl ⟨_,_,h⟩
  | request _ missing S R N=>
    have H := (shift_missing s).mp missing
    exact .inr ⟨_,_,_,H.1,H.2,S,R,N⟩
  | later _ _ _ _ _ ih=>exact ih

theorem GainPath.lands (s : IntervalShift a t b f) (L : GainPath f c xs l) :
    (∃ ys n,BasicOutputHole f c ys n) ∨
    (∃ (ys : List Ω) (n : ℕ) (v : Ω), Suitable (ys++[c]) n ∧ ReqAt (ys++[c]) n [v] ∧
      ∃ w, a≤w ∧ w<t ∧ Answer (BelowR Fact (f c)) (ys.map f++[f c]) n [f v] [w] ∧
      Fact (extendPair (ys.map f) n (f v) w++[f c]) (n+1)) := by
  induction L with
  | output _ h=>exact .inl ⟨_,_,h⟩
  | answer T S R N=>
    obtain ⟨w,A,F⟩:=image_fact_steps s.strict T S R
    have H := (shift_missing s).mp (N _ A F)
    exact .inr ⟨_,_,_,S,R,w,H.1,H.2,A,F⟩
  | later _ _ _ _ _ ih=>exact ih

variable {reg : Reg Ω} {Y B : ℕ→Ω}
/-- Every sufficiently late pair of actual least replies forces a
least-roof native defect, on one of the two signs, with exact lower
comparison and a full native witness trace. -/
theorem matrix_least_defects (m : ReplyMatrix reg d p xs l x q b Y B) :
    ∃ (N : ℕ) (T : ℕ → ℕ → Ω → Ω),
      (∀ (i j : ℕ), N ≤ i → i < j → IntervalShift (B i) (B j) b (T i j)) ∧
      ∀ (i j : ℕ), N ≤ i → i < j → ∃ c < Y (i+1), B i ≤ c ∧ LowerExact (T i j) c ∧
        ∃ (W : List Ω) (n : ℕ), LossPath (T i j) c W n ∨ GainPath (T i j) c W n := by
  obtain ⟨N,T,H,_,L⟩:=m.shifts
  refine ⟨N,T,H,?_⟩
  intro i j ni ij
  obtain ⟨zs,n,Z⟩:=L _ _ ni ij
  exact least_defect (H _ _ ni ij) (defect_of_lost (H _ _ ni ij) Z)

#print axioms shift_missing
#print axioms least_defect
#print axioms LossPath.lands
#print axioms GainPath.lands
#print axioms matrix_least_defects
end LogicUnity.CrossRepo.DotIClosureShiftNative
