
import LogicUnity.CrossRepo.DotIClosureShiftNativeBasic
namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {c a b : Ω} {f : Ω→Ω} {xs : List Ω} {l : ℕ}

theorem extendPair_map :
    (extendPair xs l a b).map f = extendPair (xs.map f) l (f a) (f b) := by
  simp [extendPair,expand,List.map_append,List.map_take,List.map_drop]

theorem req_one_map_iff (sf : StrictMono f) :
    ReqAt ((xs++[c]).map f) l [f a] ↔ ReqAt (xs++[c]) l [a] := by
  constructor
  · intro R
    refine ⟨by simp,by simp,?_⟩
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    have H := R.2.2 (f u) (by simp)
    refine ⟨fun x hx=>sf.lt_iff_lt.mp (H.1 _ ?_),fun x hx=>sf.lt_iff_lt.mp (H.2 _ ?_)⟩
    · rw [←List.map_take]; exact List.mem_map_of_mem hx
    · rw [←List.map_drop]; exact List.mem_map_of_mem hx
  · intro R
    refine ⟨by simp,by simp,?_⟩
    intro u hu
    obtain rfl := List.mem_singleton.mp hu
    have H := R.2.2 a (by simp)
    constructor
    · intro x hx
      rw [←List.map_take] at hx
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
      exact sf (H.1 _ hz)
    · intro x hx
      rw [←List.map_drop] at hx
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
      exact sf (H.2 _ hz)

theorem req_lt (len : xs.length=2*l) (R : ReqAt (xs++[c]) l [a]) : a<c := by
  have V := (R.2.2 a (by simp)).2
  exact V c (by rw [List.drop_append_of_le_length (by omega)]; simp)

theorem answer_one_map_iff (sf : StrictMono f) (E : LowerExact f c)
    (len : xs.length=2*l) (ac : a<c) :
    Answer (BelowR Fact (f c)) (xs.map f++[f c]) l [f a] [f b] ↔
    Answer (BelowR Fact c) (xs++[c]) l [a] [b] := by
  have len' : (xs.map f).length=2*l := by simpa
  rw [answer_one_iff len',answer_one_iff len]
  constructor
  · rintro ⟨lo,bc,Q⟩
    have bc' := sf.lt_iff_lt.mp bc
    have lo' (z) (hz : z∈xs) : z<b := sf.lt_iff_lt.mp (lo _ (List.mem_map_of_mem hz))
    have low : ∀ z∈extendPair xs l a b,z<c := by
      intro z hz
      simp only [extendPair,expand,List.mem_append,List.mem_singleton] at hz
      rcases hz with ((hz|rfl)|hz)|rfl
      exacts [(lo' _ (List.mem_of_mem_take hz)).trans bc',ac,
        (lo' _ (List.mem_of_mem_drop hz)).trans bc',bc']
    have T : Fact ((extendPair xs l a b).map f) (l+1) := by rw [extendPair_map]; exact Q
    exact ⟨lo',bc',(E _ _ low).mpr T⟩
  · rintro ⟨lo,bc,Q⟩
    have low : ∀ z∈extendPair xs l a b,z<c := by
      intro z hz
      simp only [extendPair,expand,List.mem_append,List.mem_singleton] at hz
      rcases hz with ((hz|rfl)|hz)|rfl
      exacts [(lo _ (List.mem_of_mem_take hz)).trans bc,ac,
        (lo _ (List.mem_of_mem_drop hz)).trans bc,bc]
    have T : Fact ((extendPair xs l a b).map f) (l+1) := (E _ _ low).mp Q
    rw [extendPair_map] at T
    refine ⟨?_,sf bc,T⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hz
    exact sf (lo _ hy)

theorem image_fact_steps (sf : StrictMono f) (h : Fact (xs.map f++[f c]) l)
    (s : Suitable (xs++[c]) l) (r : ReqAt (xs++[c]) l [a]) :
    ∃ b,Answer (BelowR Fact (f c)) (xs.map f++[f c]) l [f a] [b] ∧
      Fact (extendPair (xs.map f) l (f a) b++[f c]) (l+1) := by
  apply fact_steps (f c) _ _ h
  · simpa [Suitable] using s
  simpa only [List.map_append,List.map_singleton] using (req_one_map_iff sf).mpr r

/-- The terminal losses of the exact native comparison. The later
case is an actual pair extension with genuine answers on both sides. -/
inductive LossPath (f : Ω→Ω) (c : Ω) : List Ω→ℕ→Prop
  | input {xs : List Ω} {l : ℕ}
      (trueRow : Fact (xs++[c]) l) (hole : BasicInputHole f c xs l) :
      LossPath f c xs l
  | request {xs : List Ω} {l : ℕ} {a : Ω}
      (trueRow : Fact (xs++[c]) l)
      (missing : a∉Set.range f)
      (s : Suitable (xs.map f++[f c]) l)
      (r : ReqAt (xs.map f++[f c]) l [a])
      (blocked : ∀ b,Answer (BelowR Fact (f c)) (xs.map f++[f c]) l [a] [b] →
        BadOne (f c) (extendPair (xs.map f) l a b) (l+1)) : LossPath f c xs l
  | later {xs : List Ω} {l : ℕ} {a b : Ω}
      (s : Suitable (xs++[c]) l) (r : ReqAt (xs++[c]) l [a])
      (ans : Answer (BelowR Fact c) (xs++[c]) l [a] [b])
      (ans' : Answer (BelowR Fact (f c)) (xs.map f++[f c]) l [f a] [f b])
      (next : LossPath f c (extendPair xs l a b) (l+1)) : LossPath f c xs l

/-- Dual trace. The missing-answer case requires that NO successful
image answer lies in range, not just that one answer escapes. -/
inductive GainPath (f : Ω→Ω) (c : Ω) : List Ω→ℕ→Prop
  | output {xs : List Ω} {l : ℕ}
      (trueRow : Fact (xs.map f++[f c]) l) (hole : BasicOutputHole f c xs l) :
      GainPath f c xs l
  | answer {xs : List Ω} {l : ℕ} {a : Ω}
      (trueRow : Fact (xs.map f++[f c]) l)
      (s : Suitable (xs++[c]) l) (r : ReqAt (xs++[c]) l [a])
      (escape : ∀ b,Answer (BelowR Fact (f c)) (xs.map f++[f c]) l [f a] [b] →
        Fact (extendPair (xs.map f) l (f a) b++[f c]) (l+1) → b∉Set.range f) :
      GainPath f c xs l
  | later {xs : List Ω} {l : ℕ} {a b : Ω}
      (s : Suitable (xs++[c]) l) (r : ReqAt (xs++[c]) l [a])
      (ans : Answer (BelowR Fact c) (xs++[c]) l [a] [b])
      (ans' : Answer (BelowR Fact (f c)) (xs.map f++[f c]) l [f a] [f b])
      (next : GainPath f c (extendPair xs l a b) (l+1)) : GainPath f c xs l

/-- Actual well-founded native negative induction, no bound on
completion depth. -/
theorem loss_path (sf : StrictMono f) (E : LowerExact f c)
    (T : Fact (xs++[c]) l) (N : ¬Fact (xs.map f++[f c]) l) : LossPath f c xs l := by
  classical
  have Bad := BadOne.complete N
  suffices H : ∀ ys k, BadOne (f c) ys k → ∀ X, X.map f=ys →
    Fact (X++[c]) k → LossPath f c X k from H _ _ Bad _ rfl T
  intro ys k Bad
  induction Bad with
  | basic no =>
    intro X eq T
    rw [←eq] at no
    exact .input T (basic_input_hole sf E (fact_unfold (by simp) T).1 no)
  | @ask ys k a s r n ih =>
    intro X eq T
    subst ys
    by_cases ar : a∈Set.range f
    · obtain ⟨a,rfl⟩:=ar
      have s' : Suitable (X++[c]) k := by simpa [Suitable] using s
      have len : X.length=2*k := by have := s'.1; simp at this;omega
      have r' := (req_one_map_iff sf).mp (by simpa only [List.map_append,List.map_singleton] using r)
      obtain ⟨b,A,F⟩:=fact_steps c _ _ T s' _ r'
      have A' := (answer_one_map_iff sf E len (req_lt len r')).mpr A
      exact .later s' r' A A' (ih (f b) A' _ extendPair_map F)
    exact .request T ar s r n

theorem gain_path (sf : StrictMono f) (E : LowerExact f c)
    (N : ¬Fact (xs++[c]) l) (T : Fact (xs.map f++[f c]) l) : GainPath f c xs l := by
  classical
  have Bad := BadOne.complete N
  clear N
  induction Bad with
  | basic no =>
    exact .output T (basic_output_hole sf E (fact_unfold (by simp) T).1 no)
  | @ask xs l a s r n ih =>
    have len : xs.length=2*l := by have := s.1; simp at this;omega
    by_cases good : ∃ b,Answer (BelowR Fact (f c)) (xs.map f++[f c]) l [f a] [f b] ∧
      Fact (extendPair (xs.map f) l (f a) (f b)++[f c]) (l+1)
    · obtain ⟨b,A',F⟩:=good
      have A := (answer_one_map_iff sf E len (req_lt len r)).mp A'
      have F' : Fact ((extendPair xs l a b).map f++[f c]) (l+1) := by rw [extendPair_map]; exact F
      exact .later s r A A' (ih b A F')
    exact .answer T s r (fun b A F ⟨u,eq⟩=>good ⟨u,eq.symm ▸ A,eq.symm ▸ F⟩)

#print axioms answer_one_map_iff
#print axioms loss_path
#print axioms gain_path
end LogicUnity.CrossRepo.DotIClosureShiftNative
