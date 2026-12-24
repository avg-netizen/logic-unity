
import LogicUnity.CrossRepo.DotIClosureFanMatrix

namespace LogicUnity.CrossRepo.DotIClosureShiftNative
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {c : Ω} {f g : Ω→Ω} {xs ys : List Ω} {l : ℕ}

/-- Exact native signs below a roof, only on the range of the
embedding. There is no assumption about omitted labels. -/
def LowerExact (f : Ω→Ω) (c : Ω) :=
  ∀ zs n, (∀ z∈zs,z<c) → (Fact zs n ↔ Fact (zs.map f) n)

def Test (R : List Ω→ℕ→Prop) (xs : List Ω) (l : ℕ) (F : Finset Ω) (h : Ω→Ω) :=
  (∀ y∈F,∀ z∈F,y<z→h y<h z) ∧
  (∀ y∈F,(∀ z∈xs,y<z)→h y=y) ∧
  (∀ i a b,xs[i]?=some a→xs[i+l]?=some b→b∈F→h b=a) ∧
  (∀ ys n,R ys n→(∀ y∈ys,y∈F)→R (ys.map h) n)

theorem below_exact (sf : StrictMono f) (E : LowerExact f c)
    (Z : ∀ z∈xs,z<c) :
    BelowR Fact c xs l ↔ BelowR Fact (f c) (xs.map f) l := by
  constructor
  · intro h
    refine ⟨(E _ _ Z).mp h.1,?_⟩
    intro y hy
    obtain ⟨z,j,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hy)
    exact sf (Z _ j)
  · intro h
    refine ⟨(E _ _ Z).mpr h.1,?_⟩
    intro z hz
    exact Z _ (List.mem_of_getLast? hz)

/-- A reflected test with no omitted input can be transferred forward
by literal conjugation. The smaller-roof equivalence is exact, not
merely one-way preservation. -/
theorem test_forward (sf : StrictMono f) (E : LowerExact f c) (Z : ∀ z∈xs,z<c)
    (r : Refl (BelowR Fact c) xs c l)
    (F : Finset Ω) (LF : ∀ z∈F,z<f c) (range : ∀ z∈F,z∈Set.range f) :
    ∃ h,Test (BelowR Fact (f c)) (xs.map f) l F h := by
  classical
  letI : Nonempty Ω := ⟨c⟩
  let g := Function.invFun f
  have gf (x : Ω) : g (f x)=x := Function.leftInverse_invFun sf.injective x
  have fg (y : Ω) (hy : y∈Set.range f) : f (g y)=y := by
    obtain ⟨x,rfl⟩:=hy
    rw [gf]
  let G := F.image g
  have lowG : ∀ z∈G,z<c := by
    intro z hz
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
    apply sf.lt_iff_lt.mp
    rw [fg _ (range _ hy)]
    exact LF _ hy
  obtain ⟨h,bd,mono,fix,pin,keep⟩:=bounded_refl Z r lowG
  have sub (y : Ω) (hy : y∈F) : g y∈G := Finset.mem_image_of_mem _ hy
  let k := f ∘ h ∘ g
  refine ⟨k,?_ ,?_,?_,?_⟩
  · intro y hy z hz yz
    exact sf (mono _ (sub _ hy) _ (sub _ hz) (sf.lt_iff_lt.mp (by rw [fg _ (range _ hy),fg _ (range _ hz)]; exact yz)))
  · intro y hy Y
    have L (z) (hz : z∈xs) : g y<z := by
      apply sf.lt_iff_lt.mp
      rw [fg _ (range _ hy)]
      exact Y _ (List.mem_map_of_mem hz)
    exact (congrArg f (fix _ (sub _ hy) L)).trans (fg _ (range _ hy))
  · intro i a b A B bF
    rw [List.getElem?_map] at A B
    cases ha : xs[i]? with
    | none => simp [ha] at A
    | some x =>
      cases hb : xs[i+l]? with
      | none => simp [hb] at B
      | some y =>
        have ax : f x=a := by simpa [ha] using A
        have by' : f y=b := by simpa [hb] using B
        have sub' : y∈G := by simpa [←by',gf] using sub b bF
        change f (h (g b))=a
        rw [←by',gf,pin _ _ _ ha hb sub',ax]
  · intro zs n old onF
    let zs' := zs.map g
    have zg : ∀ z∈zs',z∈G := by
      intro z hz
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
      exact sub _ (onF _ ha)
    have zf : zs'.map f=zs := by
      rw [List.map_map]
      exact (List.map_congr_left (g:=id) (fun z hz=>fg _ (range _ (onF _ hz)))).trans (List.map_id _)
    have O : BelowR Fact c zs' n := (below_exact sf E (fun _ z=>lowG _ (zg _ z))).mpr (zf.symm ▸ old)
    have O' := keep _ _ O.1 zg
    have low' : ∀ z∈zs'.map h,z<c := by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact bd _ (zg _ hx)
    have T : BelowR Fact c (zs'.map h) n := ⟨O',fun z hz=>low' _ (List.mem_of_getLast? hz)⟩
    have out := (below_exact sf E low').mp T
    simpa only [zs',k,List.map_map,Function.comp_assoc] using out

/-- Pull a reflected test back if every output is still in range.
The witness may otherwise escape into an omitted ordinal interval. -/
theorem test_reverse (sf : StrictMono f) (E : LowerExact f c)
    (F : Finset Ω) (LF : ∀ z∈F,z<c) (h : Ω→Ω)
    (T : Test (BelowR Fact (f c)) (xs.map f) l (F.image f) h)
    (range : ∀ z∈F,h (f z)∈Set.range f) :
    ∃ k,Test (BelowR Fact c) xs l F k := by
  classical
  letI : Nonempty Ω := ⟨c⟩
  let g := Function.invFun f
  have gf (x : Ω) : g (f x)=x := Function.leftInverse_invFun sf.injective x
  have fg (y : Ω) (hy : y∈Set.range f) : f (g y)=y := by
    obtain ⟨x,rfl⟩:=hy
    rw [gf]
  have sub (z : Ω) (hz : z∈F) := Finset.mem_image_of_mem f hz
  let k := g ∘ h ∘ f
  refine ⟨k,?_,?_,?_,?_⟩
  · intro y hy z hz yz
    apply sf.lt_iff_lt.mp
    change f (g (h (f y))) < f (g (h (f z)))
    rw [fg _ (range _ hy),fg _ (range _ hz)]
    exact T.1 _ (sub _ hy) _ (sub _ hz) (sf yz)
  · intro y hy Y
    change g (h (f y))=y
    rw [T.2.1 _ (sub _ hy) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact sf (Y _ hx)),gf]
  · intro i a b A B bf
    change g (h (f b))=a
    rw [T.2.2.1 i (f a) (f b) (by simp [List.getElem?_map,A])
      (by simp [List.getElem?_map,B]) (sub _ bf),gf]
  · intro zs n old onF
    have old' := (below_exact sf E (fun _ hz=>LF _ (onF _ hz))).mp old
    have T' := T.2.2.2 _ _ old' (by
      intro z hz
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      exact sub _ (onF _ hx))
    have eq : (zs.map k).map f = (zs.map f).map h := by
      simp only [List.map_map]
      exact List.map_congr_left (fun z hz=>fg _ (range _ (onF _ hz)))
    have low : ∀ z∈zs.map k,z<c := by
      intro z hz
      -- only the top is bounded by BelowR; shape bounds every entry
      have bound : ∀ y∈(zs.map f).map h,y<f c := by
        have ne : (zs.map f).map h≠[] := by
          intro eq
          have sh := (fact_shape T'.1).2.2
          simp [eq] at sh
        have b := T'.2 _ (List.getLast?_eq_some_getLast ne)
        intro y hy
        have R : Fact (((zs.map f).map h).dropLast ++ [((zs.map f).map h).getLast ne]) n := by
          rw [List.dropLast_append_getLast ne]; exact T'.1
        rw [←List.dropLast_append_getLast ne] at hy
        rcases List.mem_append.mp hy with hy|hy
        · exact (before_last R _ hy).trans b
        exact (List.mem_singleton.mp hy).trans_lt b
      exact sf.lt_iff_lt.mp (bound _ (eq ▸ List.mem_map_of_mem hz))
    exact (below_exact sf E low).mpr (eq.symm ▸ T')

#print axioms below_exact
#print axioms test_forward
#print axioms test_reverse

end LogicUnity.CrossRepo.DotIClosureShiftNative
