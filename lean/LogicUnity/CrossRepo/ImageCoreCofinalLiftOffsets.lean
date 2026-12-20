import LogicUnity.CrossRepo.ImageCoreCofinalLiftBands


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# Offsets of all finite pins

If a later pin is finitely many steps above the first, its prescribed
image is exactly that many steps above the head. A single predecessor
with a global width bound forces this equality. Conversely, at a finite
roof the alignment of all offsets suffices for the entire reflection
clause. The pointer clause of a row of length six rules out every such
finite roof.
-/

variable {reg : Reg Ω}

/-- A finite band at the pivot also contains no internal triple. -/
theorem Width.no_upper_pin (w : Width reg n a b) (v : z ≤ run reg b n) :
    ¬Pin b z := by
  intro t
  cases n with
  | zero => exact t.lt.not_ge v
  | succ n =>
    obtain ⟨r,l,_,j,c⟩ := w.marker (F:=∅) (by simp)
    have k := j.trans (w.mono (Nat.le_succ _))
    exact (show Cap reg n r from c).no_pin (k.interval t.lt v) k.lt t

theorem Width.upper_blank (w : Width reg n a b) (bx : b ≤ x) (u : z ≤ run reg b (n+1)) :
    ¬Fact [x,y,z] 1 := by
  intro h
  obtain ⟨xy,yz⟩ := triple_shape h
  have e := le_of_not_gt fun t => (run_cov reg b n).2 t (yz.trans_le u)
  rcases bx.eq_or_lt with rfl|l
  · exact w.no_upper_pin e ⟨_,h⟩
  obtain ⟨r,k⟩ := run_limit reg l (xy.le.trans e)
  exact no_triple_succ k _ _ h

/-- A reflection test with one extra prescribed image. -/
def Second (a b c x y : Ω) :=
  ∀ F : Finset Ω, b ∈ F → y ∈ F → (∀ t ∈ F, t < c) →
    ∃ f, PosCopy a F f ∧ f b = a ∧ f y = x

theorem second_pin (h : Fact zs l) (last : zs.getLast? = some c)
    (u : m+l+2 ≤ zs.length) :
    Second (zs[0]'(by omega)) (zs[l]'(by omega)) c (zs[m]'(by omega))
      (zs[m+l]'(by omega)) := by
  intro F j i low
  have ne : zs ≠ [] := by intro t; simp [t] at u
  have sub : ∀ y ∈ zs.dropLast, y < c := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last]
    exact before_last (xs:=zs.dropLast) (l:=l) (by rw [List.dropLast_append_getLast ne]; exact h)
  obtain ⟨f,_,t,v,g,w⟩ := bounded_refl sub (fact_unfold last h).1.2.1 low
  have idx (i : ℕ) (q : i+1 < zs.length) :
      zs.dropLast[i]? = some (zs[i]'(by omega)) := by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  refine ⟨f,⟨t,?_,fun ys n s r => w ys n r s⟩,
    g 0 _ _ (idx 0 (by omega)) (by simpa using idx l (by omega)) j,
    g m _ _ (idx _ (by omega)) (idx _ (by omega)) i⟩
  intro x hx l
  apply v _ hx
  intro y hy
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_dropLast hy)
  exact l.trans_le (low_of_at (fact_shape h).1 k (Nat.zero_le _) le_rfl)

theorem Second.offset (v : Second a b c x (run reg b (n+1))) (t : Fact [a,b,c] 1)
    (u : run reg b (n+1) < c) : x = run reg a (n+1) := by
  have w : Width reg (n+1) a b := ⟨_,u,t⟩
  obtain ⟨r,l,_,j,d⟩ := w.marker (F:=∅) (by simp)
  have k := j.trans (w.mono (Nat.le_succ _))
  let F := insert r ((Finset.range (n+2)).image (run reg b))
  have ir : r ∈ F := Finset.mem_insert_self _ _
  have ip (i) (e : i ≤ n+1) : run reg b i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem (run reg b)
      (Finset.mem_range.mpr (by omega)))
  have ib : b ∈ F := ip 0 (by omega)
  have lim (y) (i : y ∈ F) : y < c := by
    rcases Finset.mem_insert.mp i with e|e
    · exact e.trans_lt (k.lt.trans (triple_shape t).2)
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp e
    exact ((run_strict reg _).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp h))).trans_lt u
  obtain ⟨f,p,fb,fx⟩ := v F ib (ip _ le_rfl) lim
  have z := p.2.2 [r,b,run reg b (n+1)] 1 (by simp [ir,ib,ip _ le_rfl]) k.row
  simp only [List.map_cons,List.map_nil,fb,fx,p.2.1 _ ir l] at z
  refine ((show Cap reg n r from d).bound z).antisymm ?_
  rw [← fx]
  exact run_le_of_map reg (fun _ e => p.1 _ (ip _ e.le) _ (ip _ (by omega))
    (run_cov reg _ _).1) fb.ge

theorem finite_offset (h : Fact zs l) (last : zs.getLast? = some c)
    (u : m+l+2 ≤ zs.length)
    (e : zs[m+l]'(by omega) = run reg (zs[l]'(by omega)) (n+1)) :
    zs[m]'(by omega) = run reg (zs[0]'(by omega)) (n+1) := by
  have v := second_pin h last u
  rw [e] at v
  apply v.offset (pivot_triple h (by omega) last)
  have ne : zs ≠ [] := by intro t; simp [t] at u
  rw [List.getLast?_eq_some_getLast ne] at last
  rw [← e,← Option.some.inj last,List.getLast_eq_getElem ne]
  exact List.pairwise_iff_getElem.mp (fact_shape h).1 _ _ _ _ (by omega)

theorem finite_row_short (h : Fact zs l) (last : zs.getLast? = some c)
    (u : l+2 ≤ zs.length) (v : c ≤ run reg (zs[l]'(by omega)) n)
    (t : l ≥ 2 → ∀ r, ¬r ⋖ zs[1]'(by omega))
    (j : l = 1 → ∀ y ∈ zs, zs[l]'(by omega) < y → ¬Fact [zs[0]'(by omega),y,c] 1) :
    zs.length = l+2 := by
  by_contra e
  have ne : zs ≠ [] := by intro q; simp [q] at u
  have pw := List.pairwise_iff_getElem.mp (fact_shape h).1
  have p := (fact_shape h).2.1
  have xy := pw l (1+l) (by omega) (by omega) (by omega)
  have yz : zs[1+l]'(by omega) < c := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.getLast_eq_getElem ne]
    exact pw _ _ _ _ (by omega)
  by_cases l1 : l = 1
  · exact j l1 _ (List.getElem_mem (n:=2*l) (by omega)) (pw _ _ _ _ (by omega))
      (multiple_triple h last (n:=2) (by decide) (by omega))
  obtain ⟨i,_,w⟩ := run_index xy (yz.le.trans v)
  have k := finite_offset h last (m:=1) (by omega) w.symm
  have r := t (by omega) (run reg (zs[0]'(by omega)) i)
  rw [k] at r
  exact r (run_cov reg _ _)

theorem no_finite_pointer (h : Fact zs 3) (last : zs.getLast? = some c)
    (len : zs.length = 6) (v : c ≤ run reg (zs[3]'(by omega)) n) : False := by

  have z : zs = [zs[0]'(by omega),zs[1]'(by omega),zs[2]'(by omega),
      zs[3]'(by omega),zs[4]'(by omega),zs[5]'(by omega)] := by
    apply List.ext_getElem (by simp [len])
    intro i j _
    rw [len] at j
    interval_cases i <;> rfl
  have t := ((fact_unfold last h).1.2.2 rfl len)
  rw [z] at t
  have last' := last
  rw [z] at last'
  simp at last'
  have ptr : Fact [zs[3]'(by omega),zs[4]'(by omega),c] 1 := by
    have k : Fact [zs[3]'(by omega),zs[4]'(by omega),zs[5]'(by omega)] 1 :=
      fact_of_basic (c:=c) (by simp [last']) ⟨t.1,t.2,by omega⟩ (by simp [Suitable])
    exact last' ▸ k
  have tr := pivot_triple h (by omega) last
  obtain ⟨j,_,e⟩ := run_index (triple_shape tr).2 v
  exact (show Width reg j _ _ from ⟨_,(run_cov reg _ _).1.trans_eq e,tr⟩).upper_blank
    le_rfl e.ge ptr

/-- Every requested image is the same finite offset of the head as
its preimage is of the pivot. -/
def Aligned (reg : Reg Ω) (zs : List Ω) (l n : ℕ) (a b : Ω) :=
  ∀ i x y, zs.dropLast[i]? = some x → zs.dropLast[i+l]? = some y →
    ∃ j ≤ n, x = run reg a j ∧ y = run reg b j

theorem aligned (h : Fact zs l) (last : zs.getLast? = some c)
    (u : l+2 ≤ zs.length) (e : c = run reg (zs[l]'(by omega)) (n+1)) :
    Aligned reg zs l n (zs[0]'(by omega)) (zs[l]'(by omega)) := by
  intro i x y ix iy
  rw [List.getElem?_eq_some_iff] at ix iy
  obtain ⟨v,rfl⟩ := ix
  obtain ⟨w,rfl⟩ := iy
  have z : i+l+2 ≤ zs.length := by simp at w; omega
  rw [List.getElem_dropLast,List.getElem_dropLast]
  by_cases j : i = 0
  · subst i
    exact ⟨0,by omega,rfl,by simp [run]⟩
  have pw := List.pairwise_iff_getElem.mp (fact_shape h).1
  have lt := pw l (i+l) (by omega) (by omega) (by omega)
  have upper : zs[i+l]'(by omega) < c := by
    have ne : zs ≠ [] := by intro q; simp [q] at u
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.getLast_eq_getElem ne]
    exact pw _ _ _ _ (by omega)
  have low : zs[i+l]'(by omega) ≤ run reg (zs[l]'(by omega)) n :=
    le_of_not_gt fun t => (run_cov reg _ _).2 t (upper.trans_eq e)
  obtain ⟨r,m,k⟩ := run_index lt low
  exact ⟨_,Nat.succ_le_of_lt m,finite_offset h last z k.symm,k.symm⟩

theorem Width.reflect (w : Width reg n a b) (u : a ∈ zs.dropLast)
    (v : Aligned reg zs l n a b) :
    Refl (BelowR Fact (run reg b (n+1))) zs.dropLast (run reg b (n+1)) l := by
  intro F low
  obtain ⟨f,k,s,t⟩ := w.test (F:=F)
    (fun _ i => le_of_not_gt fun r => (run_cov reg _ _).2 r (low _ i))
  refine ⟨f,k.1,fun _ i r => k.2.1 _ i (r _ u),?_,?_⟩
  · intro i x y ix iy _
    obtain ⟨j,e,rfl,rfl⟩ := v _ _ _ ix iy
    exact s _ e
  intro ys m h onF
  refine ⟨k.2.2 _ _ onF h.1,?_⟩
  intro z e
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact ((t _ (onF _ i)).trans_lt w.gap).trans_le (run_ge reg _ _)

theorem finite_row_iff (s : ShapedFacts.Shape zs l) (v : l+2 ≤ zs.length)
    (last : zs.getLast? = some (run reg (zs[l]'(by omega)) (n+1))) (u : ¬Suitable zs l) :
    Fact zs l ↔ Width reg n (zs[0]'(by omega)) (zs[l]'(by omega)) ∧
      Aligned reg zs l n (zs[0]'(by omega)) (zs[l]'(by omega)) ∧
      ¬(l = 3 ∧ zs.length = 6) := by
  constructor
  · intro h
    refine ⟨width_iff.mpr (pivot_triple h v last),aligned h last v rfl,?_⟩
    rintro ⟨rfl,t⟩
    exact no_finite_pointer h last t le_rfl
  rintro ⟨w,t,p⟩
  have i : zs[0]'(by omega) ∈ zs.dropLast := by
    have e := List.getElem_mem (l:=zs.dropLast) (n:=0) (by simp; omega)
    simpa using e
  exact fact_of_basic last ⟨s,w.reflect i t,fun x y => (p ⟨x,y⟩).elim⟩ u

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.upper_blank
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finite_offset
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finite_row_short
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_finite_pointer
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finite_row_iff
