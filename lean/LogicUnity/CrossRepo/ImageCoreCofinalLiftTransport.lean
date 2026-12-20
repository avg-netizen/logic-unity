import LogicUnity.CrossRepo.ImageCoreCofinalLiftFrames

/-!
# Preservation with arbitrary completion requests

Transport across a frame includes all pointer checks, every request,
and all finite intermediate and final rows of a completion. The last
step uses coinduction at the fixed roof.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open CompletionLos (Keeps answer_iff kList_map fList_map fList_top)

theorem all_between (v : Fact zs l) (b : ∀ x ∈ zs, d ≤ x)
    (last : zs.getLast? = some c) : ∀ x ∈ zs.dropLast, d ≤ x ∧ x < c := by
  have ne : zs ≠ [] := by intro i; simp [i] at last
  have eq : zs.dropLast ++ [c] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  exact fun _ i => ⟨b _ (List.mem_of_mem_dropLast i),
    before_last (xs:=zs.dropLast) (l:=l) (d:=c) (by rwa [eq]) _ i⟩

theorem all_le (v : Fact zs l) (last : zs.getLast? = some c) : ∀ x ∈ zs, x ≤ c := by
  have ne : zs ≠ [] := by intro i; simp [i] at last
  have eq : zs.dropLast ++ [c] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  intro x i
  rw [← eq] at i
  exact (List.mem_append.mp i).elim (fun j =>
    (before_last (xs:=zs.dropLast) (l:=l) (d:=c) (by rwa [eq]) _ j).le)
    (fun j => (List.mem_singleton.mp j).le)

theorem all_final (v : Fact zs l) (b : ∀ x ∈ zs, d ≤ x) (s : Suitable zs l)
    (r : Fact (fList zs us ys l) (l+us.length)) :
    ∀ x ∈ fList zs us ys l, d ≤ x := by
  have len := s.1
  have l2 := s.2
  have first : (fList zs us ys l).head? = some (zs[0]'(by omega)) := by
    cases zs with
    | nil => simp at len
    | cons x zs =>
      cases l with
      | zero => omega
      | succ l => simp [fList]
  obtain ⟨t,eq⟩ := List.head?_eq_some_iff.mp first
  intro x i
  rw [eq] at i
  have w := b _ (List.getElem_mem (l:=zs) (n:=0) (by omega))
  rcases List.mem_cons.mp i with e|j
  · exact w.trans_eq e.symm
  have a := (fact_shape r).1
  rw [eq] at a
  exact w.trans (List.pairwise_cons.mp a |>.1 x j).le

namespace Frame
variable (w : Frame d c e q f g) (top : f c = q)
include w top

theorem closed (dx : d ≤ x) (xc : x ≤ c) : e ≤ f x ∧ f x ≤ q := by
  rcases xc.lt_or_eq with l|rfl
  · have j := w.push.inside _ dx l
    exact ⟨j.1,j.2.le⟩
  exact ⟨w.toQ.1.trans_eq top.symm,top.le⟩

theorem keeps (b : ∀ x ∈ zs, d ≤ x ∧ x ≤ c) : Keeps zs f := by
  have u (x) (i : x ∈ zs) (y) (j : y ∈ zs) (l : x < y) : f x < f y := by
    rcases (b _ j).2.lt_or_eq with z|rfl
    · exact w.push.strict _ _ (b _ i).1 l z
    exact (w.push.inside _ (b _ i).1 l).2.trans_eq top.symm
  intro x i y j
  exact ⟨u _ i _ j,fun l => lt_of_not_ge fun z =>
    z.eq_or_lt.elim (fun h => l.ne (congrArg f h.symm)) (fun h => l.not_gt (u _ j _ i h))⟩

theorem basic (v : Fact zs l) (b : ∀ x ∈ zs, d ≤ x)
    (last : zs.getLast? = some c) : Basic (BelowR Fact q) q (zs.map f) l := by
  have k := w.keeps top (fun _ i => ⟨b _ i,all_le v last _ i⟩)
  refine ⟨(k.shape (fun _ => id) l).mpr (fact_shape v),?_,?_⟩
  · rw [← List.map_dropLast]
    exact w.refl (all_between v b last) (fact_unfold last v).1.2.1
  intro l3 n
  have len : zs.length = 6 := by simpa using n
  obtain ⟨a,r⟩ := (fact_unfold last v).1.2.2 l3 len
  have lt : (zs.drop 3).getLast? = some c := by
    rw [List.getLast?_drop,if_neg (by omega),last]
  have ptr := fact_of_basic (l:=1) lt ⟨a,r,by omega⟩ (by simp [Suitable])
  rw [← List.map_drop,← List.map_dropLast]
  have sub (x) (i : x ∈ zs.drop 3) := List.mem_of_mem_drop i
  exact ⟨(k.shape sub 1).mpr a,w.refl (all_between ptr (fun _ i => b _ (sub _ i)) lt) r⟩

theorem requests (v : Fact zs l) (b : ∀ x ∈ zs, d ≤ x)
    (last : zs.getLast? = some c) (s : Suitable zs l) (u : ReqAt (zs.map f) l us) :
    (us.map g).map f = us ∧ ReqAt zs l (us.map g) := by
  have n := s.1
  have t := s.2
  have i : f (zs[0]'(by omega)) ∈ (zs.map f).take l := by
    have a := List.getElem_mem (l:=(zs.map f).take l) (n:=0) (by simp; omega)
    simpa using a
  have j : f (zs[l]'(by omega)) ∈ (zs.map f).drop l := by
    have a := List.getElem_mem (l:=(zs.map f).drop l) (n:=0) (by simp; omega)
    simpa using a
  have lim (x) (m : x ∈ us) : e ≤ x ∧ x < q := by
    have y := u.2.2 x m
    exact ⟨((w.closed top (b _ (List.getElem_mem _)) (all_le v last _ (List.getElem_mem _))).1.trans
      (y.1 _ i).le),(y.2 _ j).trans_le
        (w.closed top (b _ (List.getElem_mem _)) (all_le v last _ (List.getElem_mem _))).2⟩
  have eq : (us.map g).map f = us := by
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun _ m =>
      w.fg _ (lim _ m).1 (lim _ m).2)).trans (List.map_id _)
  have inside (x) (m : x ∈ zs ++ us.map g) : d ≤ x ∧ x ≤ c := by
    rcases List.mem_append.mp m with a|a
    · exact ⟨b _ a,all_le v last _ a⟩
    obtain ⟨y,i,rfl⟩ := List.mem_map.mp a
    have k := w.pull.inside _ (lim _ i).1 (lim _ i).2
    exact ⟨k.1,k.2.le⟩
  exact ⟨eq,((w.keeps top inside).reqAt (xs:=zs) (us:=us.map g)
    (fun _ i => List.mem_append_left _ i) (fun _ i => List.mem_append_right _ i) l).mp
    (by rwa [eq])⟩

theorem answers (v : Fact zs l) (b : ∀ x ∈ zs, d ≤ x)
    (last : zs.getLast? = some c) (s : Suitable zs l)
    (r : Answer (BelowR Fact c) zs l us ys)
    (a : Fact (fList zs us ys l) (l+us.length)) :
    Answer (BelowR Fact q) (zs.map f) l (us.map f) (ys.map f) := by
  have ne : zs ≠ [] := by intro i; simp [i] at last
  have eq : zs.dropLast ++ [c] = zs := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last,List.dropLast_append_getLast ne]
  have n : zs.dropLast.length = 2*l := by simp [s.1]
  have t : Fact (expand zs.dropLast us ys l ++ [c]) (l+us.length) := by
    rw [← final_eq n,eq]; exact a
  have high (x) (i : x ∈ expand zs.dropLast us ys l) : d ≤ x := by
    apply all_final v b s a
    rw [←eq,final_eq n]
    exact List.mem_append_left _ i
  have inside (x) (i : x ∈ zs ++ ys) : d ≤ x ∧ x ≤ c := by
    rcases List.mem_append.mp i with j|j
    · exact ⟨b _ j,all_le v last _ j⟩
    have m : x ∈ expand zs.dropLast us ys l := List.mem_append_right _ j
    exact ⟨high _ m,(before_last t _ m).le⟩
  refine (answer_iff _ _ _ _ _).mpr ⟨((w.keeps top inside).place
    (fun _ i => List.mem_append_left _ i) (fun _ i => List.mem_append_right _ i) l).mpr
      ((answer_iff _ _ _ _ _).mp r).1,?_⟩
  intro i hi
  rw [List.length_map] at hi
  rw [kList_map]
  have k (x) (j : x ∈ kList zs us ys l i) : d ≤ x ∧ x < c := by
    have u : x ∈ kList (zs.dropLast ++ [c]) us ys l i := by rwa [eq]
    have m := intermediate_mem n u
    exact ⟨high _ m,before_last t _ m⟩
  refine ⟨w.push.positive _ _ k (r.2.2.2 _ hi).1,?_⟩
  intro z h
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? h)
  exact (w.push.inside _ (k _ i).1 (k _ i).2).2

theorem carries (v : Fact zs l) (b : ∀ x ∈ zs, d ≤ x) (last : zs.getLast? = some c) :
    Fact (zs.map f) l := by
  let G : Set (List Ω × ℕ) := {r | ∃ z : List Ω, r.1 = z.map f ∧
    Fact z r.2 ∧ (∀ x ∈ z, d ≤ x) ∧ z.getLast? = some c}
  suffices r : G ≤ Φ (BelowR Fact q) q G from
    coinduct q G r (zs.map f,l) ⟨zs,rfl,v,b,last⟩
  rintro ⟨_,m⟩ ⟨z,rfl,t,h,e⟩
  refine ⟨by rw [List.getLast?_map,e,Option.map_some,top],w.basic top t h e,?_⟩
  intro s us u
  have a : Suitable z m := ⟨by simpa using s.1,s.2⟩
  obtain ⟨j,r⟩ := w.requests top t h e a u
  obtain ⟨ys,k,p⟩ := (fact_unfold e t).2 a _ r
  refine ⟨ys.map f,by simpa only [j] using w.answers top t h e a k p,?_⟩
  rw [←j,fList_map,List.length_map]
  exact ⟨_,rfl,p,all_final t h a p,fList_top a e⟩

end Frame

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Frame.basic
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Frame.answers
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Frame.carries

