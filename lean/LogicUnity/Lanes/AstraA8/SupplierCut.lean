import LogicUnity.Lanes.AstraA8.LowReturn

/-! Source-only tests. Non-source occurrences in the open gap may be
arbitrary. Test the old suffix separately from the external donors. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P U T V W K B X Y : Pat} {r t q : R} {p d n c e : ℕ} {o a : Op}


def LowSource (p b : ℕ) (len : ℕ) :=
  p<4 ∨ (p=4 ∧ (b<3 ∨ len≠6))

def Light (p : ℕ) (K : Pat) :=
  ∀ y∈K.drop (p-1), src y<p → LowSource (src y) (hd y) y.1.length

/-- Only the source, head and length of an external supplier are tested. -/
def SmallExit (p x b n : ℕ) :=
  LowSource x b n ∨ (x=p ∧ (b<3 ∨ b=p ∨ (b≤4 ∧ n=4)))

theorem Failure.not_low (f : Failure W q) :
    ¬LowSource (src q) (hd q) q.1.length := by
  rintro (low|⟨eq,h⟩)
  · exact earlier_four _ low _ f.bad
  obtain ⟨a,_,b⟩ := f.wide (by rw [eq];exact earlier_four)
  omega

/-- Non-wide suppliers at 4 need the length-sensitive mark. Bad by
itself forgets the length of the row. -/
theorem Light.flex (h : Light p W) (s : Six W) (a : A W) (lo : 3≤p) (le : p≤W.length) :
    Flex p W := by
  intro d Y i six ay
  let H := W.take (p-1)
  let K := Y.take (p+d-1)
  let V := W.drop (p-1)
  have len := i.len
  have hl : H.length=p-1 := by unfold H;rw [List.length_take];omega
  have k : K.length=p+d-1 := by unfold K;rw [List.length_take];omega
  have b : base<+:H := List.prefix_of_prefix_length_le s.1.starts (List.take_prefix ..)
    (by change 2≤H.length;omega)
  have b' : base<+:K := List.prefix_of_prefix_length_le six.1.starts (List.take_prefix ..)
    (by change 2≤K.length;omega)
  have F : Ren H.length K.length (fun _=>True) (sh p d) := by
    rw [hl,k,show p+d-1=p-1+d by omega]
    exact shift_ren lo _
  have before : H++V=W := List.take_append_drop ..
  have after : K++V.map (mapRow (sh p d))=Y := by
    unfold K V;rw [←i.tailEq,List.take_append_drop]
  let o : Op := ⟨H,K,fun _=>True,sh p d,fun _=>True⟩
  have out : Six (o.out V) := by rw [←after] at six;exact six
  have test : Test o V :=
    ⟨F,b,b',ay,trivial,fun _ _ _ _=>trivial,
      by change Valid (H++V);rw [before];exact s.1,
      by change Clean (H++V);rw [before];exact s.2.1,
      by change A (H++V);rwa [before],out.1,out.2.1⟩
  by_contra no
  rw [←after] at no
  obtain ⟨t,T,r,l,f⟩ := failed_link test out no
  have ext : src t≤H.length := l.2.1
  have lt : src t<p := by omega
  have hs := hd_src (row_mem s.1 (List.mem_of_mem_drop (show t∈W.drop (p-1) from l.1))).choose_spec
  obtain ⟨_,se,he,sz⟩ := l.data
  apply f.not_low
  rw [se,he,sz]
  change LowSource (sh p d (src t)) (sh p d (hd t)) _
  rw [sh,if_pos lt,sh,if_pos (by omega)]
  exact h _ l.1 lt

theorem Flex.no_small (g : Flex p W) (lo : 3≤p) (f : Failure W q)
    (kind : SmallExit p (src q) (hd q) q.1.length) : False := by
  rcases kind with low|⟨eq,sm|tie|⟨hd4,len⟩⟩
  · exact f.not_low low
  · exact g.simple lo eq (.inr sm) f
  · exact g.simple lo eq (.inl tie) f
  have lt := hd_src (rowAt_last f.six.1)
  by_cases trivial : hd q=p ∨ hd q<3
  · exact g.simple lo eq trivial f
  exact g.pair (c:=hd q) (by omega) (by omega)
    (fun x h=>earlier_four _ (by omega)) eq rfl len f

theorem SmallExit.shift {x b : ℕ} (h : SmallExit p x b n) (lo : 4<p) (d : ℕ) :
    SmallExit (p+d) (sh p d x) (sh p d b) n := by
  unfold SmallExit LowSource sh at *
  split_ifs <;> omega

/-- Local test on V, independent of any other accepted input. -/
theorem small_exit_rank (v : Test o V) (s : Six (o.out V))
    (lo : 4<p) (le : p≤o.K.length) (g : Flex p o.K)
    (small : ∀ t∈V,src t≤o.H.length → SmallExit p (o.f (src t)) (o.f (hd t)) t.1.length) :
    Ranked (o.out V) := by
  apply (ranked_iff_acc s.1).mpr
  by_contra no
  obtain ⟨d,K,B,t,W,q,_,_,_,l,f,⟨y,m,sy,hy,stamp⟩,fl⟩ :=
    peak v s no (by omega : 3≤p) le g
  have len : y.1.length=t.1.length := congrArg Prod.fst stamp
  have ext : src t≤o.H.length := l.2.1
  have h := small y m (by omega)
  rw [sy,hy,len] at h
  obtain ⟨_,se,he,sz⟩ := l.data
  apply fl.no_small (by omega) f
  rw [se,he,sz]
  exact h.shift lo d

theorem light_copy_rank (s : Six (W++[q])) (r : Ranked W) (hi : 3≤hd q)
    (lo : 4<p) (le : p≤W.length) (g : Light p W)
    (small : ∀ t∈spanRows W q,src t<cutLo q →
      SmallExit p (act q (src t)) (act q (hd t)) t.1.length) :
    Ranked (W++[q]) := by
  have u := rowAt_last s.1
  have b := cuts u
  have : 3≤cutLo q := hi.trans (head_le_cut u.increasing u.step_fits)
  have pre : Valid W := by simpa using s.1.dropLast (by simp;omega)
  have a := (ranked_iff_acc pre).mp r
  apply (ranked_iff_acc s.1).mpr
  by_contra no
  have f : Failure W q := ⟨pre,s,a,no⟩
  obtain ⟨v,out,fail⟩ := f.copy hi
  apply fail
  apply (ranked_iff_acc out.1).mp
  apply small_exit_rank v out lo le (g.flex (six_closed.pre s (List.prefix_append ..) pre.starts)
    a (by omega) le)
  intro t m ext
  change src t≤(W.take (cutLo q-1)).length at ext
  rw [List.length_take] at ext
  exact small _ m (by omega)

/-- The /3 move of name 3 needs no clearance test on non-sources. -/
theorem three_jump_flex (eq : q=([3,c,d,p,n,n+1],3)) (s : Six (W++[q]))
    (r : Ranked W) (h : Flex p W) : Ranked (W++[q]) := by
  have u := rowAt_last s.1
  have own : n=W.length+1 := by have := u.own;rw [eq] at this;exact this
  have inc := u.increasing
  rw [eq] at inc
  simp [Increasing,List.pairwise_cons] at inc
  have cl : cutLo q=c := by rw [eq];rfl
  have hi : 3≤hd q := by rw [eq];exact le_rfl
  apply (ranked_iff_acc s.1).mpr
  by_contra no
  have pre : Valid W := by simpa using s.1.dropLast (by simp;omega)
  have a := (ranked_iff_acc pre).mp r
  have f : Failure W q := ⟨pre,s,a,no⟩
  have fit := bad_fit s.1 pre a no hi
  obtain ⟨v,out,fail⟩ := f.copy hi
  apply fail
  apply (ranked_iff_acc out.1).mp
  apply small_exit_rank v out (by omega : 4<p) (by change p≤W.length;omega) h
  intro t m ext
  change src t≤(W.take (cutLo q-1)).length at ext
  rw [List.length_take] at ext
  have low : src t<cutLo q := by omega
  have vt := (row_mem pre (sub_span m)).choose_spec
  have dom := fit.dom _ m _ (src_mem vt)
  obtain ⟨bound,sm|late⟩ := three_external (by omega) (by omega) (by omega) (by omega) eq
    dom (by omega)
  · exact .inl (.inl (by change act q (src t)<4;omega))
  refine .inr ⟨late,?_⟩
  have head := hd_src vt
  by_cases l : hd t<3
  · exact .inl (by change act q (hd t)<3;rw [(act_ren u hi).fix _ (by omega)];omega)
  exact .inr (.inl (by change act q (hd t)=p;rwa [show hd t=src t by omega]))

/-- The /3 move of name 3 needs no clearance test on non-sources. -/
theorem three_jump_light (eq : q=([3,c,d,p,n,n+1],3)) (s : Six (W++[q]))
    (r : Ranked W) (h : Light p W) : Ranked (W++[q]) := by
  have u := rowAt_last s.1
  have own : n=W.length+1 := by have := u.own;rw [eq] at this;exact this
  have inc := u.increasing
  rw [eq] at inc
  simp [Increasing,List.pairwise_cons] at inc
  have pre : Valid W := by simpa using s.1.dropLast (by simp;omega)
  exact three_jump_flex eq s r (h.flex (six_closed.pre s (List.prefix_append ..) pre.starts)
    ((ranked_iff_acc pre).mp r) (by omega) (by omega))

namespace GapExample

def start := base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 3 6,
  nodeRow 0 7,nodeRow 0 8,nodeRow 0 9,([5,9,10,11],1)]
def top : R := ([3,6,7,9,11,12],3)

theorem occupied :
    Six (start++[top]) ∧ Light 9 start ∧ ¬ClearAt 4 9 start ∧
    ¬Colored (start++[top]) ∧ Ranked (start++[top]) ∧
    rawStep (start++[top]) 0=some (start++[nodeRow 9 11]) ∧
    Raw.case (start++[nodeRow 9 11])=.limit := by
  have s : Six (start++[top]) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have h : Light 9 start := by unfold Light LowSource;decide
  exact ⟨s,h,by unfold ClearAt OnRows;decide,by decide,
    three_jump_light (c:=6) (d:=7) (n:=11) rfl s (colored_ranked (by decide)) h,
    by decide,by decide⟩

end GapExample
#print axioms Failure.not_low
#print axioms Light.flex
#print axioms Flex.no_small
#print axioms SmallExit.shift
#print axioms small_exit_rank
#print axioms light_copy_rank
#print axioms three_jump_flex
#print axioms three_jump_light
#print axioms GapExample.occupied
end LogicUnity.Lanes.AstraA8.Transform
