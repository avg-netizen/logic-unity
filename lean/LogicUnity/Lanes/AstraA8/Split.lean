import LogicUnity.Lanes.AstraA8.Piece

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}


variable {U X : Pat}

theorem Link.interval (v : Test o V) (l : Link o V t T r)
    (lt : o.K.length<p) (le : p≤T.length) (i : Insert p T d K) :
    Piece (o.H++V) (p+d-1) (K.drop (p+d-1)) := by
  obtain ⟨D,e,h⟩ := l.piece v
  rw [i.tailEq,e,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
  rw [e,List.length_append] at le
  have a := h.drop (p-1-o.K.length) (by omega)
  have b := v.ren.baseLen.trans v.ren.le
  convert a.shift (show 3≤p by omega) (by omega) d using 1
  omega

/-- Split the actual second copy at the end of the shifted old interval.
The remainder comes from a strict descendant of the previous test input. -/
theorem split_copy (f : Failure W q) (hi : 3≤hd q)
    (v : Test o B) (l : Link o B t W q)
    (le : cutLo q≤o.K.length) (up : o.K.length<cutHi q) :
    ∃ D, let E := o.K.drop (cutLo q-1);
          spanRows W q=E++D ∧
          Piece (o.H++B) (W.length+E.length) (D.map (mapRow (act q))) := by
  have u := rowAt_last f.six.1
  have lo : 3≤cutLo q := hi.trans (head_le_cut u.increasing u.step_fits)
  obtain ⟨C,e,s⟩ := l.piece v
  let E := o.K.drop (cutLo q-1)
  let D := C.take (cutHi q-o.K.length-1)
  have len : E.length=o.K.length-(cutLo q-1) := List.length_drop
  have eq : spanRows W q=E++D := by
    rw [e,spanRows,List.drop_append_of_le_length (by omega),List.take_append,
      List.take_of_length_le (by rw [List.length_drop];omega),List.length_drop,
      show cutHi q-cutLo q-(o.K.length-(cutLo q-1))=cutHi q-o.K.length-1 by omega]
  have ren : Ren o.K.length (W.length+E.length) (Dom q) (act q) := by
    have F := act_ren u hi
    have := l.data.1.length_le
    exact ⟨by omega,by omega,F.small,F.fix,fun _ h=>F.high _ (by omega),
      fun _ h=>by rw [F.shift _ (by omega)];omega,F.lt⟩
  refine ⟨D,eq,(s.take _).map ren ?_⟩
  exact fun _ m=>(bad_fit f.six.1 f.pre f.start f.fail hi).dom _
    (by rw [eq];exact List.mem_append_right _ m)

/-- Either the retained interval fails by itself, or the part after
it is a failed trial on a strict descendant of the link's ranked input. -/
theorem fork_copy (f : Failure W q) (hi : 3≤hd q)
    (v : Test o B) (l : Link o B t W q)
    (le : cutLo q≤o.K.length) (up : o.K.length<cutHi q) :
    let E := o.K.drop (cutLo q-1)
    let M := E.map (mapRow (act q))
    Six (W++M) ∧ (¬A (W++M) ∨
      ∃ D a, spanRows W q=E++D ∧ Trial (o.H++B) (W++M) (D.map (mapRow (act q))) a ∧
        Six (W++M++D.map (mapRow (act q))) ∧ ¬Acc JumpRequest a) := by
  intro E M
  obtain ⟨D,eq,s⟩ := split_copy f hi v l le up
  obtain ⟨_,six,no⟩ := f.copy hi
  change Six (W++(spanRows W q).map (mapRow (act q))) at six
  change ¬A (W++(spanRows W q).map (mapRow (act q))) at no
  rw [eq,List.map_append,←List.append_assoc] at six no
  refine ⟨six_closed.pre six (List.prefix_append ..)
    (f.pre.starts.trans (List.prefix_append ..)),?_⟩
  by_cases a : A (W++M)
  · right
    have len : (W++M).length=W.length+E.length := by simp [M]
    rw [←len] at s
    obtain ⟨b,u⟩ := s.trial six a
    exact ⟨D,b,eq,u,six,fun h=>no ((trial_iff u).mp h)⟩
  exact .inl a

theorem two_sources (f : Failure W q) (hi : 3≤hd q)
    (v : Test o B) (l : Link o B t W q)
    (le : cutLo q≤o.K.length) (up : o.K.length<cutHi q)
    (old : Piece U (cutLo q-1) (o.K.drop (cutLo q-1))) :
    let E := o.K.drop (cutLo q-1)
    let M := E.map (mapRow (act q))
    ∃ a, ¬Acc JumpRequest a ∧
      ((Trial U W M a ∧ Six (W++M)) ∨
       ∃ D, spanRows W q=E++D ∧ Trial (o.H++B) (W++M) (D.map (mapRow (act q))) a ∧
        Six (W++M++D.map (mapRow (act q)))) := by
  intro E M
  obtain ⟨s,n|⟨D,a,eq,test,six,n⟩⟩ := fork_copy f hi v l le up
  · obtain ⟨D,eq,_⟩ := split_copy f hi v l le up
    have sm := old.map (act_ren (rowAt_last f.six.1) hi)
      (fun _ m=>(bad_fit f.six.1 f.pre f.start f.fail hi).dom _
        (by rw [eq];exact List.mem_append_left _ m))
    obtain ⟨b,u⟩ := sm.trial s f.start
    exact ⟨b,fun h=>n ((trial_iff u).mp h),.inl ⟨u,s⟩⟩
  exact ⟨a,n,.inr ⟨D,eq,test,six⟩⟩

#print axioms Link.interval
#print axioms two_sources
end LogicUnity.Lanes.AstraA8.Transform
