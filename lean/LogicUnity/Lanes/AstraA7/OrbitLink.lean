import LogicUnity.Lanes.AstraA7.OrbitNine
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open AstraA9 (w4 w5 w6)

def linked : Pat := base++[w5 0 1 2 3,w6 0 1 2 3 4,w5 0 1 2 5,w4 3 4 6]

/-- A base root cannot intervene immediately before this translated entry. -/
def GoodLink (r : R) : Pat → Prop
  | [] => True
  | x::xs => (r=w5 0 1 2 5 → x≠w4 3 4 6) ∧ GoodLink x xs

def Links (D : Pat) := ∀ r,GoodLink r D

theorem Links.cat (d : Links D) (e : Links E) : Links (D++E) := by
  intro r
  have go : ∀ s,GoodLink s D → GoodLink s (D++E) := by
    clear d
    induction D with
    | nil => exact fun s _=>e s
    | cons y ys ih => exact fun s a=>⟨a.1,ih y a.2⟩
  exact go r (d r)

theorem clear_link (h : w5 0 1 2 5∉D) (a : r≠w5 0 1 2 5) : GoodLink r D := by
  induction D generalizing r with
  | nil => trivial
  | cons x xs ih =>
    simp at h
    exact ⟨fun t=>(a t).elim,ih h.2 (Ne.symm h.1)⟩

theorem rows_links (h b c i) (w : RawPairWords.Word) : Links (rows h b c i w) := by
  induction w generalizing i with
  | nil => exact fun _=>trivial
  | cons x w ih =>
    intro r
    refine ⟨fun _=>?_,ih _ _⟩
    cases x <;> simp [row,w4]

theorem Script.links {a : Role} (p : Script a S) :
    Links S ∧ (∀ i j,a=.block i j → w5 0 1 2 5∉S) := by
  induction p with
  | extend _ _ s t | seq _ _ s t | nest _ _ s t =>
    exact ⟨s.1.cat t.1,by simp⟩
  | child _ _ s t =>
    exact ⟨s.1.cat t.1,fun _ _ _ m=>(List.mem_append.mp m).elim
      (s.2 _ _ rfl) (t.2 _ _ rfl)⟩
  | @replay i j D S hi ij d _ s _ =>
    have u := s.2 i j rfl
    have v : w5 0 1 2 5∉tr (substAt .start i j (j+D.length)) S := by
      intro m
      obtain ⟨⟨x,n⟩,_,e⟩ := List.mem_map.mp m
      cases x with
      | nil => simp [mapRow,w5] at e
      | cons x xs =>
        have z : substAt .start i j (j+D.length) x=0 :=
          (List.cons.inj (congrArg Prod.fst e)).1
        simp [substAt,Site.h,Site.b,Site.c] at z
        split_ifs at z <;> omega
    have pos := (show Block arena Site.start i j D from d.sound).1
    refine ⟨?_,fun _ _ _ m=>(List.mem_append.mp m).elim u v⟩
    cases D with
    | nil => contradiction
    | cons x xs =>
      intro r
      exact ⟨(s.1 r).1,clear_link (by simp at u;exact fun m=>(List.mem_append.mp m).elim u.2 v) (by simp at u;exact Ne.symm u.1)⟩
  | read _ _ t => exact ⟨t.1,by simp⟩
  | ribbon _ _ _ t =>
    exact ⟨t.1.cat (Links.cat (fun _=>by simp [GoodLink,rowNode,pointRow,faceRow,w4])
      (rows_links _ _ _ _ _)),by simp⟩
  | cap _ t | face _ t =>
    exact ⟨t.1.cat (fun _=>by simp [GoodLink,capRow,faceRow,w4]),by simp⟩
  | seed | node | root | pair =>
    simp [Links,GoodLink,rowNode,pointRow,rowRoot,duo,translated,row,Stages.pair,w4,w5,Site.c]

#print axioms Links.cat
#print axioms clear_link
#print axioms rows_links
#print axioms Script.links
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
