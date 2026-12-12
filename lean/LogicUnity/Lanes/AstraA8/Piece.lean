import LogicUnity.Lanes.AstraA8.Inner

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}


/-- V starts after n rows. Its source must be a strict raw descendant of U.
Keep the source context when cropping the left end of the interval. -/
def Piece (U : Pat) (n : ℕ) (V : Pat) :=
  ∃ H B S f, Ren H.length n S f ∧ OnRows S B ∧ Valid (H++B) ∧ Clean (H++B) ∧
    A (H++B) ∧ TransGen (StepR rawStep) (H++B) U ∧ V=B.map (mapRow f)

variable {n m : ℕ} {U : Pat} {S : ℕ→Prop} {f : ℕ→ℕ}

theorem Link.piece (v : Test o V) (l : Link o V t W q) :
    ∃ D, W=o.K++D ∧ Piece (o.H++V) o.K.length D := by
  obtain ⟨B,e,s,x,g,lt,_⟩ := l.strict v
  exact ⟨_,e,o.H,B,o.S,o.f,v.ren,s,x,g,
    acc_transGen_iff.mp ((acc_transGen_iff.mpr v.ranked).inv lt),lt,rfl⟩

theorem Piece.take (s : Piece U n V) (k : ℕ) : Piece U n (V.take k) := by
  obtain ⟨H,B,S,f,F,d,x,g,a,lt,rfl⟩ := s
  have pre : H++B.take k <+: H++B :=
    ⟨B.drop k,by rw [List.append_assoc,List.take_append_drop]⟩
  have h := F.baseLen
  have baseP := List.prefix_of_prefix_length_le x.starts pre (by
    change 2≤_;rw [List.length_append];omega)
  refine ⟨H,B.take k,S,f,F,fun _ m=>d _ (List.mem_of_mem_take m),x.prefix baseP pre,
    clean_pre g pre,acc_pre x g a baseP pre,?_,by rw [List.map_take]⟩
  rcases pre.length_le.eq_or_lt with eq|l
  · rwa [pre.eq_of_length eq]
  exact (earlier x g a baseP pre l).trans lt

theorem Piece.drop (s : Piece U n V) (k : ℕ) (le : k≤V.length) :
    Piece U (n+k) (V.drop k) := by
  obtain ⟨H,B,S,f,F,d,x,g,a,lt,rfl⟩ := s
  rw [List.length_map] at le
  have l : (H++B.take k).length=H.length+k := by simp [le]
  have e : H++B.take k++B.drop k=H++B := by simp [List.append_assoc]
  refine ⟨H++B.take k,B.drop k,S,f,?_,fun _ m=>d _ (List.mem_of_mem_drop m),
    by rwa [e],by rwa [e],by rwa [e],by rwa [e],by rw [List.map_drop]⟩
  rw [l]
  have := F.le
  have := F.baseLen
  exact ⟨by omega,by omega,F.small,F.fix,fun _ h=>F.high _ (by omega),
    fun _ h=>by rw [F.shift _ (by omega)];omega,F.lt⟩

theorem Piece.map (s : Piece U n V) (G : Ren n m S f) (d : OnRows S V) :
    Piece U m (V.map (mapRow f)) := by
  obtain ⟨H,B,T,g,F,h,x,c,a,lt,rfl⟩ := s
  have := F.le
  have := G.le
  refine ⟨H,B,fun i=>T i ∧ S (g i), f ∘ g,⟨F.baseLen,by omega,
    fun i l=>⟨F.small _ l,by rw [F.fix _ l];exact G.small _ l⟩,
    fun i l=>by simp [F.fix _ l,G.fix _ l],
    fun i l=>⟨F.high _ l,G.high _ (by rw [F.shift _ l];omega)⟩,
    fun i l=>by rw [Function.comp_apply,G.shift _ (by rw [F.shift _ l];omega),F.shift _ l];omega,
    fun i j l=>G.lt i.2 j.2 (F.lt i.1 j.1 l)⟩,?_,x,c,a,lt,?_⟩
  · exact fun y my i mi=>⟨h y my i mi,d _ (List.mem_map_of_mem my) _ (List.mem_map_of_mem mi)⟩
  simp only [List.map_map]
  apply List.map_congr_left
  intro y _
  simp [mapRow,List.map_map]

theorem Piece.shift (s : Piece U n V) (lo : 3≤p) (le : p≤n+1) (d : ℕ) :
    Piece U (n+d) (V.map (mapRow (sh p d))) := by
  have F := shift_ren lo d
  apply s.map (S:=fun _=>True) _ (fun _ _ _ _=>trivial)
  exact ⟨by omega,by omega,F.small,F.fix,fun _ _=>trivial,fun _ l=>by
    rw [sh,if_neg (by omega)];omega,F.lt⟩

def Trial (U K V : Pat) (a : Op) :=
  ∃ B, Test a B ∧ a.K=K ∧ a.out B=K++V ∧
    TransGen (StepR rawStep) (a.H++B) U ∧ ∀ D, Test a D → D=B

theorem Piece.trial (s : Piece U K.length V) (six : Six (K++V)) (ak : A K) :
    ∃ a, Trial U K V a := by
  obtain ⟨H,B,S,f,F,d,x,g,a,lt,rfl⟩ := s
  have hb := List.prefix_of_prefix_length_le x.starts (List.prefix_append H B) F.baseLen
  have kb := List.prefix_of_prefix_length_le six.1.starts (List.prefix_append ..)
    (F.baseLen.trans F.le)
  exact ⟨⟨H,K,S,f,fun D=>D=B⟩,B,⟨F,hb,kb,ak,rfl,d,x,g,a,six.1,six.2.1⟩,
    rfl,rfl,lt,fun _ v=>v.allowed⟩

theorem trial_iff {a : Op} (s : Trial U K V a) : Acc JumpRequest a ↔ A (K++V) := by
  obtain ⟨B,t,_,e,_,only⟩ := s
  rw [←jump_iff,←e]
  exact ⟨fun u=>u B t,fun u D v=>by rw [only _ v];exact u⟩

#print axioms Piece.map
#print axioms Piece.trial
#print axioms trial_iff
end LogicUnity.Lanes.AstraA8.Transform
