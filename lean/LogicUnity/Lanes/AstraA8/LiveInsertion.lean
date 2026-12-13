import LogicUnity.Lanes.AstraA8.FrameInsertions

/-! Specialize A7 Insertions to the carried history through one
last root. Keep the split and pointer exclusions verbatim. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableFrontier RawCallOrder
open RawMacroLeaves RawTransientClosure RawRelativeClosure RawUnderExact
open LogicUnity.Lanes.AstraA (Named.bo)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation (root_copy)
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame)
variable {h b c d e i j k n m : ℕ} {P U V W D S T E X Z : Pat} {f g : ℕ → ℕ}

def AtRoot (P : Pat) (h j : ℕ) (D : Pat) (c : ℕ) :=
  let S := body h (h+1) c (oldRoot j)
  let i := c+S.length
  let k := c+(5+2*j-2)
  let Z := host P h++D++S
  let X := Z++tr (action h (h+1) i k) D
  let H := Z.take (k-1)
  let B := Z.drop (k-1)
  Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c k i]) →
  ¬ Split h c k S → AstraA9.Live Z (.aim k) → Under X (ask Z k) → Ranked (ask Z k) →
  ∀ G : Pat,Sequence k B G → (∀ n,G≠copies k B n) → Ranked (H++G) →
    let Y := H++G++tr (sh k G.length) B
    Under X Y → ¬ Under (ask Z k) Y → Ranked Y

theorem oldRoot_output (P : Pat) (h j : ℕ) (D : Pat) (c : ℕ) :
    let S := body h (h+1) c (oldRoot j)
    let i := c+(3+2*j)
    let Z := host P h++D++S
    c+S.length=i+1 ∧ c+(5+2*j-2)=i ∧
    Z=pairHead P h D c j++[w5 h (h+1) c i] ∧
    Z++[pointRow h (h+1) c i (i+1)]=newFrame P h D c j := by
  have eq : tr (rename h (h+1) c) [rt (5+2*j)]=[w5 h (h+1) c (c+(3+2*j))] := by
    simp [tr,rename,rt,w5,mapRow]
    split_ifs <;> omega
  dsimp only [oldRoot]
  rw [body_add (bare_under _).2.1,eq,←List.append_assoc]
  refine ⟨by rw [List.length_append,run_length,List.length_singleton];omega,by omega,rfl,?_⟩
  unfold newFrame frameAt frame runAt
  rw [show 1+2*(j+1)=3+2*j by omega]
  rfl

theorem PairStage.atRoot_iff (s : PairStage P h j D c)
    (a : ReadyAt P h (oldRoot j) (5+2*j)) :
    Ranked (readFrame P h D c j) ↔ AtRoot P h j D c := by
  obtain ⟨len,cut,z,u⟩ := oldRoot_output P h j D c
  have m := s.insertion_iff
  dsimp only at m
  rw [m]
  unfold AtRoot
  dsimp only
  rw [cut,len,←z]
  have x : readFrame P h D c j = host P h++D++body h (h+1) c (oldRoot j)++
      tr (action h (h+1) (c+(3+2*j)+1) (c+(3+2*j))) D := by rw [z];rfl
  rw [x]
  constructor
  · exact fun mix _ _ _ _ _ _ G seq diff rg y _=>mix G seq diff rg y
  intro ins
  have path := u.symm ▸ s.frame_under
  by_cases split : Split h c (c+(3+2*j)) (body h (h+1) c (oldRoot j))
  · rw [←len] at path ⊢
    exact mixed_of_split s.high s.address s.size s.inside s.receiver split path
  have sz := pairHead_size (j:=j) s.address s.size
  obtain ⟨pre,rp,l,_⟩ := a.pointer s.high s.address s.size s.inside s.receiver rfl cut
    (by rw [z,List.length_append,List.length_singleton,sz]) path
  have g := AstraA9.under_floor _ (sub s.read_under (by rw [x];exact pre))
  intro G seq diff rg y
  by_contra no
  apply no
  exact ins (by rw [z];exact s.root) path split l pre rp G seq diff rg y
    (fun under=>no (under_rank g.valid g.stable rp under).2.2)

theorem long_frame_iff_atRoot : LongFrame ↔
    ∀ n j,j<n → ∀ D c,PairStage (Floor.bare (n+1)) (5+2*n) j D c →
      1<D.length → AtRoot (Floor.bare (n+1)) (5+2*n) j D c := by
  exact ⟨fun t n j lt D c s big=>(s.atRoot_iff (s.ready lt)).mp (t n j lt D c s big),
    fun t n j lt D c s big=>(s.atRoot_iff (s.ready lt)).mpr (t n j lt D c s big)⟩

theorem long_frame_of_insertions
    (ins : ∀ n,Ranked (Floor.bare (n+1)) → Insertions (Floor.bare (n+1)) (5+2*n)) :
    LongFrame :=
  long_frame_iff_atRoot.mpr fun n _ lt D c s big=>
    ins n s.start _ _ (s.ready lt) D c s.size big s.inside s.receiver

#print axioms oldRoot_output
#print axioms PairStage.atRoot_iff
#print axioms long_frame_iff_atRoot
#print axioms long_frame_of_insertions
end LogicUnity.Lanes.AstraA8.Transform
