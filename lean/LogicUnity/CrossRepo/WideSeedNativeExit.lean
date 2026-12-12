import LogicUnity.CrossRepo.WideStoreMachine
import LogicUnity.CrossRepo.WideSeedNumeric

/-! The full wide seed reduces to its actual native
read leaves. Archive normalization is rank-neutral;
its budget proves descent, not ordinal gain. -/
namespace LogicUnity.CrossRepo.WideSeedNativeExit

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideStoreMachine WideStoreControl WideFourthEndpoints WideFourthBare
open LogicUnity.CrossRepo.WideSeedNumeric WidePackedChildStep WidePackedX WideArchiveStore
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves

noncomputable def start (i : Args) : GoodState (2^(i.1+1)-2) := by
  rcases i with ⟨m,l,x,j,y,z,t,w⟩
  let spec := fourthCold_word_store m l x j y z t w
  let V := Classical.choose spec
  let info := Classical.choose_spec spec
  let D := Classical.choose info.2.2.1
  have cert := Classical.choose_spec info.2.2.1
  have word : V.packed.word≠[] := by
    obtain ⟨p,eq⟩ := info.2.1
    rw [eq]
    simp
  exact ⟨.x (ColdWord.frame V) V.packed D cert.1 word (Or.inl rfl),cert.2⟩

theorem start_code (i : Args) : (start i).1.code=endpoint i := by
  rcases i with ⟨m,l,x,j,y,z,t,w⟩
  exact ColdWord.frame_shape (Classical.choose (fourthCold_word_store m l x j y z t w))

abbrev NativeLeaves (i : Args) := Leaves (grammar (width_even i.1)) (start i)

abbrev AllNative := Σ i : Args,NativeLeaves i

theorem leaf_native (p : AllNative) :
    ∃ S : GoodState (2^(p.1.1+1)-2), ∃ T : Terminal S.1,p.2.1=T.chart.read := by
  obtain ⟨i,⟨Q,S,_,out⟩⟩ := p
  obtain ⟨T,h⟩ := terminal_cert (width_even i.1) out
  exact ⟨S,T,h⟩

theorem start_ranked (i : Args) :
    Ranked (endpoint i) ↔ ∀ p : NativeLeaves i,Ranked p.1 := by
  rw [←start_code i]
  constructor
  · intro h p
    obtain ⟨Q,T,path,out⟩ := p
    exact ((grammar (width_even i.1)).rank_iff_all_exits (start i)).mp h T Q path out
  · intro h
    exact ((grammar (width_even i.1)).rank_iff_all_exits (start i)).mpr
      (fun T Q path out=>h ⟨Q,T,path,out⟩)

theorem start_rank_value (i : Args) (h : Ranked (endpoint i)) :
    value (endpoint i)=⨆ p : NativeLeaves i,value p.1 := by
  have h' : HasRankRaw (start i).1.code (value (endpoint i)) := by rw [start_code]; exact value_rank h
  exact (numeric (width_even i.1)).raw_rank_eq_sup_leaves h'

theorem seed_native_ranked :
    Ranked LogicUnity.CrossRepo.WideCompletionWord.seed ↔ ∀ p : AllNative,Ranked p.2.1 := by
  constructor
  · intro h
    have a := seed_rank_iff_fourth_cold.mp h
    rintro ⟨⟨m,l,x,j,y,z,t,w⟩,q⟩
    exact (start_ranked ⟨m,l,x,j,y,z,t,w⟩).mp (a m l x j y z t w) q
  · intro h
    exact seed_rank_iff_fourth_cold.mpr
      (fun m l x j y z t w=>(start_ranked ⟨m,l,x,j,y,z,t,w⟩).mpr (fun q=>h ⟨_,q⟩))

theorem seed_native_numeric {α : Ordinal.{0}} :
    HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed α ↔
      (∀ p : AllNative,Ranked p.2.1) ∧ α=⨆ p : AllNative,value p.2.1 := by
  have proof (all : ∀ p : AllNative,Ranked p.2.1) :
      HasRankRaw LogicUnity.CrossRepo.WideCompletionWord.seed (⨆ p : AllNative,value p.2.1) := by
    have e (i : Args) : Ranked (endpoint i) := (start_ranked i).mpr (fun p=>all ⟨i,p⟩)
    have rank := seed_sup_fourth (fun i=>value (endpoint i)) (fun i=>value_rank (e i))
    have g : (⨆ i : Args,value (endpoint i))=⨆ p : AllNative,value p.2.1 := by
      have h := congrArg (fun f : Args→Ordinal.{0}=>⨆ i,f i) (funext fun i=>start_rank_value i (e i))
      exact h.trans (sigma_sup (fun p : AllNative=>value p.2.1))
    exact g ▸ rank
  constructor
  · intro h
    have all := seed_native_ranked.mp ⟨α,h⟩
    exact ⟨all,hasRankRaw_unique h (proof all)⟩
  · rintro ⟨all,rfl⟩
    exact proof all

end LogicUnity.CrossRepo.WideSeedNativeExit

#print axioms LogicUnity.CrossRepo.WideSeedNativeExit.leaf_native
#print axioms LogicUnity.CrossRepo.WideSeedNativeExit.seed_native_numeric
