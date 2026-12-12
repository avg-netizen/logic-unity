import LogicUnity.Lanes.AstraA8.Terminal

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

/-- Insert d rows just before p and translate the old suffix. -/
structure Insert (p : ℕ) (T : Pat) (d : ℕ) (K : Pat) : Prop where
  pre : T.take (p-1) <+: K
  len : K.length=T.length+d
  tailEq : K.drop (p+d-1)=(T.drop (p-1)).map (mapRow (sh p d))

def Flex (p : ℕ) (T : Pat) :=
  ∀ d K, Insert p T d K → Six K → A (K.take (p+d-1)) → A K

theorem Insert.zero (p : ℕ) (T : Pat) : Insert p T 0 T :=
  ⟨List.take_prefix ..,rfl,by simp [List.map_congr_left (f:=mapRow (sh p 0)) (g:=id)
    (l:=T.drop (p-1)) (fun r _=>mapRow_zero p r)]⟩

theorem Insert.trans (a : Insert p T d K) (b : Insert (p+d) K e P)
    (pos : 3≤p) (le : p≤T.length) : Insert p T (d+e) P := by
  refine ⟨(List.prefix_of_prefix_length_le a.pre (List.take_prefix _ K)
    (by rw [List.length_take,List.length_take,a.len];omega)).trans b.pre,
    by rw [b.len,a.len,Nat.add_assoc],?_⟩
  rw [←Nat.add_assoc,b.tailEq,a.tailEq,List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,sh]
  split_ifs <;> omega

theorem Flex.lift (a : Flex p T) (b : Insert p T d K) (pos : 3≤p) (le : p≤T.length) :
    Flex (p+d) K := by
  intro e P h s r
  exact a _ _ (b.trans h pos le) s (by rwa [←Nat.add_assoc])

theorem Link.strict (v : Test o V) (l : Link o V t W q) :
    ∃ B, W=o.out B ∧ OnRows o.S B ∧ Valid (o.H++B) ∧ Clean (o.H++B) ∧
      TransGen (StepR rawStep) (o.H++B) (o.H++V) ∧
      ∃ u, q=mapRow o.f u ∧ A (o.H++B++[u]) ∧
        RawLiteralReach.Reaches (o.H++V) (o.H++B++[u]) ∧
        TransGen (StepR rawStep) (o.H++B) (o.H++B++[u]) := by
  obtain ⟨_,_,B,u,_,_,_,s,path,x,g,a,eq,image,_⟩ := l
  have b := v.left.trans (List.prefix_append o.H B)
  have lt := earlier x g a b (List.prefix_append ..) (by simp)
  refine ⟨_,eq,fun _ m=>s _ (List.mem_append_left _ m),x.prefix b (List.prefix_append ..),
    clean_pre g (List.prefix_append ..),?_,u,image,a,path,lt⟩
  rcases reflTransGen_iff_eq_or_transGen.mp path with e|h
  · rwa [e]
  exact lt.trans h

def relocate (o : Op) (p d : ℕ) (K : Pat) : Op :=
  ⟨o.H,K,o.S,sh p d ∘ o.f,fun _=>True⟩

theorem relocate_test (v : Test o V) (pos : 3≤p) (le : p≤o.K.length)
    (ins : Insert p o.K d K) (sk : Six K) (ak : A K)
    (s : OnRows o.S B) (x : Valid (o.H++B)) (g : Clean (o.H++B)) (a : A (o.H++B))
    (out : Six ((relocate o p d K).out B)) : Test (relocate o p d K) B := by
  have F := v.ren
  have h := F.le
  refine ⟨⟨F.baseLen,by change o.H.length≤K.length;rw [ins.len];omega,F.small,?_,F.high,?_,
    fun dx dy l=>shift_mono _ _ (F.lt dx dy l)⟩,v.left,sk.1.starts,ak,trivial,s,x,g,a,out.1,out.2.1⟩
  · intro x l
    change sh p d (o.f x)=x
    rw [F.fix _ l,sh,if_pos (by omega)]
  intro x l
  change sh p d (o.f x)=x+(K.length-o.H.length)
  change o.H.length<x at l
  rw [F.shift _ l,sh,if_neg (by omega),ins.len];omega

/-- A failed lift has a linked exit whose whole prefix can itself be
lifted. The source of the appended part descends even across repeated
insertions. -/
theorem peak (v : Test o V) (s : Six (o.out V)) (bad : ¬A (o.out V))
    (pos : 3≤p) (le : p≤o.K.length) (flex : Flex p o.K) :
    ∃ d K B t W q, Insert p o.K d K ∧ Test (relocate o p d K) B ∧
      RawLiteralReach.Reaches (o.H++V) (o.H++B) ∧
      Link (relocate o p d K) B t W q ∧ Failure W q ∧ Origin V t ∧ Flex (p+d) W := by
  let E := fun x b sig=>∃ y∈V,src y=x ∧ hd y=b ∧ stamp y=sig
  let F (X : Pat) := ∃ d K B, Insert p o.K d K ∧ Test (relocate o p d K) B ∧
    X=o.H++B ∧ RawLiteralReach.Reaches (o.H++V) X ∧
    Mark o.H.length o.S E B ∧ Six ((relocate o p d K).out B) ∧ ¬A ((relocate o p d K).out B)
  have init : F (o.H++V) := by
    have eq : (relocate o p 0 o.K).out V=o.out V := by
      have z : sh p 0=id := by funext x; simp [sh]
      simp [Op.out,relocate,z]
    have sk := six_closed.pre s (List.prefix_append ..) v.right
    exact ⟨0,_,V,.zero ..,relocate_test v pos le (.zero ..) sk v.start v.supported v.valid
      v.clean v.ranked (by rwa [eq]),rfl,.refl _,
      ⟨v.supported,fun t m _=>⟨t,m,rfl,rfl,rfl⟩⟩,by rwa [eq],by rwa [eq]⟩
  suffices ∃ X, F X ∧ ∀ Y, TransGen (StepR rawStep) Y X → ¬F Y by
    obtain ⟨_,⟨d,K,B,i,test,rfl,path,mark,out,no⟩,minimal⟩ := this
    have sk := six_closed.pre out (List.prefix_append ..) test.right
    obtain ⟨C,t,rfl,l,f⟩ := direct test out no (E:=E) mark (by
      intro U lt x g m s
      by_contra n
      have a := acc_transGen_iff.mp ((acc_transGen_iff.mpr test.ranked).inv lt)
      exact minimal _ lt ⟨d,K,U,i,relocate_test v pos le i sk test.start m.1 x g a s,
        rfl,path.trans lt.to_reflTransGen,m,s,n⟩)
    refine ⟨d,K,C++[t],t,_,_,i,test,path,l,f,mark.2 _ l.1 l.2.1,?_⟩
    have m : Mark o.H.length o.S E C := mark.sub (List.subset_append_left ..)
    have x := test.valid
    have g := test.clean
    have a := test.ranked
    rw [←List.append_assoc] at x g a
    have sub := test.left.trans (List.prefix_append _ C)
    have lt := earlier x g a sub (List.prefix_append ..) (by simp)
    rw [List.append_assoc] at lt
    have xc := x.prefix sub (List.prefix_append ..)
    have gc := clean_pre g (List.prefix_append _ [t])
    intro e Y j sy ay
    by_contra fail
    let L := Y.take (K.length+e)
    have len : Y.length=K.length+C.length+e := by
      simpa [relocate,Op.out] using j.len
    have ll : L.length=K.length+e := by rw [List.length_take];omega
    have kd := i.len
    have jk : Insert (p+d) K e L := by
      have b := j.pre
      change (K++_).take _ <+: Y at b
      rw [List.take_append_of_le_length (by omega)] at b
      refine ⟨List.prefix_of_prefix_length_le b (List.take_prefix ..)
        (by rw [List.length_take];omega),ll,?_⟩
      have y := j.tailEq
      change _=(List.drop _ (K++_)).map _ at y
      rw [List.drop_append_of_le_length (by omega),List.map_append] at y
      unfold L
      rw [List.drop_take,y,List.take_append_of_le_length
        (by simp only [List.length_map,List.length_drop];omega)]
      exact List.take_of_length_le (by simp only [List.length_map,List.length_drop];omega)
    have i' := i.trans jk pos le
    have bl : base<+:L := List.prefix_of_prefix_length_le sy.1.starts (List.take_prefix ..)
      (by change 2≤L.length;omega)
    have sl := six_closed.pre sy (List.take_prefix ..) bl
    have al := flex _ _ i' sl (by
      unfold L;rw [List.take_take,min_eq_left (by omega),←Nat.add_assoc]; exact ay)
    have eq : (relocate o p (d+e) L).out C=Y := by
      have y := j.tailEq
      change _=(List.drop _ (K++C.map _)).map _ at y
      rw [List.drop_append_of_le_length (by omega),List.map_append] at y
      have tail := congrArg (List.drop (K.length-(p+d-1))) y
      simp only [List.drop_drop] at tail
      rw [show p+d+e-1+(K.length-(p+d-1))=K.length+e by omega,
        show K.length-(p+d-1)=((K.drop (p+d-1)).map (mapRow (sh (p+d) e))).length by
          simp,List.drop_left] at tail
      change L++_=Y
      conv_rhs => rw [←List.take_append_drop (K.length+e) Y,tail]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [relocate,Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
      apply List.map_congr_left
      intro a _
      simp only [Function.comp_apply,sh]
      split_ifs <;> omega
    have aa := acc_transGen_iff.mp ((acc_transGen_iff.mpr test.ranked).inv lt)
    exact minimal _ lt ⟨_,_,C,i',relocate_test v pos le i' sl al m.1 xc gc aa (by rwa [eq]),
      rfl,path.trans lt.to_reflTransGen,m,by rwa [eq],by rwa [eq]⟩
  have aux : ∀ X, Acc (TransGen (StepR rawStep)) X → F X →
      ∃ Y, F Y ∧ ∀ Z, TransGen (StepR rawStep) Z Y → ¬F Z := by
    intro X h
    induction h with
    | intro X _ ih =>
      intro f
      by_cases m : ∀ Y, TransGen (StepR rawStep) Y X → ¬F Y
      · exact ⟨X,f,m⟩
      push Not at m
      obtain ⟨Y,l,g⟩ := m
      exact ih _ l g
  exact aux _ (acc_transGen_iff.mpr v.ranked) init

#print axioms peak
end LogicUnity.Lanes.AstraA8.Transform
