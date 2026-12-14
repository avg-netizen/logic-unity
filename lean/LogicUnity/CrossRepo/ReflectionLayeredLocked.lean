import LogicUnity.CrossRepo.ReflectionLockedBlockSum
import LogicUnity.CrossRepo.ReflectionTernaryMarkedLadder

/-! Put the same locked active system above each bottom anchor of a
canonical ternary carrier. Local reflection preserves anchors; global
ternary reflection moves whole tested fibres, including fiber facts.
This permits true nesting of active hulls, not endpoint gluing. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered

open ReflectionCompletion.BlockSum (World block point tag lt_iff point_lt
  block_tag point_tag tag_eta)
open RecursiveTriples
set_option linter.unusedSectionVars false

universe u v
variable {I : Type u} {Ω : Type v} [LinearOrder I] [WellFoundedLT I] [LinearOrder Ω]

abbrev Carrier (I : Type u) (Ω : Type v) := World I (WithBot Ω)
def anchor (i : I) : Carrier I Ω := tag i ⊥
def fiber (i : I) (x : Ω) : Carrier I Ω := tag i (x : WithBot Ω)

@[simp] theorem anchor_block (i : I) : block (anchor (Ω := Ω) i)=i := rfl
@[simp] theorem local_block (i : I) (x : Ω) : block (fiber i x)=i := rfl

def Act (S : LockedSys (Ω := Ω)) (xs : List (Carrier I Ω)) (l : ℕ) : Prop :=
  (∃ i ys, xs=ys.map (fiber i) ∧ S.Act ys l) ∨
  (∃ a b c, xs=[anchor a,anchor b,anchor c] ∧ l=1 ∧ T a b c)

private def vertical (i : I) (h : Ω → Ω) (x : Carrier I Ω) : Carrier I Ω :=
  if block x=i then tag i ((point x).map h) else x

@[simp] private theorem vertical_block (i : I) (h : Ω → Ω) (x : Carrier I Ω) :
    block (vertical i h x)=block x := by
  by_cases e : block x=i <;> simp [vertical,e]
@[simp] private theorem vertical_anchor (i j : I) (h : Ω → Ω) :
    vertical i h (anchor (Ω := Ω) j)=anchor j := by
  by_cases e : j=i <;> simp [vertical,anchor,block_tag,e]
@[simp] private theorem vertical_local (i j : I) (h : Ω → Ω) (x : Ω) :
    vertical i h (fiber j x)= if i=j then fiber j (h x) else fiber j x := by
  by_cases e : i=j
  · subst j; simp [vertical,fiber,WithBot.map_coe]
  · simp [vertical,fiber,e,Ne.symm e]

private def horizontal (f : I → I) (x : Carrier I Ω) : Carrier I Ω := tag (f (block x)) (point x)
@[simp] private theorem horizontal_anchor (f : I → I) (i : I) :
    horizontal f (anchor (Ω := Ω) i)=anchor (f i) := rfl
@[simp] private theorem horizontal_local (f : I → I) (i : I) (x : Ω) :
    horizontal f (fiber i x)=fiber (f i) x := rfl

private theorem vertical_response (S : LockedSys (Ω := Ω)) (i : I) (ys : List Ω)
    (z : Ω) (l : ℕ) (fact : S.Act (ys++[z]) l)
    (F : Finset (Carrier I Ω)) (cut : ∀ x∈F,x<fiber i z) :
    ∃ h : Carrier I Ω → Carrier I Ω,
      (∀ x∈F,∀ y∈F,x<y → h x<h y) ∧
      (∀ x∈F,(∀ y∈ys.map (fiber i),x<y) → h x=x) ∧
      (∀ k x y, (ys.map (fiber i))[k]?=some x →
        (ys.map (fiber i))[k+l]?=some y → y∈F → h y=x) ∧
      (∀ xs m, Act S xs m → (∀ x∈xs,x∈F) → Act S (xs.map h) m) := by
  classical
  let E : Ω ↪ Carrier I Ω := ⟨fiber i,fun x y e => WithBot.coe_injective (congrArg point e)⟩
  let G := F.preimage E E.injective.injOn
  have inside (x : Ω) (hx : fiber i x ∈ F) : x∈G := Finset.mem_preimage.mpr hx
  have ltG (x : Ω) (hx : x∈G) : x<z := by
    have fx : fiber i x ∈ F := Finset.mem_preimage.mp hx
    have lt := point_lt (x := fiber i x) (y := fiber i z) rfl (cut _ fx)
    exact WithBot.coe_lt_coe.mp lt
  obtain ⟨h,hm,hf,hp,hk⟩ := S.reflect ys z l fact G ltG
  refine ⟨vertical i h,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    rcases (lt_iff x y).mp xy with strict | ⟨eq,loc⟩
    · exact (lt_iff ..).2 (Or.inl (by simpa using strict))
    by_cases ei : block x=i
    · have ej := eq.symm.trans ei
      apply (lt_iff ..).2
      refine Or.inr ⟨by simpa using eq,?_⟩
      unfold vertical
      rw [if_pos ei,if_pos ej,point_tag,point_tag]
      cases ex : point x using WithBot.recBotCoe with
      | bot =>
        cases ey : point y using WithBot.recBotCoe with
        | bot => simp [ey] at loc
        | coe b => simp [WithBot.map_coe]
      | coe a =>
        have yc : point y ≠ ⊥ := by rw [ex] at loc; intro bad; simp [bad] at loc
        obtain ⟨b,ey⟩ := WithBot.ne_bot_iff_exists.mp yc
        have eaF : fiber i a∈F := by
          have xe : x=fiber i a := by rw [← tag_eta x,ei,ex]; rfl
          exact xe ▸ hx
        have ebF : fiber i b∈F := by
          have ye : y=fiber i b := by rw [← tag_eta y,ej,← ey]; rfl
          exact ye ▸ hy
        have ab : a<b := WithBot.coe_lt_coe.mp (by simpa only [ex,← ey] using loc)
        rw [← ey,WithBot.map_coe,WithBot.map_coe,WithBot.coe_lt_coe]
        exact hm _ (inside _ eaF) _ (inside _ ebF) ab
    · have ej : block y≠i := fun e => ei (eq.trans e)
      simpa [vertical,ei,ej] using xy
  · intro x hx low
    by_cases ei : block x=i
    · cases ex : point x using WithBot.recBotCoe with
      | bot =>
        have e : x=anchor (Ω := Ω) i := by rw [← tag_eta x,ei,ex]; rfl
        rw [e,vertical_anchor]
      | coe a =>
        have e : x=fiber i a := by rw [← tag_eta x,ei,ex]; rfl
        have fixed := hf a (inside _ (e ▸ hx)) (fun w hw => by
          have aw : fiber i a < fiber i w := e ▸ low _ (List.mem_map_of_mem hw)
          exact WithBot.coe_lt_coe.mp (point_lt (x := fiber i a) (y := fiber i w) rfl aw))
        rw [e,vertical_local,if_pos rfl,fixed]
    · simp [vertical,ei]
  · intro k x y ex ey hy
    rw [List.getElem?_map] at ex ey
    obtain ⟨s,ss,rfl⟩ := Option.map_eq_some_iff.mp ex
    obtain ⟨t,tt,rfl⟩ := Option.map_eq_some_iff.mp ey
    rw [vertical_local,if_pos rfl,hp k _ _ ss tt (inside _ hy)]
  · intro xs m act inc
    rcases act with ⟨j,ws,rfl,f⟩ | ⟨a,b,c,rfl,rfl,f⟩
    · by_cases e : i=j
      · subst j
        refine Or.inl ⟨i,ws.map h,?_,hk _ _ f (fun x hx => inside _ (inc _ (List.mem_map_of_mem hx)))⟩
        simp [List.map_map,Function.comp_def]
      · exact Or.inl ⟨j,ws,by simp [List.map_map,Function.comp_def,e],f⟩
    · exact Or.inr ⟨a,b,c,by simp,rfl,f⟩

private theorem horizontal_response (S : LockedSys (Ω := Ω)) {a b c : I} (row : T a b c)
    (F : Finset (Carrier I Ω)) (cut : ∀ x∈F,x<anchor c) :
    ∃ h : Carrier I Ω → Carrier I Ω,
      (∀ x∈F,∀ y∈F,x<y → h x<h y) ∧
      (∀ x∈F,x<anchor a → h x=x) ∧ (anchor b∈F → h (anchor b)=anchor a) ∧
      (∀ xs m, Act S xs m → (∀ x∈xs,x∈F) → Act S (xs.map h) m) := by
  classical
  let G := F.image block
  have mem (x : Carrier I Ω) (hx : x∈F) : block x∈G := Finset.mem_image_of_mem _ hx
  have low {x : Carrier I Ω} {t : I} (lt : x<anchor t) : block x<t := by
    rcases (lt_iff ..).mp lt with h | ⟨_,h⟩
    · exact h
    · exact (not_lt_bot h).elim
  obtain ⟨_,_,R⟩ := (unfold_T ..).1 row
  obtain ⟨f,inc,fix,pin,_,keep⟩ := R G (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact low (cut _ hy))
  refine ⟨horizontal f,?_,?_,?_,?_⟩
  · intro x hx y hy xy
    rcases (lt_iff ..).mp xy with lt | ⟨eq,l⟩
    · exact (lt_iff ..).2 (Or.inl (by simpa [horizontal] using inc _ (mem _ hx) _ (mem _ hy) lt))
    · exact (lt_iff ..).2 (Or.inr ⟨by simp [horizontal,eq],by simpa [horizontal]⟩)
  · intro x hx below
    simp [horizontal,fix _ (mem _ hx) (low below),tag_eta]
  · intro hb
    have mb : b∈G := mem (anchor b) hb
    simp [pin mb]
  · intro xs m act ins
    rcases act with ⟨i,ys,rfl,fact⟩ | ⟨x,y,z,rfl,rfl,t⟩
    · exact Or.inl ⟨f i,ys,by simp [List.map_map,Function.comp_def],fact⟩
    · have fx : anchor x∈F := ins _ (by simp)
      have fy : anchor y∈F := ins _ (by simp)
      have fz : anchor z∈F := ins _ (by simp)
      refine Or.inr ⟨f x,f y,f z,by simp,rfl,?_⟩
      exact (keep _ (mem _ fx) _ (mem _ fy) _ (mem _ fz) ⟨low (cut _ fz),t⟩).2

noncomputable def system (S : LockedSys (Ω := Ω)) : LockedSys (Ω := Carrier I Ω) where
  toSys := ⟨Act S,by
    intro xs z l fact F low
    rcases fact with ⟨i,ys,eq,f⟩ | ⟨a,b,c,eq,rfl,f⟩
    · rcases List.eq_nil_or_concat ys with nil | ⟨ws,q,lst⟩
      · have len := congrArg List.length eq
        simp [nil] at len
      · have roof : z=fiber i q := by simpa [lst] using congrArg List.getLast? eq
        have start : xs=ws.map (fiber i) := by simpa [lst] using congrArg List.dropLast eq
        subst xs
        subst z
        exact vertical_response S i ws q l (by simpa [lst,List.concat_eq_append] using f) F low
    · have ez : z=anchor c := by simpa using congrArg List.getLast? eq
      have es : xs=[anchor a,anchor b] := by simpa using congrArg List.dropLast eq
      subst z
      subst xs
      obtain ⟨h,inc,fix,pin,keep⟩ := horizontal_response S f F low
      refine ⟨h,inc,fun x hx H => fix x hx (H _ (by simp)),?_,keep⟩
      intro k x y ex ey hy
      cases k with
      | zero =>
        cases Option.some.inj ex
        cases Option.some.inj ey
        exact pin hy
      | succ k => cases k <;> simp at ey⟩
  locked := by
    intro xs l act size small lo hi hlo hhi
    rcases act with ⟨i,ys,rfl,f⟩ | ⟨a,b,c,rfl,rfl,_⟩
    · rw [List.getElem?_map] at hlo hhi
      obtain ⟨p,ep,rfl⟩ := Option.map_eq_some_iff.mp hlo
      obtain ⟨q,eq,rfl⟩ := Option.map_eq_some_iff.mp hhi
      rintro ⟨x,px,xq⟩
      have xi : block x=i := by
        rcases (lt_iff ..).mp px with lt | ⟨e,_⟩
        · rcases (lt_iff ..).mp xq with gt | ⟨e,_⟩
          · exact (lt_asymm lt gt).elim
          · exact e
        · exact e.symm
      have e : point x≠⊥ := by
        have lower := point_lt (x := fiber i p) (y := x) (show i=block x from xi.symm) px
        intro bad
        rw [bad] at lower
        exact not_lt_bot lower
      obtain ⟨t,et⟩ := WithBot.ne_bot_iff_exists.mp e
      have pt : p<t := WithBot.coe_lt_coe.mp (by simpa only [fiber,point_tag,← et] using
        (point_lt (x := fiber i p) (y := x) (show i=block x from xi.symm) px))
      have tq : t<q := WithBot.coe_lt_coe.mp (by simpa only [fiber,point_tag,← et] using
        (point_lt (x := x) (y := fiber i q) (show block x=i from xi) xq))
      exact S.locked ys _ f (by simpa using size) small _ _ ep eq ⟨t,pt,tq⟩
    · omega

theorem local_fact (S : LockedSys (Ω := Ω)) (i : I) {xs : List Ω} {l : ℕ}
    (f : S.Act xs l) : (system S).Act (xs.map (fiber i)) l :=
  Or.inl ⟨i,xs,rfl,f⟩

theorem horizontal_fact (S : LockedSys (Ω := Ω)) {a b c : I}
    (t : T a b c) : (system S).Act [anchor a,anchor b,anchor c] 1 :=
  Or.inr ⟨a,b,c,rfl,rfl,t⟩

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered.system
