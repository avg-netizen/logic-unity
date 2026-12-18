import LogicUnity.CrossRepo.DotConeOwnerCompositionScope

namespace LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Cap Form Items)

def Bounded (n : ℕ) (o : Form) : Prop := ∀ r, o=some r → r<n
def Config.WellTyped {Γ} (G : Config Γ) : Prop :=
  ∀ i, Bounded i.val (G.form i)

theorem bounded_none (n : ℕ) : Bounded n none := by simp [Bounded]
theorem bounded_some {r n} (h : r<n) : Bounded n (some r) := by simpa [Bounded] using h

theorem Bounded.mono {n m o} (h : Bounded n o) (e : n≤m) : Bounded m o :=
  fun r hr => (h r hr).trans_le e

theorem map_tail_insert {o n d} (h : Bounded n o) :
    o.map (insertAt n d)=o := by
  cases o with
  | none => rfl
  | some r => simp [insertAt,h r rfl]

theorem Config.WellTyped.push {Γ} {G : Config Γ} (h : G.WellTyped) {o : Form}
    (ho : Bounded Γ.length o) (P) : (G.push o P).WellTyped := by
  intro i
  by_cases e : i.val < Γ.length
  · obtain ⟨j,rfl⟩ : ∃ j : Fin Γ.length, i=oldSlot j := ⟨⟨i.val,e⟩,Fin.ext rfl⟩
    rw [Config.form_old]
    exact h j
  · obtain rfl := eq_newSlot_of_not_old i e
    rw [Config.form_new]
    exact ho

def Stack.pop {Γ} {G : Config Γ} {o P} (s : Stack (G.push o P)) : Stack G where
  caps := s.caps.take Γ.length
  len := by rw [List.length_take,s.len]; simp [extend]
  form_eq i := by
    rw [List.getElem_take]
    exact (s.form_eq (oldSlot i)).trans (G.form_old o P i)

theorem Stack.payload_pop {Γ} {G : Config Γ} {o P} (s : Stack (G.push o P)) (i : Fin Γ.length) :
    s.pop.payload i=s.payload (oldSlot i) := by
  unfold Stack.payload
  change ((s.caps.take Γ.length)[i.val]'_).list = _
  rw [List.getElem_take]
  rfl

theorem rebase_tail_before {n d i} (lt : i < n) :
    rebase i ((insertAt n d) i) (insertAt n d)=id := by
  funext j
  by_cases h : j < i
  · simp [rebase,insertAt,h,h.trans lt]
  · simp [rebase,insertAt,h,lt,show i+(j-i)=j by omega]

theorem Stack.pop_layout {Γ} {G : Config Γ} {o P} (s : Stack (G.push o P))
    (wg : G.WellTyped) : Layout s.pop.caps s.caps (insertAt Γ.length 1) := by
  have e : s.caps.length=Γ.length+1 := by rw [s.len]; simp [extend]
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [s.pop.len] at hi
    simp [insertAt,hi,e]; omega
  · intro i j ij hj
    rw [s.pop.len] at hj
    simpa [insertAt,hj,ij.trans hj] using ij
  · intro i hi
    rw [s.pop.len] at hi ⊢
    rw [e,insertAt,if_neg (not_lt.mpr hi)]
    omega
  · intro i hi
    have h : i<Γ.length := s.pop.len ▸ hi
    have ei : insertAt Γ.length 1 i=i := if_pos h
    have old : s.caps[i]'(h.trans (by rw [e];omega)) = s.pop.caps[i]'hi := by
      change s.caps[i] = (s.caps.take Γ.length)[i]
      rw [List.getElem_take]
    have f : (s.pop.caps[i]'hi).form = G.form ⟨i,h⟩ := s.pop.form_eq ⟨i,h⟩
    calc
      s.caps[insertAt Γ.length 1 i] = s.caps[i] := by simp only [insertAt,if_pos h]
      _ = s.pop.caps[i] := old
      _ = _ := by
        rw [rebase_tail_before h,rename_id,f,map_tail_insert ((wg ⟨i,h⟩).mono h.le)]
        rw [← f]

theorem Value.weaken {Γ} {G : Config Γ} {W} {q t}
    (h : Value G W q t) (wg : G.WellTyped) (b : ∀ o,W o→Bounded Γ.length o)
    (fo : Form) (P : Items→Tree Γ→Prop) :
    Value (G.push fo P) W (q.lift Γ.length 1) (weaken t) := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | @lim j g f L _ ih =>
    change Value (G.push fo P) W (j.lift Γ.length 1)
      (.lim fun n=>DotConeOwnerComposition.weaken (f n))
    have w := rename_lim L (insertAt Γ.length 1)
    simp only [rename_insertAt] at w
    exact .lim w ih
  | @mv j a t M _ ih =>
    refine .mv (a:=a.lift Γ.length 1) ?_ ih
    intro s o h
    have r := rename_move (M s.pop o h) (s.pop_layout wg) (by simp)
    simpa only [rename_insertAt,map_tail_insert (b o h)] using r
  | @ask j i a f M _ ih =>
    change Value (G.push fo P) W (j.lift Γ.length 1)
      (.ask (oldSlot i) fun y=>DotConeOwnerComposition.weaken (f (cast (oldSlot_get i) y)))
    refine .ask (a:=fun p=>(a p).lift Γ.length 1) ?_ ?_
    · intro s o h
      have r := rename_move (M s.pop o h) (s.pop_layout wg) (by simp)
      simpa only [rename_insertAt,map_tail_insert (b o h),Stack.payload_pop] using r
    · intro p v r
      apply ih
      simpa [Config.push,oldSlot,i.isLt,castSlotOld] using r

theorem tail_capture_shift {z : Zone} (t : Term z) {i n : ℕ} (hi : i≤n) :
    (t.lift i (n-i)).lift n 1=t.lift i (n+1-i) := by
  rw [←rename_insertAt,←rename_insertAt,←rename_insertAt,rename_comp]
  apply rename_congr
  intro j
  by_cases h : j < i
  · have hn : j<n := h.trans_le hi
    simp [Function.comp_apply,insertAt,h,hn]
  · have hn : ¬ j+(n-i) < n := by omega
    simp only [Function.comp_apply,insertAt,if_neg h,if_neg hn]
    omega

structure Ready {Γ : List Type} (G : Config Γ) where
  wellTyped : G.WellTyped
  liftReply : ∀ i : Fin Γ.length, Γ.get i→Tree Γ
  capture : ∀ i p v, G.represented i p v →
    Value G (OfForm (G.form i)) (p.lift i.val (Γ.length-i.val)) (liftReply i v)

def Ready.push {Γ} {G : Config Γ} (R : Ready G) (
    o : Form) (ho : Bounded Γ.length o) : Ready (pushed G o) where
  wellTyped := R.wellTyped.push ho _
  liftReply i v :=
    if h : i.val < Γ.length then weaken (R.liftReply ⟨i.val,h⟩ (cast (castSlotOld i h) v))
    else weaken (cast (castSlotNew i h) v)
  capture i p v hv := by
    by_cases old : i.val < Γ.length
    · obtain ⟨j,rfl⟩ : ∃ j : Fin Γ.length, i=oldSlot j := ⟨⟨i.val,old⟩,Fin.ext rfl⟩
      have h0 : G.represented j p (cast (oldSlot_get j) v) := by
        simpa [Config.push,oldSlot,j.isLt,castSlotOld] using hv
      have h := (R.capture j p _ h0).weaken R.wellTyped
        (fun a ha => by have e : a=G.form j := ha; subst a; exact (R.wellTyped j).mono j.isLt.le)
        o (Value G (OfForm o))
      rw [tail_capture_shift _ j.isLt.le] at h
      simp only [pushed,Config.form_old]
      simpa [oldSlot,extend,old,castSlotOld] using h
    · obtain rfl := eq_newSlot_of_not_old i old
      have h0 : Value G (OfForm o) p (cast (newSlot_get Γ) v) := by
        simpa [Config.push,newSlot,castSlotNew] using hv
      have h := h0.weaken R.wellTyped
        (fun a ha => by have e : a=o := ha; subst a; exact ho) o (Value G (OfForm o))
      simp only [pushed,Config.form_new]
      simpa [newSlot,extend,castSlotNew] using h

theorem Stack.ext_caps {Γ} {G : Config Γ} {s t : Stack G} (e : s.caps=t.caps) :
    s=t := by cases s; cases t; cases e; rfl

theorem Stack.pop_push {Γ} {G : Config Γ} (s : Stack G) (o) (P) (p) :
    (s.push o P p).pop=s := by
  apply Stack.ext_caps
  change (s.caps++[(⟨o,p⟩ : Cap)]).take Γ.length=s.caps
  rw [←s.len]
  simp

theorem Stack.push_move_item {Γ} {G : Config Γ} (s : Stack G) (o) (P) (p)
    (wg : G.WellTyped) {x y : Items} {W : Form} (hW : Bounded Γ.length W)
    (h : Term.Move s.caps W x y) :
    Term.Move (s.push o P p).caps W (x.lift Γ.length 1) (y.lift Γ.length 1) := by
  have M := (s.push o P p).pop_layout wg
  rw [Stack.pop_push] at M
  have r := rename_move h M (by simp)
  simpa only [rename_insertAt,map_tail_insert hW] using r

#print axioms Stack.push_move_item
#print axioms Value.weaken
#print axioms Ready.push
end LogicUnity.CrossRepo.DotConeOwnerComposition
