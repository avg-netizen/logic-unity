import LogicUnity.CrossRepo.RawShortRanked
import LogicUnity.CrossRepo.RawValidCallOrder
/-!
# CROSS-ROOT: a class of tapes with rows of five entries, all with a rank

Rows are counted from 1; row n of a valid tape ends in n, n+1.

`Tri P`: every row has at most four entries, except rows of the form (x, y, y+1, y+2, y+3) that stand directly after the rows (x, y, y+1) and (x, y, y+1, y+2); and no
later row has an entry y+1 or y+2. The first three rows (0,1,2)(0,1,2,3)(0,1,2,3,4) are an example.

* `Tri.step`: calls do not lead out of the class. So no call by rule 4 is reached.
* **`Tri.ranked`**: every valid tape of the class has a rank. No hypothesis. Write (y+1, y+2, y+3) for every row with five entries (`Rel`): the result has rows with at most
  four entries, so it has a rank (`RawShortRanked`); a call of the tape is a call of the result, or it only writes (y+1, y+2, y+3) for the last row.
* **`Tri.rank_one`**: a valid tape of the class that begins with (0,1,2)(0,1,2,3)(0,1,2,3,4) has rank 1.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.LeastFour
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RawTransientClosure LogicUnity.CrossRepo.RawAffineTransient
open LogicUnity.CrossRepo.RawCallOrder (rawStep StepR)
open LogicUnity.CrossRepo.RawShortRanked

variable {P Q Z C : Pat} {n k j : ℕ}

/-! ## 1. The class -/

/-- The row with index `k` (row `k+1`) is the last of three rows (x,y,y+1)(x,y,y+1,y+2)(x,y,y+1,y+2,y+3), y+1 = k, and later rows do not have the entries k, k+1. -/
def Three (P : Pat) (k : ℕ) (r : Row × ℕ) : Prop :=
  ∃ x y, k = y+1 ∧ 1 ≤ y ∧ x < y ∧ r = ([x,y,y+1,y+2,y+3],2) ∧ P[k-1]? = some ([x,y,y+1,y+2],1) ∧ P[k-2]? = some ([x,y,y+1],1) ∧
    ∀ j s, k < j → P[j]? = some s → ∀ e ∈ s.1, e ≠ k ∧ e ≠ k+1
def Tri (P : Pat) : Prop := ∀ k r, P[k]? = some r → r.1.length ≤ 4 ∨ Three P k r

/-- The short row written for a row with five entries. -/
def flat (k : ℕ) (r : Row × ℕ) : Row × ℕ := if r.1.length ≤ 4 then r else ([k,k+1,k+2],1)
def Rel (P Z : Pat) : Prop := Z.length = P.length ∧ ∀ k r, P[k]? = some r → Z[k]? = some (flat k r)

theorem rel_flat (P : Pat) : Rel P (P.mapIdx flat) := ⟨by simp,fun k r h => by simp [h]⟩

theorem Tri.dropLast (h : Tri P) : Tri P.dropLast := by
  intro k r e
  have sub : ∀ {j s}, P.dropLast[j]? = some s → P[j]? = some s := fun {j s} e => by
    rw [List.getElem?_dropLast] at e; split at e
    · exact e
    · cases e
  have lt : k < P.length-1 := by
    rw [List.getElem?_dropLast] at e; split at e
    · assumption
    · cases e
  rcases h k r (sub e) with s | ⟨x,y,a,b,c,d,e1,e2,f⟩
  · exact .inl s
  · refine .inr ⟨x,y,a,b,c,d,?_,?_,fun j s l m => f j s l (sub m)⟩
    · rw [List.getElem?_dropLast,if_pos (by omega)]; exact e1
    · rw [List.getElem?_dropLast,if_pos (by omega)]; exact e2

/-! ## 2. Copies by a row with three or four entries -/

theorem optMap_some_iff {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∃ r, optMap f l = some r) ↔ ∀ x ∈ l, ∃ y, f x = some y
  | [] => by simp [optMap]
  | a::l => by
    have ih := optMap_some_iff (f := f) (l := l)
    constructor
    · rintro ⟨r,h⟩ x m
      cases e : f a with
      | none => simp [optMap,e] at h
      | some b =>
        cases e' : optMap f l with
        | none => simp [optMap,e,e'] at h
        | some bs =>
          rcases List.mem_cons.mp m with rfl | m
          · exact ⟨b,e⟩
          · exact ih.mp ⟨_,e'⟩ x m
    · intro h
      obtain ⟨b,e⟩ := h a (by simp)
      obtain ⟨bs,e'⟩ := ih.mpr fun x m => h x (by simp [m])
      exact ⟨b::bs,by simp [optMap,e,e']⟩

/-- What the last row does to an entry, for a last row (a,n,n+1) (with h = a) or (h,a,n,n+1). -/
def img (h a n x : ℕ) : Option ℕ := if n < x then none else if x < h then some x else if x < a then (if x = h then some a else none) else some (n+x-a)
def Last (h a n : ℕ) (t : Row) : Prop := (t = [a,n,n+1] ∧ h = a ∨ t = [h,a,n,n+1] ∧ h < a) ∧ a < n

theorem Last.entry {h a x : ℕ} {t : Row} (l : Last h a n t) : apEntry t 1 x = img h a n x := by
  obtain ⟨⟨rfl,rfl⟩ | ⟨rfl,u⟩,v⟩ := l
  · change (if n < x then none else if x < h then some x else if x < h then (if x ∈ [h,n,n+1] then _ else none) else some (n+x-h)) = _
    rw [img]
    split_ifs <;> rfl
  · simp only [apEntry,fromEnd,img,List.length_cons,List.length_nil,List.getD_cons_succ,List.getD_cons_zero,List.headD_cons]
    by_cases e : x = h
    · subst e; simp [show ¬ n < x by omega,u]
    · by_cases m : x ∈ [h,a,n,n+1]
      · have : ¬ x < a := by simp at m; omega
        simp [this]
      · simp [m,e]

theorem Last.ap {h a : ℕ} {s t : Row} (l : Last h a n t) (p : 0 < a) : Raw.ap s t 1 = optMap (img h a n) s := by
  have e : apEntry t 1 = img h a n := funext fun _ => l.entry
  have c : ¬ (t.length < 1+2 ∨ fromEnd t (1+2) = 0) := by
    obtain ⟨⟨rfl,_⟩ | ⟨rfl,_⟩,_⟩ := l <;> simp [fromEnd] <;> omega
  rw [Raw.ap,if_neg c,e]

/-- **The copy, row by row**, for a last row with three or four entries and a > 0; n is the number of rows. -/
def Cop (h a : ℕ) (P C : Pat) : Prop := C.length+1 = P.length+(P.length-a) ∧ (∀ i, i+1 < P.length → C[i]? = P[i]?) ∧
  ∀ i, a ≤ i+1 → i+1 < P.length → ∃ r s, P[i]? = some r ∧ optMap (img h a P.length) r.1 = some s ∧ C[i+(P.length-a)]? = some (s,r.2)

theorem copied_eq {h a : ℕ} {t : Row} (l : Last h a P.length t) (g : P.getLast? = some (t,1)) (p : 0 < a) (big : P.length ≠ 2) :
    copied P = (optMap (fun r : Row × ℕ => (optMap (img h a P.length) r.1).map fun s => (s,r.2)) ((P.drop (a-1)).take (P.length-a))).map (P.dropLast ++ ·) := by
  have c : ¬ (t.length < 1+2 ∨ fromEnd t (1+2) < 1) := by
    obtain ⟨⟨rfl,_⟩ | ⟨rfl,_⟩,_⟩ := l <;> simp [fromEnd] <;> omega
  have e3 : fromEnd t (1+2) = a := by obtain ⟨⟨rfl,_⟩ | ⟨rfl,_⟩,_⟩ := l <;> rfl
  have e2 : fromEnd t (1+1) = P.length := by obtain ⟨⟨rfl,_⟩ | ⟨rfl,_⟩,_⟩ := l <;> rfl
  rw [copied,if_neg big,g]
  change copiedWith P t 1 = _
  rw [copiedWith,if_neg c]
  simp only [e3,e2,l.ap p]

theorem span_get? {a m i : ℕ} : ((P.drop (a-1)).take m)[i]? = if i < m then P[a-1+i]? else none := by
  rw [List.getElem?_take]; split <;> simp

theorem copied_some {h a : ℕ} {t : Row} (l : Last h a P.length t) (g : P.getLast? = some (t,1)) (p : 0 < a) (big : P.length ≠ 2) (e : copied P = some C) : Cop h a P C := by
  rw [copied_eq l g p big] at e
  obtain ⟨D,d,rfl⟩ := Option.map_eq_some_iff.mp e
  have rel := optMap_rel _ d
  have al := l.2
  have len : D.length = P.length-a := by rw [← rel.length_eq]; simp; omega
  refine ⟨by simp [len]; omega,fun i b => ?_,fun i b c => ?_⟩
  · rw [List.getElem?_append_left (by simp; omega),List.getElem?_dropLast,if_pos (by omega)]
  · have q : i-(a-1) < ((P.drop (a-1)).take (P.length-a)).length := by simp; omega
    have q' : i-(a-1) < D.length := by omega
    have w := rel.get q q'
    have r1 : ((P.drop (a-1)).take (P.length-a))[i-(a-1)]? = P[i]? := by
      rw [span_get?,if_pos (by omega)]; congr 1; omega
    rw [List.getElem?_eq_getElem q] at r1
    obtain ⟨s,o,u⟩ := Option.map_eq_some_iff.mp w
    refine ⟨_,s,r1.symm,o,?_⟩
    rw [List.getElem?_append_right (by simp; omega)]
    have : i+(P.length-a)-P.dropLast.length = i-(a-1) := by simp; omega
    rw [this,List.getElem?_eq_getElem q']; exact congrArg some u.symm

theorem copied_dom {h a : ℕ} {t : Row} (l : Last h a P.length t) (g : P.getLast? = some (t,1)) (p : 0 < a) (big : P.length ≠ 2) :
    (∃ C, copied P = some C) ↔ ∀ i r, a ≤ i+1 → i+1 < P.length → P[i]? = some r → ∃ s, optMap (img h a P.length) r.1 = some s := by
  have al := l.2
  rw [copied_eq l g p big]
  have : (∃ C, (optMap (fun r : Row × ℕ => (optMap (img h a P.length) r.1).map fun s => (s,r.2)) ((P.drop (a-1)).take (P.length-a))).map (P.dropLast ++ ·) = some C) ↔
      ∃ D, optMap (fun r : Row × ℕ => (optMap (img h a P.length) r.1).map fun s => (s,r.2)) ((P.drop (a-1)).take (P.length-a)) = some D :=
    ⟨fun ⟨_,e⟩ => let ⟨D,d,_⟩ := Option.map_eq_some_iff.mp e; ⟨D,d⟩,fun ⟨D,d⟩ => ⟨_,by rw [d]; rfl⟩⟩
  rw [this,optMap_some_iff]
  constructor
  · intro H i r b c e
    obtain ⟨_,y⟩ := H r (List.mem_iff_getElem?.mpr ⟨i-(a-1),by rw [span_get?,if_pos (by omega),← e]; congr 1; omega⟩)
    obtain ⟨s,o,_⟩ := Option.map_eq_some_iff.mp y
    exact ⟨s,o⟩
  · intro H r m
    obtain ⟨i,e⟩ := List.mem_iff_getElem?.mp m
    rw [span_get?] at e
    split at e
    · obtain ⟨s,o⟩ := H (a-1+i) r (by omega) (by omega) e
      exact ⟨_,by rw [o]; rfl⟩
    · cases e

/-! ## 3. The copy keeps the class, and the short tape follows -/

theorem img_big {h a x : ℕ} (l : a ≤ x) (m : x ≤ n) (o : h ≤ a) : img h a n x = some (x+(n-a)) := by
  rw [img,if_neg (by omega),if_neg (by omega),if_neg (by omega)]; congr 1; omega
theorem img_low {h a x z : ℕ} (l : x < a) (e : img h a n x = some z) : z = x ∨ z = a := by
  rw [img] at e
  split_ifs at e <;> simp_all
theorem Last.le {h a : ℕ} {t : Row} (l : Last h a n t) : h ≤ a := by obtain ⟨⟨_,rfl⟩ | ⟨_,b⟩,_⟩ := l <;> omega
theorem Last.mem {h a : ℕ} {t : Row} (l : Last h a n t) : a ∈ t := by obtain ⟨⟨rfl,_⟩ | ⟨rfl,_⟩,_⟩ := l <;> simp

/-- An entry of a copy of row `i+1`: shifted, or an old one below a, or a. -/
theorem img_mem {h a z : ℕ} {r s : Row} (o : optMap (img h a n) r = some s) (m : z ∈ s) (ha : h ≤ a) :
    ∃ x ∈ r, (a ≤ x ∧ z = x+(n-a)) ∨ (x < a ∧ (z = x ∨ z = a)) := by
  obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp m
  have rel := optMap_rel _ o
  obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp e
  have b' : k < r.length := by rw [rel.length_eq]; exact b
  have w := rel.get b' b
  refine ⟨r[k],List.getElem_mem _,?_⟩
  change img h a n r[k] = some s[k] at w
  by_cases c : r[k] < a
  · exact .inr ⟨c,img_low c w⟩
  · by_cases d : r[k] ≤ n
    · rw [img_big (by omega) d ha] at w; exact .inl ⟨by omega,(Option.some.inj w).symm⟩
    · rw [img,if_pos (by omega)] at w; cases w

/-- For a copied row with five entries the last row cuts at or below y. -/
theorem Tri.cut {h a : ℕ} {t : Row} (T : Tri P) (l : Last h a P.length t) (g : P.getLast? = some (t,1)) {r : Row × ℕ} (e : P[j]? = some r) (big : ¬ r.1.length ≤ 4)
    (c : j+1 < P.length) : Three P j r ∧ a ≠ j ∧ a ≠ j+1 := by
  rcases T j r e with s | s
  · exact absurd s big
  · refine ⟨s,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,f⟩ := s
    refine f (P.length-1) (t,1) (by omega) ?_ a l.mem
    rwa [← List.getLast?_eq_getElem?]

theorem Tri.copy {h a : ℕ} {t : Row} (T : Tri P) (l : Last h a P.length t) (g : P.getLast? = some (t,1)) (p : 0 < a) (K : Cop h a P C) : Tri C := by
  obtain ⟨len,old,new⟩ := K
  have al := l.2
  have ha := l.le
  -- every row of the copy is an old one or a copy
  have src : ∀ i s, C[i]? = some s → (i+1 < P.length ∧ P[i]? = some s) ∨ ∃ i' r u, i = i'+(P.length-a) ∧ a ≤ i'+1 ∧ i'+1 < P.length ∧ P[i']? = some r ∧
      optMap (img h a P.length) r.1 = some u ∧ s = (u,r.2) := by
    intro i s e
    by_cases c : i+1 < P.length
    · exact .inl ⟨c,old i c ▸ e⟩
    · have b : i < C.length := (List.getElem?_eq_some_iff.mp e).1
      obtain ⟨r,u,e1,e2,e3⟩ := new (i-(P.length-a)) (by omega) (by omega)
      refine .inr ⟨_,r,u,by omega,by omega,by omega,e1,e2,?_⟩
      rw [show i-(P.length-a)+(P.length-a) = i by omega] at e3
      exact Option.some.inj (e.symm.trans e3)
  intro k s e
  by_cases big : s.1.length ≤ 4
  · exact .inl big
  refine .inr ?_
  rcases src k s e with ⟨c,e'⟩ | ⟨i,r,u,rfl,c1,c2,e',o,rfl⟩
  · obtain ⟨⟨x,y,ky,y1,xy,rr,p1,p2,f⟩,n1,n2⟩ := T.cut l g e' big c
    refine ⟨x,y,ky,y1,xy,rr,(old _ (by omega)).trans p1,(old _ (by omega)).trans p2,fun j s' kj ej z zm => ?_⟩
    rcases src j s' ej with ⟨_,q⟩ | ⟨i,r,u,rfl,c1,c2,q,o,rfl⟩
    · exact f j s' kj q z zm
    · obtain ⟨w,wm,hw⟩ := img_mem o zm ha
      rcases hw with ⟨_,rfl⟩ | ⟨wa,rfl | rfl⟩
      · omega
      · by_cases ki : k < i
        · exact f i r ki q _ wm
        · omega
      · exact ⟨n1,n2⟩
  · have big' : ¬ r.1.length ≤ 4 := by
      have := (optMap_rel _ o).length_eq; simp only at big; omega
    obtain ⟨⟨x,y,ky,y1,xy,rr,p1,p2,f⟩,n1,n2⟩ := T.cut l g e' big' c2
    subst rr ky
    have ay : a ≤ y := by omega
    simp only [optMap,img_big (n := P.length) (show a ≤ y from ay) (by omega) ha,img_big (n := P.length) (show a ≤ y+1 by omega) (by omega) ha,
      img_big (n := P.length) (show a ≤ y+2 by omega) (by omega) ha,img_big (n := P.length) (show a ≤ y+3 by omega) (by omega) ha] at o
    cases ix : img h a P.length x with
    | none => simp [ix] at o
    | some x' =>
      simp only [ix,Option.some.injEq] at o
      subst o
      have x'y : x' < y+(P.length-a) := by
        by_cases c : x < a
        · rcases img_low c ix with q | q <;> omega
        · rw [img_big (by omega) (by omega) ha] at ix; have := Option.some.inj ix; omega
      have q1 : C[y+(P.length-a)]? = some ([x',y+(P.length-a),y+(P.length-a)+1,y+(P.length-a)+2],1) := by
        obtain ⟨r,u,e1,e2,e3⟩ := new y (by omega) (by omega)
        rw [show y+1-1 = y by omega] at p1
        obtain rfl := Option.some.inj (p1.symm.trans e1)
        simp only [optMap,ix,img_big (n := P.length) (show a ≤ y from ay) (by omega) ha,img_big (n := P.length) (show a ≤ y+1 by omega) (by omega) ha,
          img_big (n := P.length) (show a ≤ y+2 by omega) (by omega) ha,Option.some.injEq] at e2
        rw [e3,← e2]; simp only [Option.some.injEq,Prod.mk.injEq,List.cons.injEq,and_true,true_and]; omega
      have q2 : C[y+(P.length-a)-1]? = some ([x',y+(P.length-a),y+(P.length-a)+1],1) := by
        obtain ⟨r,u,e1,e2,e3⟩ := new (y-1) (by omega) (by omega)
        rw [show y+1-2 = y-1 by omega] at p2
        obtain rfl := Option.some.inj (p2.symm.trans e1)
        simp only [optMap,ix,img_big (n := P.length) (show a ≤ y from ay) (by omega) ha,img_big (n := P.length) (show a ≤ y+1 by omega) (by omega) ha,
          Option.some.injEq] at e2
        rw [show y+(P.length-a)-1 = y-1+(P.length-a) by omega,e3,← e2]; simp only [Option.some.injEq,Prod.mk.injEq,List.cons.injEq,and_true,true_and]; omega
      refine ⟨x',y+(P.length-a),by omega,by omega,x'y,?_,?_,?_,fun j s' kj ej z zm => ?_⟩
      · simp only [Prod.mk.injEq,List.cons.injEq,and_true,true_and]; omega
      · rw [show y+1+(P.length-a)-1 = y+(P.length-a) by omega]; exact q1
      · rw [show y+1+(P.length-a)-2 = y+(P.length-a)-1 by omega]; exact q2
      · rcases src j s' ej with ⟨_,_⟩ | ⟨i,r,u,rfl,d1,d2,q,o,rfl⟩
        · omega
        · obtain ⟨w,wm,hw⟩ := img_mem o zm ha
          have := f i r (by omega) q w wm
          rcases hw with ⟨_,rfl⟩ | ⟨wa,rfl | rfl⟩ <;> omega

/-- The row after a row with five entries as last row. -/
def tail3 (P : Pat) : Pat := P.dropLast ++ [([P.length-1,P.length,P.length+1],1)]

theorem Rel.last {t : Row} (R : Rel P Z) (g : P.getLast? = some (t,1)) (s : t.length ≤ 4) : Z.getLast? = some (t,1) := by
  rw [List.getLast?_eq_getElem?] at g ⊢
  have := R.2 _ _ g
  rwa [flat,if_pos s,← R.1] at this

theorem Rel.dropLast (R : Rel P Z) : Rel P.dropLast Z.dropLast := by
  refine ⟨by simp [R.1],fun k r e => ?_⟩
  rw [List.getElem?_dropLast] at e ⊢
  split at e
  · rw [if_pos (by rw [R.1]; assumption)]; exact R.2 k r e
  · cases e

/-- The copy of the short tape is defined exactly if the copy of the tape is. -/
theorem Tri.sync {h a : ℕ} {t : Row} (T : Tri P) (R : Rel P Z) (l : Last h a P.length t) (g : P.getLast? = some (t,1)) (p : 0 < a) (big : P.length ≠ 2) :
    (∃ C, copied P = some C) ↔ ∃ C, copied Z = some C := by
  have st : t.length ≤ 4 := by obtain ⟨⟨rfl,_⟩ | ⟨rfl,_⟩,_⟩ := l <;> simp
  have gz := R.last g st
  have ha := l.le
  have al := l.2
  rw [copied_dom l g p big,copied_dom (R.1 ▸ l) gz p (R.1 ▸ big),R.1]
  constructor
  · intro H i z b c e
    obtain ⟨r,e'⟩ : ∃ r, P[i]? = some r := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain rfl := Option.some.inj ((R.2 i r e').symm.trans e)
    by_cases s : r.1.length ≤ 4
    · rw [flat,if_pos s]; exact H i r b c e'
    · obtain ⟨_,n1,n2⟩ := T.cut l g e' s c
      rw [flat,if_neg s]
      exact ⟨_,by simp only [optMap,img_big (n := P.length) (show a ≤ i by omega) (by omega) ha,img_big (n := P.length) (show a ≤ i+1 by omega) (by omega) ha,
        img_big (n := P.length) (show a ≤ i+2 by omega) (by omega) ha]; rfl⟩
  · intro H i r b c e
    by_cases s : r.1.length ≤ 4
    · have := H i _ b c (R.2 i r e); rwa [flat,if_pos s] at this
    · obtain ⟨⟨x,y,ky,y1,xy,rr,p1,p2,f⟩,n1,n2⟩ := T.cut l g e s c
      subst rr ky
      obtain ⟨u,o⟩ := H _ _ (by omega) (by omega) (R.2 _ _ p2)
      rw [flat,if_pos (by simp)] at o
      have dx := (optMap_some_iff.mp ⟨u,o⟩) x (by simp)
      refine optMap_some_iff.mpr fun e m => ?_
      by_cases c : a ≤ e
      · refine ⟨_,img_big c ?_ ha⟩
        simp at m; omega
      · simp at m
        rcases m with rfl | m
        · exact dx
        · omega

/-- **The short tape of the copy is the copy of the short tape.** -/
theorem Tri.follow {h a : ℕ} {t : Row} {C' : Pat} (T : Tri P) (R : Rel P Z) (l : Last h a P.length t) (g : P.getLast? = some (t,1)) (p : 0 < a)
    (K : Cop h a P C) (K' : Cop h a Z C') : Rel C C' := by
  obtain ⟨len,old,new⟩ := K
  obtain ⟨len',old',new'⟩ := K'
  have ha := l.le
  have al := l.2
  have rl := R.1
  simp only [rl] at len' old' new'
  refine ⟨by omega,fun i s e => ?_⟩
  by_cases c : i+1 < P.length
  · rw [old' i c]; exact R.2 i s (old i c ▸ e)
  · have b : i < C.length := (List.getElem?_eq_some_iff.mp e).1
    obtain ⟨j,rfl⟩ : ∃ j, i = j+(P.length-a) := ⟨i-(P.length-a),by omega⟩
    obtain ⟨r,u,e1,e2,e3⟩ := new j (by omega) (by omega)
    obtain rfl := Option.some.inj (e.symm.trans e3)
    obtain ⟨r',u',f1,f2,f3⟩ := new' j (by omega) (by omega)
    obtain rfl := Option.some.inj ((R.2 _ _ e1).symm.trans f1)
    have lu := (optMap_rel _ e2).length_eq
    by_cases s : r.1.length ≤ 4
    · rw [flat,if_pos s] at f2 f3
      rw [f3,flat,if_pos (by simp only; omega),Option.some.inj (e2.symm.trans f2)]
    · obtain ⟨_,n1,n2⟩ := T.cut l g e1 s (by omega)
      rw [flat,if_neg s] at f2 f3
      simp only [optMap,img_big (n := P.length) (show a ≤ j by omega) (by omega) ha,img_big (n := P.length) (show a ≤ j+1 by omega) (by omega) ha,
        img_big (n := P.length) (show a ≤ j+2 by omega) (by omega) ha,Option.some.injEq] at f2
      rw [f3,flat,if_neg (by simp only; omega),← f2]
      simp only [Option.some.injEq,Prod.mk.injEq,List.cons.injEq,and_true,true_and]; omega

/-! ## 4. The calls -/

/-- In the class nothing is completed. -/
theorem Tri.M (T : Tri C) (e : copied P = some C) : Raw.M P = some C := by
  refine M_of_triv e fun r m su => ?_
  obtain ⟨k,ek⟩ := List.mem_iff_getElem?.mp m
  rcases T k r ek with s | ⟨x,y,rfl,y1,xy,rr,p1,p2,f⟩
  · exact absurd su (short_not_suitable s)
  · subst rr
    refine triv_T C (c := y+1) (by omega) ?_
    rw [List.getD_eq_getElem?_getD,p1]; rfl

theorem kind_short {t : Row} (g : P.getLast? = some (t,1)) (s : t.length ≤ 4) (big : P.length ≠ 2) : kind P = .M := by
  rw [kind,if_neg big,g]
  change (if t.take 3 = [0,1,2] ∧ t.length = 6 ∧ 1 = 3 then _ else if t.take 3 = [0,1,2] ∧ t.length = 5 then _ else _) = _
  rw [if_neg (by omega),if_neg (by omega)]

/-- The last row of a valid tape, if it is short. -/
theorem last_short (v : Valid P) (e : ∀ r, P.getLast? = some r → r.1.length ≤ 4) : ∃ h a t, P.getLast? = some (t,1) ∧ Last h a P.length t ∧ t.length ≤ 4 := by
  have two := v.base_len
  have g : P.getLast? = some P[P.length-1] := by rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem]
  have R := v.rows (P.length-1) (by omega)
  have s := e _ g
  generalize P[P.length-1] = r at g R s
  obtain ⟨t,m⟩ := r
  obtain ⟨inc,non,own,next,st⟩ := R
  simp only at s non own next st inc
  rw [show P.length-1+1 = P.length by omega] at own next
  rcases t with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨f,t⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at non s st <;> try omega
  · have m1 : m = 1 := by unfold StepAllowed at st; omega
    simp only [fromEnd,List.length_cons,List.length_nil] at own next
    change b = _ at own; change c = _ at next
    subst own next m1
    simp [RawOrderedCopy.Increasing] at inc
    exact ⟨a,a,_,g,⟨.inl ⟨rfl,rfl⟩,by omega⟩,by simp⟩
  · have m1 : m = 1 := by unfold StepAllowed at st; omega
    simp only [fromEnd,List.length_cons,List.length_nil] at own next
    change c = _ at own; change d = _ at next
    subst own next m1
    simp [RawOrderedCopy.Increasing] at inc
    exact ⟨a,b,_,g,⟨.inr ⟨rfl,by omega⟩,by omega⟩,by simp⟩

theorem copied_zero {h : ℕ} {t : Row} (l : Last h 0 P.length t) (g : P.getLast? = some (t,1)) : copied P = none := by
  rw [copied]; split
  · rfl
  · rw [g]
    change copiedWith P t 1 = none
    rw [copiedWith,if_pos]
    obtain ⟨⟨rfl,_⟩ | ⟨rfl,_⟩,_⟩ := l <;> simp [fromEnd]

/-- **A call of a tape with a short last row is a call of the short tape.** -/
theorem Tri.step {m : ℕ} (v : Valid P) (T : Tri P) (R : Rel P Z) (big : P.length ≠ 2) (e : ∀ r, P.getLast? = some r → r.1.length ≤ 4)
    (st : rawStep P m = some Q) : Tri Q ∧ (∀ i, i+1 < P.length → Q[i]? = P[i]?) ∧ ∃ Z', rawStep Z 0 = some Z' ∧ Rel Q Z' := by
  obtain ⟨h,a,t,g,l,s⟩ := last_short v e
  have gz := R.last g s
  have bz : Z.length ≠ 2 := R.1 ▸ big
  have kP := kind_short g s big
  have kZ := kind_short gz s bz
  have drop : copied P = none → copied Z = none → Tri Q ∧ (∀ i, i+1 < P.length → Q[i]? = P[i]?) ∧ ∃ Z', rawStep Z 0 = some Z' ∧ Rel Q Z' := fun cP cZ => by
    have c : Raw.case P = .del := by rw [Raw.case,if_neg big,if_pos cP]
    have c' : Raw.case Z = .del := by rw [Raw.case,if_neg bz,if_pos cZ]
    obtain rfl := step_del c st
    exact ⟨T.dropLast,fun i b => by rw [List.getElem?_dropLast,if_pos (by omega)],_,by simp [rawStep,c'],R.dropLast⟩
  rcases Nat.eq_zero_or_pos a with rfl | p
  · exact drop (copied_zero l g) (copied_zero (R.1 ▸ l) gz)
  have sy := T.sync R l g p big
  cases cP : copied P with
  | none =>
    refine drop cP ?_
    cases cZ : copied Z with
    | none => rfl
    | some C' => obtain ⟨_,q⟩ := sy.mpr ⟨_,cZ⟩; rw [cP] at q; cases q
  | some C =>
    obtain ⟨C',cZ⟩ := sy.mp ⟨_,cP⟩
    have K := copied_some l g p big cP
    have K' := copied_some (R.1 ▸ l) gz p bz cZ
    have TC := T.copy l g p K
    have F := T.follow R l g p K K'
    have c : Raw.case P = .M := by rw [Raw.case,if_neg big,if_neg (by rw [cP]; simp),kP]
    have c' : Raw.case Z = .M := by rw [Raw.case,if_neg bz,if_neg (by rw [cZ]; simp),kZ]
    obtain rfl := step_M c (TC.M cP) st
    refine ⟨TC,K.2.1,C',?_,F⟩
    have : Raw.M Z = some C' := by
      refine M_of_triv cZ fun r m su => absurd su (short_not_suitable ?_)
      obtain ⟨k,ek⟩ := List.mem_iff_getElem?.mp m
      have b : k < Q.length := by rw [← F.1]; exact (List.getElem?_eq_some_iff.mp ek).1
      obtain rfl := Option.some.inj ((F.2 k _ (List.getElem?_eq_getElem b)).symm.trans ek)
      rw [flat]; split
      · assumption
      · simp
    simp [rawStep,c',this]

theorem Tri.put {r : Row × ℕ} (T : Tri P) (g : P.getLast? = some r) (s : ¬ r.1.length ≤ 4) (big : 2 < P.length) : Tri (tail3 P) := by
  have g' := g
  rw [List.getLast?_eq_getElem?] at g'
  rcases T _ r g' with q | ⟨x,y,ky,y1,xy,rr,p1,p2,f⟩
  · exact absurd q s
  have n : P.length = y+2 := by omega
  subst rr
  intro k r e
  by_cases k1 : k < P.length-1
  · rw [tail3,List.getElem?_append_left (by simpa using k1)] at e
    rcases T.dropLast k r e with q | ⟨x',y',a,b,c',d,e1,e2,f'⟩
    · exact .inl q
    · refine .inr ⟨x',y',a,b,c',d,?_,?_,fun j s' kj ej => ?_⟩
      · rw [tail3,List.getElem?_append_left (by simp; omega)]; exact e1
      · rw [tail3,List.getElem?_append_left (by simp; omega)]; exact e2
      · by_cases j1 : j < P.length-1
        · rw [tail3,List.getElem?_append_left (by simpa using j1)] at ej
          exact f' j s' kj ej
        · have : j = P.length-1 := by
            have := (List.getElem?_eq_some_iff.mp ej).1
            simp [tail3] at this; omega
          subst this
          rw [tail3,List.getElem?_append_right (by simp)] at ej
          simp at ej
          subst ej
          have own : ∀ e ∈ [x,y,y+1,y+2,y+3], e ≠ k ∧ e ≠ k+1 := by
            have e' : P[k]? = some r := by
              rw [List.getElem?_dropLast,if_pos k1] at e; exact e
            rcases T k r e' with q | ⟨_,_,_,_,_,_,_,_,f3⟩
            · subst d; simp at q
            · exact f3 _ _ k1 g'
          simp at own ⊢
          omega
  · have : k = P.length-1 := by
      have := (List.getElem?_eq_some_iff.mp e).1
      simp [tail3] at this; omega
    subst this
    rw [tail3,List.getElem?_append_right (by simp)] at e
    simp at e
    subst e
    exact .inl (by simp)

/-- **The call of a tape whose last row has five entries**: the short row is written, unless the last row is (0,1,2,3,4). -/
theorem Tri.five {m : ℕ} {r : Row × ℕ} (T : Tri P) (g : P.getLast? = some r) (s : ¬ r.1.length ≤ 4) (st : rawStep P m = some Q) :
    (P.length = 3 ∧ Raw.case P = .successor ∧ Q = P.dropLast) ∨ (3 < P.length ∧ Raw.case P = .M ∧ Q = tail3 P) := by
  have g' := g
  rw [List.getLast?_eq_getElem?] at g'
  rcases T _ r g' with q | ⟨x,y,ky,y1,xy,rr,p1,p2,f⟩
  · exact absurd q s
  have n : P.length = y+2 := by omega
  subst rr
  have cop : copied P = some (tail3 P) := by
    rw [copied,if_neg (by omega),g]
    change copiedWith P [x,y,y+1,y+2,y+3] 2 = _
    rw [copiedWith,if_neg (by simp [fromEnd]; omega)]
    have e4 : fromEnd [x,y,y+1,y+2,y+3] (2+2) = y := rfl
    have e3 : fromEnd [x,y,y+1,y+2,y+3] (2+1) = y+1 := rfl
    have sp : (P.drop (y-1)).take 1 = [([x,y,y+1],1)] := by
      rw [show P.length-1-2 = y-1 by omega] at p2
      obtain ⟨b,q⟩ := List.getElem?_eq_some_iff.mp p2
      rw [List.drop_eq_getElem_cons b,q]; rfl
    have im : Raw.ap [x,y,y+1] [x,y,y+1,y+2,y+3] 2 = some [y+1,y+2,y+3] := by
      have a1 : apEntry [x,y,y+1,y+2,y+3] 2 x = some (y+1) := by
        change (if y+1 < x then none else if x < x then some x else if x < y then (if x ∈ [x,y,y+1,y+2,y+3] then some ([x,y,y+1,y+2,y+3].getD ([x,y,y+1,y+2,y+3].idxOf x+2) 0) else none) else _) = _
        rw [if_neg (by omega),if_neg (by omega),if_pos xy,if_pos (by simp)]; simp
      have a2 : apEntry [x,y,y+1,y+2,y+3] 2 y = some (y+2) := by
        change (if y+1 < y then none else if y < x then some y else if y < y then _ else some (y+2+y-y)) = _
        rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]; congr 1; omega
      have a3 : apEntry [x,y,y+1,y+2,y+3] 2 (y+1) = some (y+3) := by
        change (if y+1 < y+1 then none else if y+1 < x then some (y+1) else if y+1 < y then _ else some (y+2+(y+1)-y)) = _
        rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]; congr 1; omega
      rw [Raw.ap,if_neg (by rw [e4]; simp; omega)]
      simp only [optMap,a1,a2,a3]
    rw [e4,e3,show y+1-y = 1 by omega,sp]
    simp only [optMap,im,Option.map_some,tail3,n]
    rfl
  have cs : Raw.case P = kind P := by rw [Raw.case,if_neg (by omega),if_neg (by rw [cop]; simp)]
  have kd : kind P = if [x,y,y+1] = [0,1,2] then .successor else .M := by
    rw [kind,if_neg (by omega),g]
    change (if [x,y,y+1] = [0,1,2] ∧ 5 = 6 ∧ 2 = 3 then _ else if [x,y,y+1] = [0,1,2] ∧ 5 = 5 then _ else _) = _
    rw [if_neg (by omega)]
    split_ifs <;> simp_all
  by_cases w : [x,y,y+1] = [0,1,2]
  · have c := cs.trans (kd.trans (if_pos w))
    refine .inl ⟨by simp at w; omega,c,step_succ c st⟩
  · have c := cs.trans (kd.trans (if_neg w))
    refine .inr ⟨?_,c,?_⟩
    · by_contra q
      exact w (by obtain rfl : y = 1 := by omega
                  obtain rfl : x = 0 := by omega
                  rfl)
    · exact step_M c (Tri.M (T.put g s (by omega)) cop) st

/-! ## 5. Every valid tape of the class has a rank -/

/-- The short tape is valid, so it has a rank. -/
theorem Tri.short_acc (v : Valid P) (T : Tri P) (R : Rel P Z) : Acc (StepR rawStep) Z := by
  have get : ∀ i (h : i < Z.length), ∃ b : i < P.length, Z[i] = flat i P[i] := fun i h => by
    have b : i < P.length := R.1 ▸ h
    exact ⟨b,Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (R.2 i _ (List.getElem?_eq_getElem b)))⟩
  have vz : Valid Z := by
    constructor
    · refine List.prefix_iff_getElem?.mpr fun i h => ?_
      have w := R.2 i _ (List.prefix_iff_getElem?.mp v.starts i h)
      rw [w,flat,if_pos]
      exact (by decide : ∀ r ∈ base, r.1.length ≤ 4) _ (List.getElem_mem h)
    · intro i h
      obtain ⟨b,e⟩ := get i h
      rw [e,flat]; split
      · exact v.rows i b
      · exact ⟨by simp [RawOrderedCopy.Increasing],by simp,rfl,rfl,by simp [StepAllowed]⟩
  refine (ranked_iff_acc vz).mp (short_patterns_ranked Z vz fun r m => ?_)
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨b,e⟩ := get i h
  rw [e,flat]; split
  · assumption
  · simp

theorem base_acc (v : Valid P) (l : P.length = 2) : Acc (StepR rawStep) P := by
  refine Acc.intro _ ?_
  rintro Q ⟨m,st⟩
  exact (step_zero (by rw [Raw.case,if_pos l]) st).elim

theorem tail3_rel {r : Row × ℕ} (T : Tri P) (g : P.getLast? = some r) (s : ¬ r.1.length ≤ 4) (big : 2 < P.length) (R : Rel P Z) : Rel (tail3 P) Z := by
  refine ⟨by rw [R.1]; simp [tail3]; omega,fun k u e => ?_⟩
  rw [List.getLast?_eq_getElem?] at g
  by_cases k1 : k < P.length-1
  · rw [tail3,List.getElem?_append_left (by simpa using k1),List.getElem?_dropLast,if_pos k1] at e
    exact R.2 k u e
  · obtain rfl : k = P.length-1 := by
      have := (List.getElem?_eq_some_iff.mp e).1
      simp [tail3] at this; omega
    rw [tail3,List.getElem?_append_right (by simp)] at e
    simp at e
    subst e
    rw [R.2 _ _ g,flat,if_neg s,flat,if_pos (by simp),show P.length-1+1 = P.length by omega,show P.length-1+2 = P.length+1 by omega]

theorem Tri.acc : ∀ {Z : Pat}, Acc (StepR rawStep) Z → ∀ {P}, Valid P → Tri P → Rel P Z → Acc (StepR rawStep) P := by
  intro Z acc
  induction acc with
  | intro Z _ ih =>
  -- first the tapes with a short last row
  have short : ∀ {P}, Valid P → Tri P → Rel P Z → (∀ r, P.getLast? = some r → r.1.length ≤ 4) → Acc (StepR rawStep) P := fun {P} v T R s => by
    by_cases l : P.length = 2
    · exact base_acc v l
    refine Acc.intro _ ?_
    rintro Q ⟨m,st⟩
    obtain ⟨TQ,_,Z',sz,RQ⟩ := T.step v R l s st
    exact ih Z' ⟨0,sz⟩ (raw_call_valid v st) TQ RQ
  intro P v T R
  by_cases s : ∀ r, P.getLast? = some r → r.1.length ≤ 4
  · exact short v T R s
  · push Not at s
    obtain ⟨r,g,s⟩ := s
    have s' : ¬ r.1.length ≤ 4 := by omega
    refine Acc.intro _ ?_
    rintro Q ⟨m,st⟩
    have vQ := raw_call_valid v st
    rcases T.five g s' st with ⟨n,_,rfl⟩ | ⟨n,_,rfl⟩
    · exact base_acc vQ (by simp [n])
    · refine short vQ ?_ (tail3_rel T g s' (by omega) R) fun r e => ?_
      · exact T.put g s' (by omega)
      · simp [tail3] at e; subst e; simp

/-- **Every valid tape of the class has a rank.** -/
theorem Tri.ranked (v : Valid P) (T : Tri P) : Ranked P :=
  (ranked_iff_acc v).mpr (Tri.acc (T.short_acc v (rel_flat P)) v T (rel_flat P))

/-! ## 6. The rank 1 -/

/-- **A valid tape of the class that begins with (0,1,2)(0,1,2,3)(0,1,2,3,4) has rank 1**: the only successor on the way is this beginning itself. -/
theorem Tri.one_of {α : Ordinal.{0}} (r : HasRankRaw P α) : Valid P → Tri P → P[2]? = some ([0,1,2,3,4],2) → α = 1 := by
  have start : ∀ {P : Pat}, Tri P → P[2]? = some ([0,1,2,3,4],2) → 3 < P.length → ∀ r, P.getLast? = some r → r.1.take 3 ≠ [0,1,2] := by
    intro P T e l r g q
    rcases T 2 _ e with s | ⟨_,_,_,_,_,_,_,_,f⟩
    · simp at s
    · rw [List.getLast?_eq_getElem?] at g
      exact (f _ _ (by omega) g 2 (List.mem_of_mem_take (i := 3) (by rw [q]; simp))).1 rfl
  have three : ∀ {P : Pat}, P[2]? = some ([0,1,2,3,4],2) → 3 ≤ P.length := fun e => (List.getElem?_eq_some_iff.mp e).1
  have last3 : ∀ {P : Pat}, P[2]? = some ([0,1,2,3,4],2) → P.length = 3 → P.getLast? = some ([0,1,2,3,4],2) := fun e l => by rw [List.getLast?_eq_getElem?,l]; exact e
  have keep : ∀ {P Q : Pat} {m}, Valid P → Tri P → P[2]? = some ([0,1,2,3,4],2) → 3 < P.length → rawStep P m = some Q → Tri Q ∧ Q[2]? = some ([0,1,2,3,4],2) := by
    intro P Q m v T e l st
    by_cases s : ∀ r, P.getLast? = some r → r.1.length ≤ 4
    · obtain ⟨a,b,_⟩ := T.step v (rel_flat P) (by omega) s st
      exact ⟨a,(b 2 (by omega)).trans e⟩
    · push Not at s
      obtain ⟨r,g,s⟩ := s
      rcases T.five g (by omega) st with ⟨n,_,_⟩ | ⟨_,_,rfl⟩
      · omega
      · exact ⟨T.put g (by omega) (by omega),by rw [tail3,List.getElem?_append_left (by simp; omega),List.getElem?_dropLast,if_pos (by omega)]; exact e⟩
  have c3 : ∀ {P : Pat}, Tri P → P[2]? = some ([0,1,2,3,4],2) → P.length = 3 → Valid P → Raw.case P = .successor := by
    intro P T e l v
    have g := last3 e l
    cases c : rawStep P 0 with
    | some Q =>
      rcases T.five g (by simp) c with ⟨_,c,_⟩ | ⟨n,_,_⟩
      · exact c
      · omega
    | none =>
      have := v.starts
      obtain ⟨S,rfl⟩ := this
      have : S.length = 1 := by simp [base] at l; omega
      obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp this
      simp [base] at e; subst e; decide
  induction r with
  | @zero P c =>
    intro v T e
    have := three e
    rw [Raw.case,if_neg (by omega)] at c
    split at c
    · cases c
    · rw [kind,if_neg (by omega)] at c
      split at c
      · cases c
      · split_ifs at c
  | @del P α c r ih =>
    intro v T e
    have l : 3 < P.length := by
      rcases (three e).eq_or_lt with l | l
      · rw [c3 T e l.symm v] at c; cases c
      · exact l
    have st : rawStep P 0 = some P.dropLast := by simp [rawStep,c]
    obtain ⟨a,b⟩ := keep v T e l st
    exact ih (raw_call_valid v st) a b
  | @succ P α c r _ =>
    intro v T e
    rcases (three e).eq_or_lt with l | l
    · have : α = 0 := hasRankRaw_unique r (.zero (by rw [Raw.case,if_pos (by simp [← l])]))
      simp [this]
    · exfalso
      rw [Raw.case,if_neg (by omega)] at c
      split at c
      · cases c
      · rw [kind,if_neg (by omega)] at c
        cases g : P.getLast? with
        | none => rw [g] at c; cases c
        | some r =>
          rw [g] at c
          have := start T e l r g
          simp only [this,false_and,if_false] at c
          cases c
  | @lim P f q c _ _ _ =>
    intro v T e
    exfalso
    rcases (three e).eq_or_lt with l | l
    · rw [c3 T e l.symm v] at c; cases c
    · rw [Raw.case,if_neg (by omega)] at c
      split at c
      · cases c
      · rw [kind,if_neg (by omega)] at c
        cases g : P.getLast? with
        | none => rw [g] at c; cases c
        | some r =>
          rw [g] at c
          have := start T e l r g
          simp only [this,false_and,if_false] at c
          cases c
  | @trans P Q α c M _ ih =>
    intro v T e
    have l : 3 < P.length := by
      rcases (three e).eq_or_lt with l | l
      · rw [c3 T e l.symm v] at c; cases c
      · exact l
    have st : rawStep P 0 = some Q := by simp [rawStep,c,M]
    obtain ⟨a,b⟩ := keep v T e l st
    exact ih (raw_call_valid v st) a b

theorem Tri.rank_one (v : Valid P) (T : Tri P) (e : P[2]? = some ([0,1,2,3,4],2)) : HasRankRaw P 1 := by
  obtain ⟨α,r⟩ := T.ranked v
  exact Tri.one_of r v T e ▸ r

end LogicUnity.CrossRepo.RoadCrossRoot.LeastFour
