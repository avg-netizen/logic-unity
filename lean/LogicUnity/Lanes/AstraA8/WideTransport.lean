import LogicUnity.Lanes.AstraA8.WideCases

/-! Local certificates for moving completions. Only the internal path
and its stopping inequality matter, even across a block boundary. -/
namespace LogicUnity.Lanes.AstraA8.Wide
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open LogicUnity.Lanes.AstraA9
variable {P Q C D B U V : Pat} {r : R} {i j k n x y z l : ℕ} {T : Row} {f : ℕ→ℕ}

def Path (C : Pat) (l : ℕ) : ℕ → Row → Prop
  | x,[] => predecessor C x≤l
  | x,y::ys => predecessor C x=y ∧ l<y ∧ Path C l y ys

theorem path_iff (v : Valid C) (h : l<x) (b : x≤C.length) (a : x≤n) :
    Path C l x T ↔ ((chainXs C l n x).drop 1).dropLast=T := by
  induction n generalizing x T with
  | zero => omega
  | succ n ih =>
    have lt := predecessor_lt v (by omega : 0<x) b
    rw [chainXs,if_pos h,List.drop_succ_cons,List.drop_zero]
    change _ ↔ (chainXs C l n (predecessor C x)).dropLast=T
    by_cases gt : l<predecessor C x
    · have e : (chainXs C l n (predecessor C x)).dropLast=predecessor C x::
          ((chainXs C l n (predecessor C x)).drop 1).dropLast := by
        cases n with
        | zero => omega
        | succ m =>
          rw [chainXs,if_pos gt,List.dropLast_cons_of_ne_nil (chain_nonempty _ _ _ _)]
          rfl
      rw [e]
      cases T with
      | nil => simp [Path,gt.not_ge]
      | cons y ys =>
        rw [Path,List.cons.injEq]
        by_cases eq : predecessor C x=y
        · subst y
          simp [gt,ih gt (by omega) (by omega) (T:=ys)]
        simp [eq]
    have e : chainXs C l n (predecessor C x)=[predecessor C x] := by
      cases n <;> simp [chainXs,gt]
    rw [e]
    cases T with
    | nil => simp [Path,not_lt.mp gt]
    | cons y ys =>
      simp only [Path,List.dropLast_singleton,List.nil_eq]
      constructor
      · rintro ⟨rfl,hy,_⟩;omega
      intro e;contradiction

theorem names_iff (v : Valid C) (h : gapLo r<gapHi r) (b : gapHi r≤C.length) :
    names C r=T ↔ Path C (gapLo r) (gapHi r) T.reverse := by
  rw [path_iff v h b (le_refl _),←List.reverse_inj,names,List.reverse_reverse];rfl

structure Placement (i : ℕ) (f : ℕ→ℕ) : Prop where
  low : ∀ x, x< i → f x<f i
  add : ∀ d, f (i+d)=f i+d

theorem Placement.after (a : Placement i f) (h : i≤j) : Placement j f := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  constructor
  · intro x l
    rw [a.add]
    rcases lt_or_ge x i with s|s
    · exact (a.low x s).trans_le (by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le s
    rw [a.add];omega
  intro n
  rw [Nat.add_assoc,a.add,a.add,Nat.add_assoc]

theorem Placement.bump (a : Placement i f) (k x : ℕ) :
    f (sh (i+1) k x)=sh (f i+1) k (f x) := by
  rcases lt_or_ge x i with s|s
  · have := a.low x s
    rw [sh,if_pos (by omega),sh,if_pos (by omega)]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le s
  rw [sh,sh,a.add]
  split_ifs <;> first | exact a.add d | omega | rw [Nat.add_assoc,a.add,Nat.add_assoc]

theorem map_faces (a : Placement i f) :
    (compBlock r i T).map (mapRow f)=compBlock (mapRow f r) (f i) (T.map f) := by
  have e (n) : (List.range' (i+1) n).map f=List.range' (f i+1) n := by
    rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map]
    exact List.map_inj_left.mpr (fun x _=>by simp [Nat.add_assoc,a.add])
  rw [faces,faces]
  simp only [List.map_append,List.map_singleton,List.map_map,List.length_map,
    Function.comp_def,mapRow,List.map_take,List.map_dropLast,List.map_drop,e]

theorem map_put (a : Placement i f) :
    (put r i T D).map (mapRow f)=put (mapRow f r) (f i) (T.map f) (D.map (mapRow f)) := by
  have eq : mapRow f ∘ mapRow (sh (i+1) T.length)=mapRow (sh (f i+1) T.length) ∘ mapRow f := by
    funext t
    simp [Function.comp_def,mapRow,List.map_map,a.bump]
  rw [put,put,List.map_append,map_faces a,List.map_map,List.map_map,eq,List.length_map]

def place (C : Pat) (i : ℕ) (r : R) (D : Pat) :=
  if suitable r.1 then put r i (names C r) D else r::D

def sweep (C : Pat) : ℕ → Pat → Pat → Pat
  | _,[],D => D
  | i,r::B,D => place C i r (sweep C (i+1) B D)

theorem expand_block (h : U++B<+:C) (D : Pat) :
    expand C (U++B).length D=expand C U.length (sweep C (U.length+1) B D) := by
  induction B generalizing U with
  | nil => simp [sweep]
  | cons r B ih =>
    have e : U++r::B=U++[r]++B := by simp
    rw [e] at h ⊢
    obtain ⟨X,eq⟩ := h
    have atU : C.getD U.length ([],0)=r := by
      simp [←eq,List.getD_eq_getElem?_getD]
    rw [ih ⟨X,eq⟩,List.length_append,List.length_singleton,expand,atU,sweep,place]

open RawStableCopy

theorem finish_block (v : Valid (U++B)) (a : Stable U) :
    finish (U++B)=U++sweep (U++B) (U.length+1) B [] := by
  rw [finish,expand_block (List.prefix_refl _),expand_stable v (by simp)
    (by rwa [List.take_left]),List.take_left]

def Routes (C Q : Pat) (f : ℕ→ℕ) (B : Pat) :=
  ∀ r∈B, suitable r.1=true →
    Path Q (gapLo (mapRow f r)) (gapHi (mapRow f r)) ((names C r).map f).reverse

theorem map_sweep (v : Valid Q) (b : B.map (mapRow f) ⊆ Q)
    (a : Placement i f) (m : Routes C Q f B) :
    (sweep C i B D).map (mapRow f)=sweep Q (f i) (B.map (mapRow f)) (D.map (mapRow f)) := by
  induction B generalizing i with
  | nil => rfl
  | cons r B ih =>
    rw [sweep,List.map_cons,sweep,place,place]
    have recu := ih ((List.cons_subset.mp b).2) (a.after (by omega : i≤ i+1))
      (fun t e=>m t (List.mem_cons_of_mem _ e))
    rw [a.add] at recu
    have su : suitable (mapRow f r).1=suitable r.1 := by simp [mapRow,suitable]
    rw [su]
    by_cases h : suitable r.1=true
    · obtain ⟨k,bk,hk⟩ := List.getElem_of_mem ((List.cons_subset.mp b).1)
      have w := v.rows k bk
      rw [hk] at w
      have l := gap_bounds w (su.trans h)
      have n := (names_iff v l.1 (by omega)).mpr (m r (by simp) h)
      rw [if_pos h,if_pos h,n,map_put a,recu]
    rw [if_neg h,if_neg h,List.map_cons,recu]

theorem transport (v : Valid (U++B)) (w : Valid (V++B.map (mapRow f)))
    (su : Stable U) (sv : Stable V) (a : Placement (U.length+1) f)
    (e : f (U.length+1)=V.length+1) (m : Routes (U++B) (V++B.map (mapRow f)) f B) :
    finish (V++B.map (mapRow f))=V++((finish (U++B)).drop U.length).map (mapRow f) := by
  rw [finish_block w sv,finish_block v su,List.drop_left,
    map_sweep w (List.subset_append_right ..) a m,e,List.map_nil]

theorem send_start (u : RowAt n r) (d : ℕ) : send r (cutLo r+d)=n+d := by
  have h : r.1.headD 0≤cutLo r := head_le_cut u.increasing u.step_fits
  rw [send,if_neg (by omega),if_neg (by omega),u.own];omega

theorem send_place (u : RowAt n r) : Placement (cutLo r) (send r) := by
  have top : send r (cutLo r)=n := by simpa using send_start u 0
  refine ⟨?_,fun d=>by rw [top,send_start u]⟩
  intro x hx
  rw [top,send]
  have b := cuts u
  split
  · omega
  generalize (inputs r).idxOf x=j
  by_cases h : j<(targets r).length
  · rw [List.getD_eq_getElem _ _ h]
    have l : j<arity r := by rwa [←(lengths u).2.1]
    have fit : r.2+j<r.1.length := by unfold arity at l;omega
    unfold targets at h ⊢
    rw [List.getElem_take,List.getElem_drop,←List.getD_eq_getElem _ _ fit]
    exact (named u l).2.2.2.1
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  change 0<n;omega

theorem M_transport (v : Valid (P++[r])) (size : 2≤P.length) (pos : 0<cutLo r)
    (ok : Supports (allowed r) (spanRows P r)) (su : Stable U) (sp : Stable P)
    (e : U.length+1=cutLo r) (w : Valid (U++spanRows P r))
    (m : Routes (U++spanRows P r) (image P r) (send r) (spanRows P r)) :
    M (P++[r])=some (P++((finish (U++spanRows P r)).drop U.length).map (mapRow (send r))) := by
  have cp := (copy_iff v size (Q:=image P r)).mpr ⟨pos,ok,rfl⟩
  apply (M_iff v size).mpr
  refine ⟨pos,ok,Eq.symm (transport w (copied_valid v cp) su sp ?_ ?_ m)⟩
  · rw [e];exact send_place (rowAt_last v)
  rw [e];simpa using send_start (rowAt_last v) 0

#print axioms path_iff
#print axioms names_iff
#print axioms Placement.after
#print axioms Placement.bump
#print axioms map_faces
#print axioms map_put
#print axioms expand_block
#print axioms finish_block
#print axioms map_sweep
#print axioms transport
#print axioms send_start
#print axioms send_place
#print axioms M_transport
end LogicUnity.Lanes.AstraA8.Wide
