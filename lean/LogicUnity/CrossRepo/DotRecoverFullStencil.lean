import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Sort
import Mathlib.Order.Hom.Basic

namespace LogicUnity.CrossRepo.DotRecoverFullStencil
variable {X Y : Type} [LinearOrder X] [LinearOrder Y] {n : ℕ}

abbrev Tag (X : Type) := X×Bool×Bool

def block (a b : Fin n→X) (i : Fin n) : List (Tag X) :=
  if a i<b i then [(a i,true,false),(b i,false,true)]
  else if b i<a i then [(b i,false,true),(a i,true,false)]
  else [(a i,true,true)]

def rows (a b : Fin n→X) : List (Tag X) :=
  (List.finRange n).flatMap (block a b)

def apart (a b : Fin n→X) : Prop := ∀ i j,i<j→max (a i) (b i)<min (a j) (b j)

def sameSigns (a b : Fin n→X) (c d : Fin n→Y) : Prop :=
  ∀ i,(a i<b i↔c i<d i) ∧ (b i<a i↔d i<c i)

theorem block_value {a b : Fin n→X} {i : Fin n} {p : Tag X}
    (M : p∈block a b i) : p.1=a i ∨ p.1=b i := by
  unfold block at M
  split at M
  · simp at M; rcases M with rfl|rfl <;> simp
  · split at M
    · simp at M;rcases M with rfl|rfl <;> simp
    · simp at M;subst p;exact Or.inl rfl

theorem block_left {a b : Fin n→X} {i : Fin n} {p : Tag X}
    (M : p∈block a b i) : p.2.1=true ↔ p.1=a i := by
  unfold block at M
  split at M
  · rename_i H
    simp at M;rcases M with rfl|rfl
    · simp
    · simp [H.ne']
  · rename_i H
    split at M
    · rename_i L
      simp at M;rcases M with rfl|rfl
      · simp [L.ne]
      · simp
    · simp at M;subst p;simp

theorem block_right {a b : Fin n→X} {i : Fin n} {p : Tag X}
    (M : p∈block a b i) : p.2.2=true ↔ p.1=b i := by
  unfold block at M
  split at M
  · rename_i H
    simp at M;rcases M with rfl|rfl
    · simp [H.ne]
    · simp
  · rename_i H
    split at M
    · rename_i L
      simp at M;rcases M with rfl|rfl
      · simp
      · simp [L.ne']
    · rename_i L
      simp at M;subst p
      simp [le_antisymm (le_of_not_gt L) (le_of_not_gt H)]

theorem block_has_left (a b : Fin n→X) (i : Fin n) :
    ∃ p∈block a b i,p.1=a i ∧ p.2.1=true := by
  unfold block
  split <;> (try split)
  · exact ⟨(a i,true,false),by simp,rfl,rfl⟩
  · exact ⟨(a i,true,false),by simp,rfl,rfl⟩
  · exact ⟨(a i,true,true),by simp,rfl,rfl⟩

theorem block_has_right (a b : Fin n→X) (i : Fin n) :
    ∃ p∈block a b i,p.1=b i ∧ p.2.2=true := by
  unfold block
  split
  · exact ⟨(b i,false,true),by simp,rfl,rfl⟩
  · rename_i H
    split
    · exact ⟨(b i,false,true),by simp,rfl,rfl⟩
    · rename_i L
      exact ⟨(a i,true,true),by simp,le_antisymm (le_of_not_gt L) (le_of_not_gt H),rfl⟩

theorem block_order (a b : Fin n→X) (i : Fin n) :
    List.Pairwise (fun p q : Tag X=>p.1<q.1) (block a b i) := by
  unfold block
  split
  · simp_all
  · split <;> simp_all

-- The between-block comparison uses either end of each min/max.
theorem between_blocks' {a b : Fin n→X} (H : apart a b) {i j : Fin n} (L : i<j)
    {p q : Tag X} (P : p∈block a b i) (Q : q∈block a b j) : p.1<q.1 := by
  have C : p.1≤max (a i) (b i) := (block_value P).elim (fun E=>E ▸ le_max_left ..) (fun E=>E ▸ le_max_right ..)
  have D : min (a j) (b j)≤q.1 := (block_value Q).elim (fun E=>E ▸ min_le_left ..) (fun E=>E ▸ min_le_right ..)
  exact C.trans_lt ((H i j L).trans_le D)

theorem rows_order_aux {a b : Fin n→X} (H : apart a b)
    {l : List (Fin n)} (P : l.Pairwise (·<·)) :
    List.Pairwise (fun p q : Tag X=>p.1<q.1) (l.flatMap (block a b)) := by
  induction l with
  | nil => simp
  | cons i l IH =>
    obtain ⟨L,T⟩ := List.pairwise_cons.mp P
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨block_order a b i,IH T,?_⟩
    intro p P q Q
    obtain ⟨j,J,R⟩ := List.mem_flatMap.mp Q
    exact between_blocks' H (L j J) P R

theorem rows_order {a b : Fin n→X} (H : apart a b) :
    List.Pairwise (fun p q : Tag X=>p.1<q.1) (rows a b) :=
  rows_order_aux H (by
    rw [List.pairwise_iff_getElem]
    intro i j I J L
    simpa using L)

theorem block_signs {a b : Fin n→X} {c d : Fin n→Y} (H : sameSigns a b c d) (i : Fin n) :
    (block a b i).map Prod.snd=(block c d i).map Prod.snd := by
  by_cases L : a i<b i
  · simp [block,L,(H i).1.mp L]
  · have L' : ¬c i<d i := fun T=>L ((H i).1.mpr T)
    by_cases R : b i<a i
    · simp [block,L,L',R,(H i).2.mp R]
    · have R' : ¬d i<c i := fun T=>R ((H i).2.mpr T)
      simp [block,L,L',R,R']

theorem rows_signs {a b : Fin n→X} {c d : Fin n→Y} (H : sameSigns a b c d) :
    (rows a b).map Prod.snd=(rows c d).map Prod.snd := by
  simp only [rows,List.map_flatMap]
  exact List.flatMap_congr (fun i _=>block_signs H i)

def leftChart (a : Fin n→X) : Finset X := Finset.univ.image a

def leftFlags (l : List (Tag X)) : Finset (Fin l.length) :=
  Finset.univ.filter (fun i=>l[i].2.1=true)
def rightFlags (l : List (Tag X)) : Finset (Fin l.length) :=
  Finset.univ.filter (fun i=>l[i].2.2=true)

def points (l : List (Tag X)) (H : l.Pairwise (fun p q=>p.1<q.1)) : Fin l.length ↪o X :=
  OrderEmbedding.ofStrictMono (fun i=>l[i].1) (fun i j K=>List.pairwise_iff_getElem.mp H _ _ i.prop j.prop K)

theorem rows_left (a b : Fin n→X) (H : apart a b) :
    (leftFlags (rows a b)).map (points (rows a b) (rows_order H)).toEmbedding=leftChart a := by
  ext v
  constructor
  · intro M
    obtain ⟨i,I,E⟩ := Finset.mem_map.mp M
    have Tag := (Finset.mem_filter.mp I).2
    obtain ⟨j,J,P⟩ := List.mem_flatMap.mp (show (rows a b)[i]∈rows a b from List.getElem_mem i.prop)
    have V := (block_left P).mp Tag
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,V.symm.trans E⟩
  · intro M
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp M
    obtain ⟨p,P,E,T⟩ := block_has_left a b j
    have Q : p∈rows a b := List.mem_flatMap.mpr ⟨j,by simp,P⟩
    obtain ⟨i,I,F⟩ := List.getElem_of_mem Q
    exact Finset.mem_map.mpr ⟨⟨i,I⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (rows a b)[i].2.1=true;rw [F];exact T⟩,by change (rows a b)[i].1=a j;rw [F];exact E⟩

theorem rows_right (a b : Fin n→X) (H : apart a b) :
    (rightFlags (rows a b)).map (points (rows a b) (rows_order H)).toEmbedding=leftChart b := by
  ext v
  constructor
  · intro M
    obtain ⟨i,I,E⟩ := Finset.mem_map.mp M
    have Tag := (Finset.mem_filter.mp I).2
    obtain ⟨j,J,P⟩ := List.mem_flatMap.mp (show (rows a b)[i]∈rows a b from List.getElem_mem i.prop)
    have V := (block_right P).mp Tag
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,V.symm.trans E⟩
  · intro M
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp M
    obtain ⟨p,P,E,T⟩ := block_has_right a b j
    have Q : p∈rows a b := List.mem_flatMap.mpr ⟨j,by simp,P⟩
    obtain ⟨i,I,F⟩ := List.getElem_of_mem Q
    exact Finset.mem_map.mpr ⟨⟨i,I⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change (rows a b)[i].2.2=true;rw [F];exact T⟩,by change (rows a b)[i].1=b j;rw [F];exact E⟩

/-- The two pairs have a single common finite order stencil with
the two membership masks preserved. This is completely independent
of any ordinal labels carried by the charts. -/
theorem common_stencil {a b : Fin n→X} {c d : Fin n→Y}
    (AB : apart a b) (CD : apart c d) (S : sameSigns a b c d) :
    ∃ m : ℕ, ∃ (e : Fin m↪o X) (f : Fin m↪o Y) (P Q : Finset (Fin m)),
      P.map e.toEmbedding=leftChart a ∧ Q.map e.toEmbedding=leftChart b ∧
      P.map f.toEmbedding=leftChart c ∧ Q.map f.toEmbedding=leftChart d := by
  let l := rows a b
  let r := rows c d
  have Flags : l.map Prod.snd=r.map Prod.snd := rows_signs S
  have Len : l.length=r.length := by simpa using congrArg List.length Flags
  let cast : Fin l.length↪o Fin r.length := OrderEmbedding.ofStrictMono
    (fun i=>⟨i.val,Len ▸ i.prop⟩) (by intro i j H; exact H)
  have Flag (i : Fin l.length) : l[i].2=r[cast i].2 := by
    have E := congrArg (fun m : List (Bool×Bool)=>m[i.val]?) Flags
    have I : i.val<r.length := Len ▸ i.prop
    rw [List.getElem?_eq_getElem (by simpa using i.prop),
      List.getElem?_eq_getElem (by simp only [List.length_map];exact I)] at E
    change l[i.val].2=r[i.val].2
    simpa only [List.getElem_map] using Option.some.inj E
  have LF : (leftFlags l).map cast.toEmbedding=leftFlags r := by
    ext j
    constructor
    · intro H
      obtain ⟨i,I,rfl⟩ := Finset.mem_map.mp H
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change r[cast i].2.1=true
      rw [←Flag i]
      exact (Finset.mem_filter.mp I).2
    · intro H
      let i : Fin l.length := ⟨j.val,Len.symm ▸ j.prop⟩
      have E : cast i=j := rfl
      refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,E⟩
      change l[i].2.1=true
      rw [Flag i]
      change r[j.val].2.1=true
      exact (Finset.mem_filter.mp H).2
  have RF : (rightFlags l).map cast.toEmbedding=rightFlags r := by
    ext j
    constructor
    · intro H
      obtain ⟨i,I,rfl⟩ := Finset.mem_map.mp H
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      change r[cast i].2.2=true
      rw [←Flag i]
      exact (Finset.mem_filter.mp I).2
    · intro H
      let i : Fin l.length := ⟨j.val,Len.symm ▸ j.prop⟩
      have E : cast i=j := rfl
      refine Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,E⟩
      change l[i].2.2=true
      rw [Flag i]
      change r[j.val].2.2=true
      exact (Finset.mem_filter.mp H).2
  refine ⟨l.length,points l (rows_order AB),cast.trans (points r (rows_order CD)),
    leftFlags l,rightFlags l,rows_left a b AB,rows_right a b AB,?_,?_⟩
  · rw [show (cast.trans (points r (rows_order CD))).toEmbedding=
      cast.toEmbedding.trans (points r (rows_order CD)).toEmbedding from rfl,←Finset.map_map,LF]
    exact rows_left c d CD
  · rw [show (cast.trans (points r (rows_order CD))).toEmbedding=
      cast.toEmbedding.trans (points r (rows_order CD)).toEmbedding from rfl,←Finset.map_map,RF]
    exact rows_right c d CD

#print axioms common_stencil
#print axioms rows_order
#print axioms rows_signs
#print axioms rows_left
#print axioms rows_right
end LogicUnity.CrossRepo.DotRecoverFullStencil
