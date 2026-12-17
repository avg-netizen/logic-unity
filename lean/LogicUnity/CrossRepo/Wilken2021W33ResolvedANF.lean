import LogicUnity.CrossRepo.Wilken2021W31GreedyResolution
import LogicUnity.CrossRepo.Wilken2021Iota

namespace LogicUnity.CrossRepo.Wilken2021W33ResolvedANF
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution

noncomputable section

structure Atom where
  base : O
  k : ℕ
  arg : Code

def Atom.code (a : Atom) : Code := .theta a.base a.k a.arg
def Atom.value (a : Atom) : O := val a.code

theorem Atom.principal {a : Atom} (h : Valid a.code) : IsPrincipal (· + ·) a.value :=
  thetaLim_principal (baseLadder h.1) _ _

theorem Atom.pos {a : Atom} (h : Valid a.code) : 0<a.value :=
  thetaLim_pos (baseLadder h.1) _ _

def encode : List Atom → Code
  | [] => .hole 0
  | a::l => .sum a.code (encode l)

def front : Code → O
  | .hole p => p
  | .sum a _ => val a
  | c@(.theta _ _ _) => val c

/-- Hereditarily ordered lists of θ atoms. Terminal zero is the empty ANF list. -/
inductive Normal : Code → Prop
  | empty : Normal (.hole 0)
  | add {a : Atom} {c : Code} :
      Normal a.arg → Normal c → front c≤a.value → Normal (.sum a.code c)

def Desc (l : List Atom) : Prop := l.Pairwise (fun x y => y.value≤x.value)
def Good (l : List Atom) : Prop :=
  ∀ a∈l, Valid a.code ∧ peak a.code=0 ∧ Normal a.arg

def push (a : Atom) : List Atom → List Atom
  | [] => [a]
  | b::l => if a.value < b.value then b::l else a::b::l

def appendNormal : List Atom → List Atom → List Atom
  | [], r => r
  | a::l,r => push a (appendNormal l r)

private theorem push_members {a x : Atom} {l : List Atom} (h : x ∈ push a l) :
    x=a ∨ x∈l := by
  cases l with
  | nil => simpa [push] using h
  | cons b l =>
    rw [push] at h
    split at h
    · exact .inr h
    · exact List.mem_cons.mp h

private theorem push_data (a : Atom) (l : List Atom) (_ha : Valid a.code)
    (d : Desc l) (g : Good l) :
    Desc (push a l) ∧
    val (encode (push a l))=a.value+val (encode l) ∧
    termLength (encode (push a l))≤termLength a.code+termLength (encode l) := by
  cases l with
  | nil => simp [push,Desc,encode,val,Atom.value,termLength]
  | cons b l =>
    rw [push]
    split
    · rename_i ab
      have e : a.value+b.value=b.value :=
        isPrincipal_add_iff_add_left_eq_self.1 (Atom.principal (g b (by simp)).1) _ ab
      refine ⟨d,?_ ,Nat.le_add_left _ _⟩
      change b.value+val (encode l)=a.value+(b.value+val (encode l))
      rw [←add_assoc,e]
    · rename_i ab
      refine ⟨List.pairwise_cons.2 ⟨?_,d⟩,rfl,le_rfl⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_of_not_gt ab
      · exact ((List.pairwise_cons.1 d).1 x hx).trans (le_of_not_gt ab)

theorem appendNormal_data (l r : List Atom) (gl : Good l) (gr : Good r) (dr : Desc r) :
    Desc (appendNormal l r) ∧ Good (appendNormal l r) ∧
    val (encode (appendNormal l r))=val (encode l)+val (encode r) ∧
    termLength (encode (appendNormal l r))≤termLength (encode l)+termLength (encode r) := by
  induction l with
  | nil => exact ⟨dr,gr,(zero_add _).symm,(Nat.zero_add _).ge⟩
  | cons a l ih =>
    have ha := gl a (by simp)
    obtain ⟨d,g,e,s⟩ := ih fun x hx => gl x (List.mem_cons_of_mem _ hx)
    obtain ⟨d',e',s'⟩ := push_data a (appendNormal l r) ha.1 d g
    refine ⟨d',?_,?_,?_⟩
    · intro x hx
      rcases push_members hx with rfl | hx
      · exact ha
      · exact g x hx
    · change val (encode (push a (appendNormal l r)))=(a.value+val (encode l))+val (encode r)
      rw [e',e,add_assoc]
    · change termLength (encode (push a (appendNormal l r)))≤
        termLength a.code+termLength (encode l)+termLength (encode r)
      exact s'.trans (by omega)

private theorem encode_normal (l : List Atom) (g : Good l) (h : Desc l) :
    Valid (encode l) ∧ peak (encode l)=0 ∧ Normal (encode l) := by
  induction l with
  | nil => exact ⟨trivial,rfl,.empty⟩
  | cons a l ih =>
    have ag := g a (by simp)
    obtain ⟨vg,zg,ng⟩ := ih (fun b hb => g b (List.mem_cons_of_mem _ hb)) (List.pairwise_cons.1 h).2
    refine ⟨⟨ag.1,vg⟩,by simp [encode,peak,ag.2.1,zg],.add ag.2.2 ng ?_⟩
    cases l with
    | nil => exact zero_le
    | cons b l => exact (List.pairwise_cons.1 h).1 b (by simp)

/-- Normalize the full tree, including arguments under every θ. Strictly
smaller atoms erased by ordinal addition do not survive as fictitious size. -/
def normalize : Code → List Atom
  | .hole _ => []
  | .sum l r => appendNormal (normalize l) (normalize r)
  | .theta t k c => [⟨t,k,encode (normalize c)⟩]

theorem normalize_data {c : Code} (v : Valid c) (z : peak c=0) :
    Desc (normalize c) ∧ Good (normalize c) ∧ val (encode (normalize c))=val c ∧
      termLength (encode (normalize c))≤termLength c := by
  induction c with
  | hole p =>
    change p=0 at z
    simp [z,normalize,encode,val,termLength,Desc,Good]
  | sum l r il ir =>
    have zl : peak l=0 := le_antisymm ((le_max_left _ _).trans_eq z) zero_le
    have zr : peak r=0 := le_antisymm ((le_max_right _ _).trans_eq z) zero_le
    obtain ⟨dl,gl,el,sl⟩ := il v.1 zl
    obtain ⟨dr,gr,er,sr⟩ := ir v.2 zr
    obtain ⟨d,g,e,s⟩ := appendNormal_data (normalize l) (normalize r) gl gr dr
    exact ⟨d,g,by simpa [normalize,val,el,er] using e,s.trans (by change _≤termLength l+termLength r; omega)⟩
  | theta t k c ih =>
    obtain ⟨d,g,e,s⟩ := ih v.2.2 z
    obtain ⟨vc,zc,nc⟩ := encode_normal _ g d
    refine ⟨List.pairwise_singleton _ _,?_,?_,?_⟩
    · intro a ha
      have eq : a=⟨t,k,encode (normalize c)⟩ := by simpa [normalize] using ha
      subst a
      exact ⟨⟨v.1,e.symm ▸ v.2.1,vc⟩,zc,nc⟩
    · simp [normalize,encode,Atom.code,val,e]
    · simp only [normalize,encode,Atom.code,termLength,e,Nat.add_zero]
      split <;> omega

theorem hereditary_normal_form {c : Code} (v : Valid c) (z : peak c=0) :
    ∃ d : Code, Valid d ∧ peak d=0 ∧ Normal d ∧ val d=val c ∧ termLength d≤termLength c := by
  obtain ⟨h,g,e,s⟩ := normalize_data v z
  obtain ⟨v',z',n'⟩ := encode_normal _ g h
  exact ⟨encode (normalize c),v',z',n',e,s⟩

private def sumOrd : List O → O
  | [] => 0
  | x::l => x+sumOrd l

private theorem sumOrd_app (l r : List O) : sumOrd (l++r)=sumOrd l+sumOrd r := by
  induction l with
  | nil => simp [sumOrd]
  | cons a l ih => simp [sumOrd,ih,add_assoc]

private theorem sumOrd_dvd {p : O} {l : List O} (h : ∀ x∈l,p∣x) : p∣sumOrd l := by
  induction l with
  | nil => exact dvd_zero _
  | cons x l ih =>
    obtain ⟨u,eu⟩ := h x (by simp)
    obtain ⟨v,ev⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨u+v,by rw [sumOrd,mul_add,←eu,←ev]⟩

abbrev PrincipalList (l : List O) := ∀ x∈l, IsAddPrincipal x

private theorem last_of_principal_list (l : List O) (p : O)
    (hp : PrincipalList (l++[p])) (hd : (l++[p]).Pairwise (· ≥ ·)) :
    lastSplit (sumOrd (l++[p]))=(sumOrd l,p) := by
  have P := hp p (by simp)
  refine lastSplit_eq ⟨by rw [sumOrd_app]; simp [sumOrd],P.1,P.2,sumOrd_dvd ?_⟩
  intro x hx
  have X := hp x (List.mem_append_left _ hx)
  exact principal_dvd_of_le P.1 P.2 X.1 X.2 ((List.pairwise_append.1 hd).2.2 x hx p (by simp))

private theorem positive_snoc (l : List O) (p : O) (h : PrincipalList (l++[p])) :
    0<sumOrd (l++[p]) := by
  rw [sumOrd_app]
  have := pos_iff_ne_zero.2 (h p (by simp)).2
  simp only [sumOrd,add_zero]
  exact this.trans_le le_add_self

theorem unique_principal_values (l r : List O) (pl : PrincipalList l) (pr : PrincipalList r)
    (dl : l.Pairwise (· ≥ ·)) (dr : r.Pairwise (· ≥ ·)) (e : sumOrd l=sumOrd r) : l=r := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    induction r using List.reverseRecOn with
    | nil => rfl
    | append_singleton t p ih => exact ((positive_snoc t p pr).ne' e.symm).elim
  | append_singleton t p ih =>
    induction r using List.reverseRecOn with
    | nil => exact ((positive_snoc t p pl).ne' e).elim
    | append_singleton u q _ =>
      have hh : (sumOrd t,p)=(sumOrd u,q) :=
        (last_of_principal_list t p pl dl).symm.trans
          ((congrArg lastSplit e).trans (last_of_principal_list u q pr dr))
      have j := ih u (fun x hx => pl x (List.mem_append_left _ hx))
        (fun x hx => pr x (List.mem_append_left _ hx)) (List.pairwise_append.1 dl).1
        (List.pairwise_append.1 dr).1 (congrArg Prod.fst hh)
      have jp : p=q := congrArg Prod.snd hh
      rw [j,jp]

theorem every_ordinal_has_normal_code (x : O) :
    ∃ c : Code, Valid c ∧ peak c=0 ∧ Normal c ∧ val c=x := by
  obtain ⟨c,v,z,e⟩ := has_closed_representation x
  obtain ⟨d,v',z',n,q,_⟩ := hereditary_normal_form v z
  exact ⟨d,v',z',n,q.trans e⟩


theorem normal_retract {c : Code} (h : Normal c) : encode (normalize c)=c := by
  induction h with
  | empty => rfl
  | @add a c ha hc bound ia ic =>
    have e : normalize a.code=[a] := by
      cases a with
      | mk b k q => simp [Atom.code,normalize,ia]
    change encode (appendNormal (normalize a.code) (normalize c))=.sum a.code c
    rw [e,appendNormal,appendNormal]
    cases ec : normalize c with
    | nil =>
      rw [ec] at ic
      rw [push,←ic]
      rfl
    | cons b l =>
      rw [ec] at ic
      have lt : ¬ a.value<b.value := by
        rw [←ic] at bound
        exact not_lt.2 bound
      rw [push,if_neg lt,←ic]
      rfl

private theorem encode_ord_sum (l : List Atom) :
    val (encode l)=sumOrd (l.map Atom.value) := by
  induction l with
  | nil => rfl
  | cons a l ih => change a.value+val (encode l)=a.value+sumOrd (l.map Atom.value); rw [ih]

/-- Value-level uniqueness, even if two witnesses for the same θ atom are
syntactically different in different base contexts. -/
theorem same_normal_sum_values {c d : Code} (vc : Valid c) (vd : Valid d)
    (zc : peak c=0) (zd : peak d=0) (e : val c=val d) :
    (normalize c).map Atom.value=(normalize d).map Atom.value := by
  obtain ⟨hc,gc,ec,_⟩ := normalize_data vc zc
  obtain ⟨hd,gd,ed,_⟩ := normalize_data vd zd
  refine unique_principal_values _ _ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hx
    exact ⟨Atom.principal (gc a ha).1,(Atom.pos (gc a ha).1).ne'⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hx
    exact ⟨Atom.principal (gd a ha).1,(Atom.pos (gd a ha).1).ne'⟩
  · exact List.pairwise_map.2 hc
  · exact List.pairwise_map.2 hd
  · rw [←encode_ord_sum,←encode_ord_sum,ec,ed,e]

end
end LogicUnity.CrossRepo.Wilken2021W33ResolvedANF

#print axioms LogicUnity.CrossRepo.Wilken2021W33ResolvedANF.appendNormal_data
#print axioms LogicUnity.CrossRepo.Wilken2021W33ResolvedANF.normalize_data
#print axioms LogicUnity.CrossRepo.Wilken2021W33ResolvedANF.hereditary_normal_form
#print axioms LogicUnity.CrossRepo.Wilken2021W33ResolvedANF.unique_principal_values
#print axioms LogicUnity.CrossRepo.Wilken2021W33ResolvedANF.every_ordinal_has_normal_code
#print axioms LogicUnity.CrossRepo.Wilken2021W33ResolvedANF.normal_retract
#print axioms LogicUnity.CrossRepo.Wilken2021W33ResolvedANF.same_normal_sum_values
