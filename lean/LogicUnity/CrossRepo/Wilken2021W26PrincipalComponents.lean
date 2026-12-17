import LogicUnity.CrossRepo.Wilken2021W25Evaluator
namespace LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
open Ordinal Order
open LogicUnity.CrossRepo.Wilken2021
open scoped Classical
noncomputable section

abbrev O := TSOrd
abbrev eval := LogicUnity.CrossRepo.Wilken2021W25Evaluator.evalO
private abbrev R := LogicUnity.CrossRepo.Wilken2021W25Evaluator.repaired_thm336

/-- The principal part of the ν clause of Wilken Definition 3.37. -/
def nuPrincipal (r : List O) (b : O) := eval (r++[b])

/-- For a nonempty reference prefix the entire principal domain is the
μ-interval specified by Definition 3.18. -/
theorem nu_domain {l a : O} {s : List O} (rs : IsLamRS l (s++[a])) (b : O) :
    IsLamTS l ((s++[a])++[b]) ↔
      IsAddPrincipal b ∧ 1<b ∧ b≤segmentMu a := by
  constructor
  · rintro ⟨_,z,p,h⟩
    rcases h with ⟨len,_,_⟩ | ⟨s',a',eq,R',lo,hi⟩
    · have h := congrArg List.length len
      simp at h
    · have ez := (List.append_singleton_inj.mp
        (show (s++[a])++[b]=(s'++[a'])++[z] by simpa using eq)).2
      have es := (List.append_singleton_inj.mp
        (List.append_singleton_inj.mp
        (show (s++[a])++[b]=(s'++[a'])++[z] by simpa using eq)).1).2
      subst z
      subst a'
      exact ⟨p,lo,hi⟩
  · rintro ⟨p,lo,hi⟩
    refine ⟨rs.1,b,p,.inr ⟨s,a,by simp,rs,lo,hi⟩⟩

theorem nu_assignment {l : O} {r : List O} {b : O} (h : IsLamTS l (r++[b])) :
    tsExt (nuPrincipal r b)=r++[b] := R.2.1 _ ⟨l,h⟩

theorem nu_fiber {r : List O} {b x : O} (p : IsAddPrincipal x) :
    tsExt x=r++[b] ↔ IsExtTS (r++[b]) ∧ x=nuPrincipal r b := by
  constructor
  · intro h
    exact ⟨h ▸ tsExt_mem_ExtTS p,(R.2.2.1 _ p).symm.trans (congrArg eval h)⟩
  · rintro ⟨h,rfl⟩
    exact R.2.1 _ h

theorem nu_index_order {r : List O} {b c : O} (hb : IsExtTS (r++[b])) (hc : IsExtTS (r++[c])) :
    nuPrincipal r b < nuPrincipal r c ↔ b<c := by
  unfold nuPrincipal
  rw [←(R.2.2.2.1 _ _ hb hc)]
  constructor
  · intro h
    have k := seqLex_cancel h
    cases k with
    | rel h => exact h
    | cons h => cases h
  · intro h
    exact SeqLexLT.mid r h [] []

theorem nu_continuity {r : List O} {b : O} (hr : r ≠ []) (hb : IsExtTS (r++[b]))
    (lo : ω<b) (lim : ∀ x<b, ∃ y, IsAddPrincipal y ∧ x<y ∧ y<b) :
    nuPrincipal r b = sSup ((nuPrincipal r) '' {x | IsAddPrincipal x ∧ 1<x ∧ x<b}) :=
  R.2.2.2.2 r b hr hb lo lim

/-- Remark 3.38 allows the half-open υ-segment, with root values fixed. -/
def kappaPrincipal (b : O) : O :=
  if b ∈ Set.range upsilon then b else
    let p := upsilonSeg b
    eval (segPrefix p.1 p.2 ++ [b])

theorem kappa_fixes_upsilon (i : O) : kappaPrincipal (upsilon i)=upsilon i := by
  simp [kappaPrincipal]

theorem kappa_closed_upper {l : O} (L : l=0 ∨ IsSuccLimit l) (m : ℕ) :
    eval (segPrefix l m ++ [upsilon (l+(m : O)+1)]) =
      kappaPrincipal (upsilon (l+(m : O)+1)) := by
  rw [kappa_fixes_upsilon]
  have e : segPrefix l (m+1)=segPrefix l m++[upsilon (l+(m : O)+1)] := by
    simp only [segPrefix,add_assoc]
  rw [←e,←(thm_3_36_root L m).1]
  exact R.2.2.1 _ ⟨principal_of_eps (upsilon_succ_eps _),
    (one_lt_of_eps (upsilon_succ_eps _)).ne_bot⟩

theorem principal_segment_ts {l b : O} {m : ℕ} (L : l=0 ∨ IsSuccLimit l)
    (p : IsAddPrincipal b) (lo : upsilon (l+(m : O))<b)
    (hi : b≤upsilon (l+(m : O)+1)) : IsLamTS l (segPrefix l m++[b]) := by
  cases m with
  | zero =>
    refine ⟨L,b,p,.inl ⟨rfl,?_,?_⟩⟩
    · simpa using lo.le
    · simpa using hi
  | succ m =>
    let a := upsilon (l+↑(m+1 : ℕ))
    have ha : a = upsilon (l+(m : O)+1) := by simp [a,Nat.cast_succ,add_assoc]
    have b1 : 1<b := (one_lt_of_eps (upsilon_succ_eps (l+(m : O)))).trans
      (by rwa [←ha])
    have M : segmentMu a=upsilon (l+↑(m+1 : ℕ)+1) := by
      rw [ha,segmentMu_endpoint]
      simp [Nat.cast_succ,add_assoc]
    have rs : IsLamRS l (segPrefix l (m+1)) := ⟨L,m+1,[],by simp,.inl rfl⟩
    refine ⟨L,b,p,.inr ⟨segPrefix l m,a,by simp [segPrefix,a,add_assoc],?_,b1,?_⟩⟩
    · have e : segPrefix l (m+1) = segPrefix l m ++ [a] := by rw [ha]; rfl
      exact e ▸ rs
    · rwa [M]

theorem kappa_open_segment {l b : O} {m : ℕ} (L : l=0 ∨ IsSuccLimit l)
    (lo : upsilon (l+(m : O))<b) (hi : b<upsilon (l+(m : O)+1)) :
    kappaPrincipal b=eval (segPrefix l m++[b]) := by
  have nor : b ∉ Set.range upsilon := by
    rintro ⟨j,rfl⟩
    have h := upsilon_strictMono.lt_iff_lt.mp lo
    exact (upsilon_strictMono.lt_iff_lt.mp hi).not_ge (Order.add_one_le_of_lt h)
  rw [kappaPrincipal,if_neg nor,upsilonSeg_unique L lo.le hi]

theorem kappa_principal_segment {l b : O} {m : ℕ} (L : l=0 ∨ IsSuccLimit l)
    (p : IsAddPrincipal b) (lo : upsilon (l+(m : O))<b)
    (hi : b≤upsilon (l+(m : O)+1)) :
    tsExt (kappaPrincipal b)=segPrefix l m++[b] := by
  rcases lt_or_eq_of_le hi with lt | eq
  · rw [kappa_open_segment L lo lt]
    exact R.2.1 _ ⟨l,principal_segment_ts L p lo hi⟩
  · rw [eq,kappa_fixes_upsilon,(thm_3_36_root L m).1,segPrefix]

theorem kappa_equals_segment_eval {l b : O} {m : ℕ} (L : l=0 ∨ IsSuccLimit l)
    (_p : IsAddPrincipal b) (lo : upsilon (l+(m : O))<b)
    (hi : b≤upsilon (l+(m : O)+1)) :
    kappaPrincipal b = eval (segPrefix l m++[b]) := by
  rcases lt_or_eq_of_le hi with h | h
  · exact kappa_open_segment L lo h
  · rw [h]
    exact (kappa_closed_upper L m).symm

theorem kappa_segment_compare {l b c : O} {m : ℕ} (L : l=0 ∨ IsSuccLimit l)
    (pb : IsAddPrincipal b) (pc : IsAddPrincipal c)
    (lb : upsilon (l+(m : O))<b) (hb : b≤upsilon (l+(m : O)+1))
    (lc : upsilon (l+(m : O))<c) (hc : c≤upsilon (l+(m : O)+1)) :
    kappaPrincipal b<kappaPrincipal c ↔ b<c := by
  rw [kappa_equals_segment_eval L pb lb hb,kappa_equals_segment_eval L pc lc hc]
  exact nu_index_order ⟨l,principal_segment_ts L pb lb hb⟩ ⟨l,principal_segment_ts L pc lc hc⟩

theorem first_segment_image {b : O} (p : IsAddPrincipal b) (h : b ≤ infOp 1) :
    tsExt (kappaPrincipal b)=[b] := by
  have lo : upsilon (0+(0 : O))<b := by simpa [upsilon_zero] using p.2.bot_lt
  have hi : b≤upsilon (0+(0 : O)+1) := by simpa [upsilon_one] using h
  simpa [segPrefix] using kappa_principal_segment (m := 0) (Or.inl rfl) p lo hi

/-- Principal local κ uses the prescribed last-block cut. The next
round supplies the validity/depth clauses for nonprincipal indices. -/
def kappaCut (l : O) (m : ℕ) (tail : List O) (b : O) : List O :=
  if evalLast (segPrefix l m++tail) < b ∧ tail ≠ [] then segPrefix l m++tail
  else if 1+upsilon (l+m) < b then segPrefix l m++tail.takeWhile (fun a => decide (a<b))
  else let z := upsilonSeg b
       match z.2 with
       | 0 => []
       | n+1 =>
         if b=upsilon (z.1+↑(n+1 : ℕ)) then segPrefix z.1 n else segPrefix z.1 (n+1)

def localKappaPrincipal (l : O) (m : ℕ) (tail : List O) (b : O) : O :=
  let q := kappaCut l m tail b
  if q ≠ [] ∧ mnfHead b=evalLast q ∧ 1<(mnfFactors b).length then eval q * mnfTail b
  else eval (q++[b])

end
end LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.nu_domain
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.nu_assignment
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.nu_fiber
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.nu_index_order
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.nu_continuity
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.kappa_fixes_upsilon
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.kappa_closed_upper
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.kappa_principal_segment
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.kappa_segment_compare
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.first_segment_image
#print axioms LogicUnity.CrossRepo.Wilken2021W26PrincipalComponents.localKappaPrincipal
