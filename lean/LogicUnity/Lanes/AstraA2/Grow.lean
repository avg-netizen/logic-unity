import LogicUnity.Lanes.AstraA2.Layout

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA

namespace Layout
variable (b : Layout)

def withKids (k : U5) : Layout where
  floor := max 3 b.floor
  width := b.width+size5 k
  pos := by have := b.pos; omega
  atRow j := b.atRow j ++ enc5 k j 0 0 (j+b.width)
  len j h := by rw [List.length_append,b.len _ (by omega),length_enc5]
  bound j h r hr v hv := by
    rcases List.mem_append.mp hr with hm | hm
    · have := b.bound _ (by omega) r hm v hv; omega
    · exact enc5_le (by omega) _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) r hm v hv
  move a j d ha hj := by
    have S := @shift_sh a d (by omega)
    rw [List.map_append,b.move _ _ _ (by omega) hj,enc5_map S _ _ _ _ _ (by omega),S.ge _ hj,S.z0]
    rw [show j+b.width+d = j+d+b.width by omega]

private theorem kids_stable {R : Pat} {a : ℕ} (ha : (base ++ R).length+1 = a) (hf : b.floor ≤ a)
    (hs : Stable ((base ++ R) ++ b.atRow a)) {k : U5} (hk : Kids5 k) :
    Stable ((base ++ R) ++ (b.withKids k).atRow a) := by
  intro tail r hr hsu
  change Triv (((base ++ R) ++ (b.atRow a ++ enc5 k a 0 0 (a+b.width))) ++ tail) r
  change r ∈ (base ++ R) ++ (b.atRow a ++ _) at hr
  rw [← List.append_assoc] at hr ⊢
  rcases List.mem_append.mp hr with h | h
  · rw [List.append_assoc]
    exact hs _ r h hsu
  · rw [List.append_assoc base R]
    exact (triv_enc5 _).1 ((wf5_ok _).2.2 hk) (R ++ b.atRow a) tail _ _ _
      (by simp [b.len _ hf] at *; omega) (by have := b.pos; omega) r h hsu

private theorem trans_kind {P : Pat} {a : ℕ} (ha : 3 ≤ a) (hlen : 2 ≤ P.length) {k : U5}
    (hk : Kids5 k) (h : steps5 k ≠ 0) :
    kind (P ++ (b.withKids k).atRow a) = .M := by
  cases hk with
  | nil => exact absurd rfl h
  | @child i z _ hz =>
    let t := a+b.width+size5 i
    obtain ⟨X,s,l,he,hh⟩ := (enc5_last_trans z).1 ((wf5_ok _).1 hz) h t a (t+1)
      (by dsimp [t]; omega) (by omega) (by omega)
    let pre := P ++ (b.atRow a ++ (enc5 i a 0 0 (a+b.width) ++ nodeRow a t :: X))
    have e : P ++ (b.withKids (.child i z)).atRow a = pre ++ [(s,l)] := by
      simp [withKids,pre,t,enc5,List.append_assoc] at he ⊢
      rw [he]
    rw [e,kind_concat (by simp [pre]; omega),if_neg (fun H => hh H.1),if_neg (fun H => hh H.1)]

theorem dyadic_mul (α v : O) : (⨆ m : ℕ, α+v*((2^(m+1) : ℕ) : O)) = α+v*ω := by
  rw [← iSup_mul_natCast,Ordinal.add_iSup]
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n : ℕ => α+v*n) _
  · apply Ordinal.iSup_le
    intro n
    apply le_trans _ (Ordinal.le_iSup (fun m : ℕ => α+v*((2^(m+1) : ℕ) : O)) n)
    have hn : (n : O) ≤ ((2^(n+1) : ℕ) : O) := by
      exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))
    exact (add_le_add_iff_left α).2 (mul_le_mul_right hn v)

/-- A ranked root block may be followed inside that root by an arbitrary U5 child forest. -/
theorem adds_withKids {δ : O} (hb : b.Adds (ω^δ)) (hf : b.floor ≤ 3) {k : U5} (hk : Kids5 k) :
    (b.withKids k).Adds (ω^(δ+t5 k)) := by
  suffices aux : ∀ {z : U5} {β : O}, HasRankU5 z β → Kids5 z → (b.withKids z).Adds (ω^(δ+β)) from
    fun {_ _ _} ha hs hr => aux (theorem_J5 ((wf5_ok _).2.2 hk)) hk ha hs hr
  intro z β h
  induction h with
  | nil =>
    intro _ R α a ha hs hr
    simpa [withKids,enc5] using hb ha hs hr
  | @succ i β _ ih =>
    intro hk R α a ha hs hr
    cases hk with
    | child hi _ =>
      have h3 : 3 ≤ a := by simp [base] at ha; omega
      have hf' : b.floor ≤ a := hf.trans h3
      let B := b.withKids i
      let j := a+b.width+size5 i
      have hfB : B.floor ≤ a := max_le h3 hf'
      have e : (b.withKids (.child i .nil)).atRow a = B.atRow a ++ [nodeRow a j] := by
        simp [B,withKids,enc5,j,List.append_assoc]
      refine ⟨b.kids_stable ha hf' (hb ha hs hr).1 (.child hi .nil),?_⟩
      rw [e,← List.append_assoc,← add_assoc δ,opow_add_one,← dyadic_mul]
      apply HasRankRaw.lim _ _ _ (fun m => B.E_leaf ha hfB h3 j (m+1))
        (fun m => (B.adds_blocks (ih hi) ha hfB hs hr _).2)
      rw [List.append_assoc base R,case_node,if_neg (by omega)]
  | @trans z β h _ ih =>
    intro hk R α a ha hs hr
    have h3 : 3 ≤ a := by simp [base] at ha; omega
    have hf' := hf.trans h3
    have hp : ((base ++ R) ++ b.atRow a).length+1 = a+b.width := by simp [b.len _ hf'] at *; omega
    have hw := b.pos
    have cp := (copied_enc5 z).2.2 hk h ((base ++ R) ++ b.atRow a) a 0 (a+b.width)
      hp h3 (by omega)
    have cp2 : copied ((base ++ R) ++ (b.withKids z).atRow a) =
        some ((base ++ R) ++ (b.withKids (M5 z)).atRow a) := by
      simpa only [withKids,List.append_assoc] using cp
    have ht := (ih ((wf5_M5 z).2.2 hk)) ha hs hr
    refine ⟨b.kids_stable ha hf' (hb ha hs hr).1 hk, HasRankRaw.trans ?_ (M_of_triv cp2 ?_) ht.2⟩
    · rw [Raw.case,if_neg (by change ((base ++ R) ++ (b.atRow a ++ _)).length ≠ 2
                              simp only [List.length_append,b.len _ hf',base,List.length_cons,List.length_nil]; omega),
        cp2,if_neg (Option.some_ne_none _)]
      exact b.trans_kind h3 (by simp [base]) hk h
    · intro r hm hsu
      simpa only [List.append_nil] using ht.1 [] r hm hsu
  | @lim z lim f _ ih =>
    intro hk R α a ha hs hr
    have h3 : 3 ≤ a := by simp [base] at ha; omega
    have hf' := hf.trans h3
    have hw := b.pos
    have len : ((base ++ R) ++ b.atRow a).length+1 = a+b.width := by simp [b.len _ hf'] at *; omega
    refine ⟨b.kids_stable ha hf' (hb ha hs hr).1 hk,?_⟩
    rw [(isNormal_add_right δ).map_iSup Ordinal.bddAbove_of_small,
      (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,
      (isNormal_add_right α).map_iSup Ordinal.bddAbove_of_small]
    apply HasRankRaw.lim _ (fun m => (base ++ R) ++ (b.withKids (E5 (m+1) z)).atRow a)
    · obtain ⟨X,q,j,hq,e⟩ := enc5_last_lim z (Or.inl ((wf5_ok z).2.2 hk)) lim a 0 0 (a+b.width) (by omega)
      change Raw.case ((base ++ R) ++ (b.atRow a ++ enc5 z a 0 0 (a+b.width))) = _
      rw [e,← List.append_assoc (b.atRow a),← List.append_assoc (base ++ R),List.append_assoc base R,case_node,if_neg hq.ne']
    · intro m
      simpa only [withKids,List.append_assoc] using E_enc5 (m+1) z (Or.inl ((wf5_ok z).2.2 hk)) lim
        a 0 0 (a+b.width) ((base ++ R) ++ b.atRow a) len (by omega) (by omega) (by omega) (by omega)
    · intro m; exact ((ih m ((wf5_E5 _ _).2.2 hk)) ha hs hr).2

end Layout
end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.Layout.adds_withKids
