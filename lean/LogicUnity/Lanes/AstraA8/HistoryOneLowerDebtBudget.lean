import LogicUnity.Lanes.AstraA8.HistoryMarkedRankDebt
import LogicUnity.Lanes.AstraA8.HistoryGeneratedReceiverPlanner

/-! A failed generated receiver stage cannot freely
reset arity. With one lower receipt and at most the
already paid upper receiver, its native terminal has
at most two named inputs. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Extra : List ℕ} {P K V : Pat} {q : R} {g : ℕ→ℕ} {a p : ℕ}

/-- Only actual observable old names matter for the
arity budget. Additional lower receipts are permitted
provided the current native chart cannot use them. -/
def OneLiveLowerSave (Γ : List ℕ) (P : Pat) (q : R) (a : ℕ) : Prop :=
  a∈Γ ∧ a < hd q ∧ ∀ x,available P q x → 3≤x → x < hd q → x=a

theorem OneLowerSave.to_live (one : OneLowerSave Γ a (hd q))
    (world : Unbounded.Real Γ P) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (strict : hd q < cutLo q) : OneLiveLowerSave Γ P q a := by
  refine ⟨one.1,one.2.1,?_⟩
  intro x used high low
  exact one.2.2 _ ((saved_of_supported_strict_left world head cut strict used low).resolve_left (by omega)) low

theorem head_strict_of_step_three (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) : hd q < cutLo q := by
  have pos : 0<arity q := by unfold arity;omega
  have b := (named row (j:=0) pos).2.1
  rwa [←head_getD] at b

theorem one_live_lower_mapped_old_alphabet
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ)
    (one : OneLiveLowerSave Γ P q a)
    (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    {r : R} (mr : r∈V.map (mapRow (g∘act q))) {x : ℕ} (mx : x∈r.1)
    (high : 3≤x) (old : x < g (P.length+1)) :
    x=g a ∨ x=g (History.receiving q) := by
  obtain ⟨r,rNative,rfl⟩ := List.mem_map.mp mr
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
  have h := support _ rNative _ my
  change g (act q y) < g (P.length+1) at old
  have below : y < cutLo q := by
    by_contra! aff
    have tail : P.length+1≤act q y := by
      have c := cuts row
      rw [act,if_neg (by omega),row.own]
      omega
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le tail
    rw [e,move.tail] at old
    omega
  have al := (step_three_old_read row width step below h.1).1
  have shape : y≤2 ∨ y=a ∨ y=hd q := by
    rcases al.eq_or_lt with eq|lt
    · exact .inr (.inr eq)
    by_cases small : y≤2
    · exact .inl small
    exact .inr (.inl (one.2.2 _ h (by omega) lt))
  change 3≤g (act q y) at high
  change g (act q y)=g a ∨ g (act q y)=g (History.receiving q)
  rcases shape with small|rfl|rfl
  · have e := Loose.fix row (by have := (world.bound head).1;omega : y < hd q)
    rw [e,move.fix _ small] at high
    omega
  · exact .inl (congrArg g (Loose.fix row one.2.1))
  have eq := (step_three_old_read row width step below h.1).2
  rw [eq,replaceHead,if_pos rfl]
  exact .inr rfl

theorem one_lower_mapped_old_alphabet
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (one : OneLowerSave Γ a (hd q))
    (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    {r : R} (mr : r∈V.map (mapRow (g∘act q))) {x : ℕ} (mx : x∈r.1)
    (high : 3≤x) (old : x < g (P.length+1)) :
    x=g a ∨ x=g (History.receiving q) :=
  one_live_lower_mapped_old_alphabet world row width step head
    (one.to_live world head cut (head_strict_of_step_three row width step)) support move mr mx high old

/-- A genuine failed stage has a marked native
obstruction of arity at most two. Arbitrarily many
irrelevant paid addresses in either receiving world
do not count as inputs. -/
theorem one_live_lower_generated_stage_arity_bound
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ)
    (recv : History.receiving q∈Γ) (one : OneLiveLowerSave Γ P q a)
    (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) (start : g (P.length+1)≤p)
    (new : ∀ x∈Extra,g (P.length+1)≤x) (only : Extra.length≤1) :
    let W := K++V.map (mapRow (g∘act q))
    let Δ := Extra++Γ.map g
    Unbounded.Real Δ W → Unbounded.Tape W → p≤W.length →
      (∀ x∈Δ,x < p) → Clear Δ p (W.drop (p-1)) →
      ¬Block Unbounded.Tape Δ p (W.drop (p-1)) →
      Unbounded.OriginRankDebt Δ W p
        (fun t=>arity t≤2 ∧ (src t < g (P.length+1) → arity t≤1)) := by
  intro W Δ real tape top older clear fail
  have lo : 3≤p := by
    have := move.nonshrinking
    have := world.base.1
    omega
  let J := fun x=>if x < g (P.length+1) then ({g a}:Finset ℕ) else {g a,g (History.receiving q)}
  have ars : g a < g (History.receiving q) := by
    apply move.lt (.inr (.inl one.1)) (.inr (.inl recv))
    apply one.2.1.trans
    unfold hd History.receiving
    rw [head_getD,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
    exact (List.pairwise_iff_getElem.mp row.increasing) 0 3 (by omega) (by omega) (by decide)
  have budget (r : R) (mr : r∈W.drop (p-1)) (_ : hd r∈Δ) (moving : hd r < src r)
      (srcPaid : src r∈Δ) (x : ℕ) (mx : x∈inputs r) :
      x∈J (src r) := by
    obtain ⟨i,tag⟩ := row_mem tape.1 (List.mem_of_mem_drop mr)
    have high := (real.bound (show hd r∈Δ by assumption)).1
    obtain ⟨paid,before⟩ := Unbounded.external_inputs_are_saved tag high
      (older _ srcPaid) srcPaid mr clear x mx
    have big := high.trans (inputs_between tag mx).1
    have actual : r∈V.map (mapRow (g∘act q)) := by
      change r∈(K++V.map (mapRow (g∘act q))).drop (p-1) at mr
      rw [List.drop_append,List.drop_of_length_le (by omega : K.length≤p-1),List.nil_append] at mr
      exact List.mem_of_mem_drop mr
    have old_name (u : ℕ) (mu : u∈Γ.map g) : u < g (P.length+1) := by
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp mu
      exact move.lt (.inr (.inl my)) (.inr (.inr (.inl le_rfl))) (by have := (world.bound my).2;omega)
    have low : x < g (P.length+1) := by
      rcases List.mem_append.mp paid with fresh|prior
      · rcases List.mem_append.mp srcPaid with same|srcOld
        · cases Extra with
          | nil => simp at fresh
          | cons z X =>
            have emp : X=[] := List.length_eq_zero_iff.mp (by change X.length+1≤1 at only;omega)
            subst X
            have hx := List.mem_singleton.mp fresh
            have hs := List.mem_singleton.mp same
            omega
        exact before.trans (old_name _ srcOld)
      exact old_name _ prior
    have shape := one_live_lower_mapped_old_alphabet world row width step head one support move
      actual (List.mem_of_mem_take mx) big low
    unfold J
    by_cases oldSource : src r < g (P.length+1)
    · rw [if_pos oldSource]
      have oldHead : hd r < g (P.length+1) := moving.trans oldSource
      have hs := one_live_lower_mapped_old_alphabet world row width step head one support move
        actual (head_mem tag) high oldHead
      have ss := one_live_lower_mapped_old_alphabet world row width step head one support move
        actual (src_mem tag) (high.trans moving.le) oldSource
      have sEq : src r=g (History.receiving q) := by
        rcases hs with h|h <;> rcases ss with s|s <;> omega
      rcases shape with h|h
      · exact Finset.mem_singleton.mpr h
      exact (before.ne (h.trans sEq.symm)).elim
    rw [if_neg oldSource]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using shape
  obtain ⟨f,L,C,t,h,s,m,shift,link,ctx,path,desc,rank,saved,bad,hz,origin,aSize⟩ :=
    Unbounded.clear_failed_payment_origin_budget (J:=J)
      real tape lo top older clear budget fail
  have count : ({g a,g (History.receiving q)}:Finset ℕ).card≤2 := by
    simpa using (Finset.card_insert_le (a:=g a) ({g (History.receiving q)}:Finset ℕ))
  have small : src t < g (P.length+1) → arity t≤1 := by
    intro old
    simpa only [J,if_pos old,Finset.card_singleton] using aSize
  have ar : arity t≤2 := by
    by_cases old : src t < g (P.length+1)
    · exact (small old).trans (by decide)
    exact (by simpa only [J,if_neg old] using aSize : arity t≤({g a,g (History.receiving q)}:Finset ℕ).card).trans count
  exact ⟨f,L,C,t,h,s,m,shift,link,ctx,path,desc,rank,saved,bad,hz,origin,ar,small⟩

theorem one_lower_generated_stage_arity_bound
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (recv : History.receiving q∈Γ) (one : OneLowerSave Γ a (hd q))
    (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) (start : g (P.length+1)≤p)
    (new : ∀ x∈Extra,g (P.length+1)≤x) (only : Extra.length≤1) :
    let W := K++V.map (mapRow (g∘act q))
    let Δ := Extra++Γ.map g
    Unbounded.Real Δ W → Unbounded.Tape W → p≤W.length →
      (∀ x∈Δ,x < p) → Clear Δ p (W.drop (p-1)) →
      ¬Block Unbounded.Tape Δ p (W.drop (p-1)) →
      Unbounded.OriginRankDebt Δ W p
        (fun t=>arity t≤2 ∧ (src t < g (P.length+1) → arity t≤1)) :=
  one_live_lower_generated_stage_arity_bound world row width step head recv
    (one.to_live world head cut (head_strict_of_step_three row width step)) support move pin start new only

#print axioms one_live_lower_generated_stage_arity_bound
#print axioms one_lower_generated_stage_arity_bound
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
