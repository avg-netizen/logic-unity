import LogicUnity.Lanes.AstraA8.HistoryNativeSlice

/-! Exact criterion for extending a supported partial action to a total
history Move. Order preservation alone does not suffice: a total
strictly increasing natural-number map cannot shrink a gap. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {D : Pat} {i : ℕ} {f : ℕ→ℕ} {S : ℕ→Prop}

/-- Extend through unstated addresses by unit increments after the most
recent stated address. -/
noncomputable def fillGaps (S : ℕ→Prop) (f : ℕ→ℕ) : ℕ→ℕ
  | 0 => f 0
  | n+1 => by
    classical
    exact if S (n+1) then f (n+1) else fillGaps S f n+1

theorem fillGaps_eq {n : ℕ} (h : S n) : fillGaps S f n=f n := by
  cases n with
  | zero => rfl
  | succ n => unfold fillGaps; exact if_pos h

theorem fillGaps_last (zero : S 0) (n : ℕ) :
    ∃ a, S a ∧ a≤n ∧ fillGaps S f n=f a+(n-a) := by
  induction n with
  | zero => exact ⟨0,zero,le_rfl,by simp [fillGaps]⟩
  | succ n ih =>
    by_cases h : S (n+1)
    · exact ⟨n+1,h,le_rfl,by simp only [fillGaps_eq h,Nat.sub_self,Nat.add_zero]⟩
    obtain ⟨a,ha,le,e⟩ := ih
    refine ⟨a,ha,by omega,?_⟩
    rw [fillGaps,if_neg h,e]
    omega

def NoCompression (S : ℕ→Prop) (f : ℕ→ℕ) :=
  ∀ a, S a → ∀ b, S b → a≤b → f a+(b-a)≤f b

theorem StrictMono.noCompression {g : ℕ→ℕ} (m : StrictMono g) :
    NoCompression S g := by
  intro a ha b hb ab
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ab
  rw [Nat.add_sub_cancel_left]
  clear ab ha hb
  induction d with
  | zero => simp
  | succ d ih =>
    have h := m (show a+d<a+(d+1) by omega)
    omega

theorem fillGaps_mono (zero : S 0) (gaps : NoCompression S f) : StrictMono (fillGaps S f) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h : S (n+1)
  · obtain ⟨a,ha,le,e⟩ := fillGaps_last (f:=f) zero n
    rw [e,fillGaps_eq h]
    have b := gaps _ ha _ h (by omega : a≤n+1)
    omega
  rw [fillGaps,if_neg h]
  omega

theorem move_extension_iff (small : ∀ x, x≤2 → S x) (tail : ∀ x, i≤x → S x)
    (fix : ∀ x, x≤2 → f x=x) (aff : ∀ d, f (i+d)=f i+d) :
    (∃ g, Move i g ∧ ∀ x, S x → g x=f x) ↔ NoCompression S f := by
  constructor
  · rintro ⟨g,m,e⟩ a ha b hb le
    have h := StrictMono.noCompression (S:=S) m.mono _ ha _ hb le
    rwa [e _ ha,e _ hb] at h
  intro gaps
  refine ⟨fillGaps S f,⟨fillGaps_mono (small 0 (by decide)) gaps,?_,?_⟩,
    fun _=>fillGaps_eq⟩
  · intro x hx
    rw [fillGaps_eq (small _ hx),fix _ hx]
  intro d
  rw [fillGaps_eq (tail _ (by omega)),fillGaps_eq (tail i le_rfl),aff]

/-- A block transports through a supported partial renaming if its
needed total Move extension is available. Other rank proofs may work
without such an extension. -/
theorem Block.map_partial (b : Block Γ i D)
    (save : ∀ x∈Γ,S x) (rows : OnRows S D)
    (small : ∀ x, x≤2 → S x) (tail : ∀ x, i≤x → S x)
    (fix : ∀ x, x≤2 → f x=x) (aff : ∀ d, f (i+d)=f i+d)
    (gaps : NoCompression S f) : Block (Γ.map f) (f i) (D.map (mapRow f)) := by
  obtain ⟨g,m,e⟩ := (move_extension_iff small tail fix aff).mpr gaps
  have bb := b.map m
  have env : Γ.map g=Γ.map f := List.map_congr_left (fun x h=>e _ (save x h))
  have mapped : D.map (mapRow g)=D.map (mapRow f) := by
    apply List.map_congr_left
    intro t mt
    unfold mapRow
    rw [List.map_congr_left (fun x h=> e _ (rows t mt x h))]
  rwa [env,e _ (tail _ le_rfl),mapped] at bb

#print axioms fillGaps_last
#print axioms StrictMono.noCompression
#print axioms move_extension_iff
#print axioms Block.map_partial
end LogicUnity.Lanes.AstraA8.Transform.History
