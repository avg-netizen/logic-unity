import LogicUnity.Lanes.AstraA8.HistoryAction
namespace LogicUnity.Lanes.AstraA8.Transform.History
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Q H K U T V W Z B D S : Pat} {r t q : R} {a b c p d e i j n k : ℕ}

variable {x : ℕ} {Γ : List ℕ} {g : ℕ→ℕ}

/-- Binary number with the largest saved address most significant. -/
def weight : List ℕ → R → ℕ
  | [],_ => 0
  | x::xs,r => (if x∈r.1 then 2^xs.length else 0)+weight xs r

theorem weight_lt (Γ : List ℕ) (r : R) : weight Γ r<2^Γ.length := by
  induction Γ with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [weight,List.length_cons,pow_succ]
    split <;> omega

theorem Real.bound (u : Real Γ W) (m : x∈Γ) : 3≤x ∧ x≤W.length := by
  obtain ⟨_,_,l,b,_⟩ := u.split m
  exact ⟨l,b⟩

theorem Real.exposed (u : Real Γ W) (m : p∈Γ) (b : k∈Γ) (lt : k<p)
    (mt : t∈W.drop (p-1)) (mx : x∈t.1) (lo : x<k) : x≤2 ∨ x∈Γ := by
  induction Γ with
  | nil => simp at m
  | cons i Γ ih =>
    obtain ⟨_,_,_,v,c⟩ := pushed.mp u
    rcases List.mem_cons.mp m with rfl|m
    · rcases List.mem_cons.mp b with rfl|b
      · omega
      rcases c.1 _ mt _ mx with h|h|h|h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
      · omega
      exact (lo.not_ge (h.1 _ b).le).elim
    have z := (v.bound m).2
    rw [List.length_take] at z
    rcases List.mem_cons.mp b with rfl|b
    · omega
    exact (ih u.tail m b).imp_right (List.mem_cons_of_mem _)

theorem Real.decrease (u : Real Γ W) (m : hd q∈Γ) (mem : hd q∈q.1)
    (lower : ∀ x∈Γ, g x∈r.1 → hd q≤x → hd q<x ∧ x∈q.1) :
    weight (Γ.map g) r<weight Γ q := by
  induction Γ with
  | nil => simp at m
  | cons i Γ ih =>
    obtain ⟨_,_,_,v,_⟩ := pushed.mp u
    have b := weight_lt (Γ.map g) r
    rw [List.length_map] at b
    rw [List.map_cons,weight,weight,List.length_map]
    rcases List.mem_cons.mp m with m|m
    · have miss : g i∉r.1 := fun h=>(lower i (by simp) h m.le).1.ne m
      rw [if_neg miss,if_pos (show i∈q.1 by rw [←m];exact mem)]
      omega
    have lt := ih u.tail m (fun x h=>lower x (List.mem_cons_of_mem _ h))
    have l := (v.bound m).2
    rw [List.length_take] at l
    by_cases h : g i∈r.1
    · rw [if_pos h,if_pos (lower i (by simp) h (by omega)).2];omega
    rw [if_neg h];omega

def Saved (Γ : List ℕ) (q : R) :=
  ∀ x∈q.1, 3≤x → x≤src q → x∈Γ

def Missing (Γ : List ℕ) (W : Pat) (q : R) :=
  ∃ t∈spanRows W q, src t<cutLo q ∧ cutLo q<act q (src t) ∧ act q (src t)∉Γ

def available (W : Pat) (q : R) (x : ℕ) :=
  Dom q x ∧ (x≤2 ∨ (∃ t∈spanRows W q, x∈t.1) ∨ cutLo q≤x)

def Horizon (Γ : List ℕ) (q : R) :=
  ∀ y∈q.1, 3≤y → y∉Γ → ∀ x∈Γ,x<y

theorem offer (u : Real Γ W) (m : cutLo q∈Γ) (row : RowAt n q)
    (h : 3≤hd q) (b : hd q∈Γ) (lt : hd q<cutLo q) (z : Horizon Γ q) :
    Admitted Γ (W.take (cutLo q-1)).length (available W q) (act q) := by
  have l := (u.bound m).1
  rintro x ⟨d,lx|⟨t,mt,mx⟩|hi⟩ le
  · rw [(act_ren row h).fix x lx];exact .inl lx
  · rw [List.length_take] at le
    by_cases low : x<hd q
    · rw [Loose.fix row low]
      exact (u.exposed m b lt (List.mem_of_mem_take mt) mx low).imp_right Or.inl
    have a := act_band row d (by omega)
    by_cases paid : act q x∈Γ
    · exact .inr (.inl paid)
    exact .inr (.inr (z _ (act_old row (by omega) (by omega) (by omega)).2 (by omega) paid))
  rw [List.length_take] at le;omega

#print axioms weight_lt
#print axioms Real.bound
#print axioms Real.exposed
#print axioms Real.decrease
#print axioms offer
end LogicUnity.Lanes.AstraA8.Transform.History
