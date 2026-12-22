import Reduce

/-! Induction on physical comparisons after all finite reductions.
The old rank is arbitrary. New dependencies are tracked under the
same invariant predicate as the conclusion that needed them. -/
namespace Row314.Refinement

set_option maxRecDepth 14000
set_option maxHeartbeats 18000000

def Cut (b : ℕ) := ∃ n, b=B n ∧ ¬ Required n
def calls (b : ℕ) := (reduce ((b-7570)/294912)).map B

theorem calls_at (n : ℕ) : calls (B n)=(reduce n).map B := by
  unfold calls B
  rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0<294912)]

theorem off {k : ℕ} (ok : Required k) : ¬ Cut (B k) := by
  rintro ⟨n,e,h⟩
  unfold B at e
  have q : k=n := by omega
  exact h (q ▸ ok)

theorem normalized {P : ℕ → Prop} (inv : Inv P) (n : ℕ) :
    Q P (B n) ↔ Test P n := by
  obtain ⟨u,v⟩ := normalize n
  exact iff_congr (equal inv ⟨15,0,u⟩) (equal inv ⟨15,0,v⟩)

theorem facts {b : ℕ} (h : Cut b) :
    (calls b).length ≤ 3 ∧ ∀ c ∈ calls b, Valid c ∧ ¬Cut c ∧ c ≤ 3370881*b := by
  obtain ⟨n,rfl,_⟩ := h
  rw [calls_at,List.length_map]
  obtain ⟨_,l,g⟩ := reduction (P:=fun _ => True) (fun _ => Iff.rfl) n
  refine ⟨l,?_⟩
  intro c m
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  obtain ⟨q,cost⟩ := g k hk
  refine ⟨valid _,off q,?_⟩
  unfold B
  omega

theorem all_holds {P : ℕ → Prop} {ns : List ℕ} (h : ∀ n ∈ ns, Test P n) :
    holds P ns := by
  induction ns with
  | nil => exact True.intro
  | cons n ns ih =>
    have a := h n List.mem_cons_self
    have b := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    exact Iff.intro (fun _ => b) (fun _ => a)

theorem buy {P : ℕ → Prop} (inv : Inv P) {b : ℕ} (h : Cut b)
    (ok : ∀ c ∈ calls b, Q P c) : Q P b := by
  obtain ⟨n,rfl,_⟩ := h
  rw [calls_at] at ok
  rw [normalized inv,(reduction inv _).1]
  apply all_holds
  intro k hk
  exact (normalized inv k).mp (ok _ (List.mem_map.mpr ⟨k,hk,rfl⟩))

def top (W : ℕ → ℕ) : List ℕ → ℕ
 | [] => 0
 | c::cs => max (W c) (top W cs)

theorem below_top (W : ℕ → ℕ) {c : ℕ} {cs : List ℕ} (m : c ∈ cs) :
    W c ≤ top W cs := by
  induction cs with
  | nil => simp at m
  | cons d ds ih =>
    rw [top]
    rcases List.mem_cons.mp m with rfl|u
    · exact le_max_left _ _
    · exact (ih u).trans (le_max_right _ _)

noncomputable def rank (W : ℕ → ℕ) (d : ℕ) : ℕ := by
  classical
  exact if Cut d then max (W d) (top W (calls d) + 1) else W d

variable {W : ℕ → ℕ} {P : ℕ → Prop} {b c d : ℕ}

theorem extends_price (W : ℕ → ℕ) (b : ℕ) : W b ≤ rank W b := by
  rw [rank]; split <;> simp

theorem fixed (W : ℕ → ℕ) (h : ¬Cut b) : rank W b=W b := by rw [rank,if_neg h]

theorem strict (W : ℕ → ℕ) (h : Cut b) (m : c ∈ calls b) :
    rank W c < rank W b := by
  rw [fixed W ((facts h).2 c m).2.1,rank,if_pos h]
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (below_top W m)) (le_max_right _ _)

theorem paid (inv : Inv P) (h : Cut b) (low : Below (rank W) P b) : Q P b := by
  apply buy inv h
  intro c m
  have v := ((facts h).2 c m).1
  exact low c v.1 v.2 (strict W h m)

theorem inactive (W : ℕ → ℕ) (h : Cut b) : ¬Active (rank W) b := by
  rintro ⟨_,_,inv,l,bad⟩
  exact bad (paid inv h l)

def Prior (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) :=
  ∀ c, Valid c → ¬ Cut c → W c < W b → Q P c

theorem below_iff (inv : Inv P) (h : ¬Cut d) :
    Below (rank W) P d ↔ Prior W P d := by
  constructor
  · intro l c v offc lt
    exact l c v.1 v.2 (by rw [fixed W offc,fixed W h]; exact lt)
  · intro l c p q lt
    by_cases on : Cut c
    · apply buy inv on
      intro u m
      obtain ⟨v,offu,_⟩ := (facts on).2 _ m
      have z := (strict W on m).trans lt
      rw [fixed W offu,fixed W h] at z
      exact l u v offu z
    · rw [fixed W on,fixed W h] at lt
      exact l c ⟨p,q⟩ on lt

theorem active_iff :
    Active (rank W) d ↔ ¬Cut d ∧ Valid d ∧ ∃ P, Inv P ∧ Prior W P d ∧ ¬Q P d := by
  constructor
  · intro a
    have h : ¬Cut d := fun u => inactive W u a
    obtain ⟨v,P,inv,l,bad⟩ := a
    exact ⟨h,v,P,inv,(below_iff inv h).mp l,bad⟩
  · rintro ⟨h,v,P,inv,l,bad⟩
    exact ⟨v,P,inv,(below_iff inv h).mpr l,bad⟩

theorem retained (a : Active W d) (h : ¬Cut d) : Active (rank W) d := by
  obtain ⟨v,P,inv,l,bad⟩ := a
  exact active_iff.mpr ⟨h,v,P,inv,fun c u _ => l c u.1 u.2,bad⟩

/-- For each new active address that was inactive before, a strictly cheaper
old active comparison was cut. A failing leaf of that very comparison now
has at least the current price, with all claims in the same predicate. -/
theorem displaced (a : Active (rank W) d) (fresh : ¬Active W d) :
    ∃ P b c, Inv P ∧ Prior W P d ∧ ¬Q P d ∧ Active W b ∧ Cut b ∧
      Below W P b ∧ ¬Q P b ∧ c ∈ calls b ∧ ¬Q P c ∧ W b < W d ∧ W d ≤ W c := by
  classical
  obtain ⟨_,v,P,inv,l,bad⟩ := active_iff.mp a
  have miss : ∃ k, ∃ b, Valid b ∧ W b=k ∧ ¬Q P b := ⟨_,d,v,rfl,bad⟩
  obtain ⟨b,u,eq,f⟩ := Nat.find_spec miss
  have low : Below W P b := by
    intro c cp cq lt
    by_contra e
    exact Nat.find_min miss (lt.trans_eq eq) ⟨c,⟨cp,cq⟩,rfl,e⟩
  have lt : W b<W d := by
    by_contra g
    exact fresh ⟨v,P,inv,fun c cp cq e => low c cp cq (by omega),bad⟩
  have on : Cut b := by
    by_contra no
    exact f (l b u no lt)
  have hit : ∃ c ∈ calls b, ¬Q P c := by
    by_contra! no
    exact f (buy inv on no)
  obtain ⟨c,m,g⟩ := hit
  obtain ⟨cv,offc,_⟩ := (facts on).2 c m
  exact ⟨P,b,c,inv,l,bad,⟨u,P,inv,low,f⟩,on,low,f,m,g,lt,
    le_of_not_gt (fun e => g (l c cv offc e))⟩

#print axioms facts
#print axioms paid
#print axioms active_iff
#print axioms retained
#print axioms displaced
end Row314.Refinement
