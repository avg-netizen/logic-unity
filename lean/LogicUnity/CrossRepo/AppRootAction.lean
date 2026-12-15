import LogicUnity.CrossRepo.AppRank

/-! Two explicit words implement the root step. One pays for critical-point
spacing, the other retains the first three pins for the next step. -/
namespace LogicUnity.CrossRepo.AppRootAction

open LogicUnity.TrackA LaverFBridge Ordinal

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)

def Short (j : E.A) (c a b : α) : Prop :=
  E.crit j = c ∧ E.act j c = a ∧ E.act j a = b

def Long (j : E.A) (c a b d : α) : Prop :=
  Short E j c a b ∧ E.act j b = d

def Root (j : E.A) (c a b u v : α) : Prop :=
  E.crit j = c ∧ E.act j c = b ∧ E.act j a = u ∧ E.act j b = v

def payWord (gen prev root : E.A) : E.A :=
  E.app (E.app root gen) prev

def keepWord (gen prev root : E.A) : E.A :=
  E.app (E.app root (E.app gen gen)) prev

theorem payWord_spec {gen prev root : E.A} {c a b u v : α}
    (g : Short E gen c a b) (p : Long E prev c a b u)
    (r : Root E root c a b u v) : Long E (payWord E gen prev root) c a u v := by
  obtain ⟨gc,ga,gb⟩ := g
  obtain ⟨⟨pc,pa,pb⟩,pu⟩ := p
  obtain ⟨rc,rb,ru,rv⟩ := r
  let h := E.app root gen
  have ca : c < a := by simpa only [gc,ga] using E.crit_lt gen
  have ab : a < b := by rw [← ga, ← gb]; exact E.act_strictMono gen ca
  have hc : E.crit h = b := by dsimp [h]; rw [E.crit_app,gc,rb]
  have hb : E.act h b = u := by
    rw [← rb]
    change E.act (E.app root gen) (E.act root c) = u
    rw [E.act_app,ga,ru]
  have hu : E.act h u = v := by
    rw [← ru]
    change E.act (E.app root gen) (E.act root a) = v
    rw [E.act_app,gb,rv]
  have fixc : E.act h c = c := E.crit_fix h c (hc ▸ ca.trans ab)
  have fixa : E.act h a = a := E.crit_fix h a (hc ▸ ab)
  change Long E (E.app h prev) c a u v
  refine ⟨⟨by rw [E.crit_app,pc,fixc], ?_, ?_⟩, ?_⟩
  · calc
      E.act (E.app h prev) c = E.act (E.app h prev) (E.act h c) := by rw [fixc]
      _ = a := by rw [E.act_app,pa,fixa]
  · calc
      E.act (E.app h prev) a = E.act (E.app h prev) (E.act h a) := by rw [fixa]
      _ = u := by rw [E.act_app,pb,hb]
  · calc
      E.act (E.app h prev) u = E.act (E.app h prev) (E.act h b) := by rw [hb]
      _ = v := by rw [E.act_app,pu,hu]

theorem keepWord_spec {gen prev root : E.A} {c a b u v : α}
    (g : Short E gen c a b) (p : Long E prev c a b u)
    (r : Root E root c a b u v) : Long E (keepWord E gen prev root) c a b v := by
  obtain ⟨gc,ga,gb⟩ := g
  obtain ⟨⟨pc,pa,pb⟩,pu⟩ := p
  obtain ⟨rc,rb,ru,rv⟩ := r
  let jj := E.app gen gen
  let h := E.app root jj
  have ca : c < a := by simpa only [gc,ga] using E.crit_lt gen
  have ab : a < b := by rw [← ga, ← gb]; exact E.act_strictMono gen ca
  have bu : b < u := by rw [← rb, ← ru]; exact E.act_strictMono root ca
  have jc : E.crit jj = a := by dsimp [jj]; rw [E.crit_app,gc,ga]
  have ja : E.act jj a = b := by
    rw [← ga]
    change E.act (E.app gen gen) (E.act gen c) = b
    rw [E.act_app,ga,gb]
  have hc : E.crit h = u := by dsimp [h]; rw [E.crit_app,jc,ru]
  have hu : E.act h u = v := by
    rw [← ru]
    change E.act (E.app root jj) (E.act root a) = v
    rw [E.act_app,ja,rv]
  have fixc : E.act h c = c := E.crit_fix h c (hc ▸ ca.trans (ab.trans bu))
  have fixa : E.act h a = a := E.crit_fix h a (hc ▸ ab.trans bu)
  have fixb : E.act h b = b := E.crit_fix h b (hc ▸ bu)
  change Long E (E.app h prev) c a b v
  refine ⟨⟨by rw [E.crit_app,pc,fixc], ?_, ?_⟩, ?_⟩
  · calc
      E.act (E.app h prev) c = E.act (E.app h prev) (E.act h c) := by rw [fixc]
      _ = a := by rw [E.act_app,pa,fixa]
  · calc
      E.act (E.app h prev) a = E.act (E.app h prev) (E.act h a) := by rw [fixa]
      _ = b := by rw [E.act_app,pb,fixb]
  · calc
      E.act (E.app h prev) b = E.act (E.app h prev) (E.act h b) := by rw [fixb]
      _ = v := by rw [E.act_app,pu,hu]

def budget : ℕ → ℕ
  | 0 => 2
  | n+1 => budget n * 2^(budget n)

/-- The realization includes exactly the two base rows and the successive
step-two literal roots, and imposes no upstream ordinal spacing axiom. -/
structure RootRun where
  c : α
  a : α
  b : α
  top : ℕ → α
  gen : E.A
  start : E.A
  roots : ℕ → E.A
  gen_ok : Short E gen c a b
  start_ok : Long E start c a b (top 0)
  root_ok : ∀ n, Root E (roots n) c a b (top n) (top (n+1))

variable {E}

def RootRun.word (P : RootRun E) : ℕ → E.A
  | 0 => P.start
  | n+1 => keepWord E P.gen (P.word n) (P.roots n)

theorem RootRun.word_ok (P : RootRun E) :
    ∀ n, Long E (P.word n) P.c P.a P.b (P.top n)
  | 0 => P.start_ok
  | n+1 => keepWord_spec E P.gen_ok (P.word_ok n) (P.root_ok n)

theorem RootRun.lined (P : RootRun E) :
    ∀ n, LinedC E P.c (budget n) P.a (P.top n)
  | 0 => by
    obtain ⟨gc,ga,gb⟩ := P.gen_ok
    have ca : P.c < P.a := by simpa only [gc,ga] using E.crit_lt P.gen
    have one : LinedC E P.c 1 P.a P.b := ⟨P.a, ⟨ca,rfl⟩, P.gen,gc,ga,gb⟩
    obtain ⟨⟨pc,pa,pb⟩,pd⟩ := P.start_ok
    exact lined_aaab E one P.start pc pa pb pd
  | n+1 => by
    have s := payWord_spec E P.gen_ok (P.word_ok n) (P.root_ok n)
    obtain ⟨⟨hc,ha,hb⟩,hd⟩ := s
    exact lined_aaab E (P.lined n) (payWord E P.gen (P.word n) (P.roots n)) hc ha hb hd

theorem lining_left_le {c x y : α} :
    ∀ {m}, LinedC E c m x y → x ≤ y
  | 0, ⟨_,h⟩ => h.le
  | _+1, ⟨z,h,a,_,hac,haz⟩ => by
    have zlt : z < y := by
      have h' := E.act_strictMono a (LinedC.lt E h)
      rwa [hac,haz] at h'
    exact (lining_left_le h).trans zlt.le

/-- All but one of the finite lining witnesses can be taken at or to the
right of the left endpoint. The original count from the critical point
would not by itself bound the gap between two consecutive root tops. -/
theorem criticals_after_left {c x : α} (hc : ∃ b : E.A, E.crit b = c) :
    ∀ {m y}, LinedC E c m x y →
      ∃ l : List α, l.length = 2^m-1 ∧ l.Pairwise (· < ·) ∧
        ∀ v ∈ l, x ≤ v ∧ v < y ∧ ∃ b : E.A, E.crit b = v
  | 0, _, _ => ⟨[], by simp, by simp, by simp⟩
  | m+1, y, ⟨z,h,a,_,hac,haz⟩ => by
    obtain ⟨l,hl,pl,ml⟩ := criticals_after_left hc h
    obtain ⟨r,hr,pr,mr⟩ := lin_crit E hc h
    have xz : x ≤ z := lining_left_le h
    have zy : z < y := by
      have h' := E.act_strictMono a (LinedC.lt E h)
      rwa [hac,haz] at h'
    refine ⟨l ++ r.map (E.act a), ?_, ?_, ?_⟩
    · simp only [List.length_append,List.length_map,hl,hr,pow_succ]
      have := Nat.two_pow_pos m
      omega
    · rw [List.pairwise_append]
      refine ⟨pl, (List.pairwise_map).mpr (pr.imp fun e => E.act_strictMono a e), ?_⟩
      intro u hu v hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      have hr := (E.act_strictMono a).monotone (mr w hw).1
      exact (ml u hu).2.1.trans_le (hac ▸ hr)
    · intro v hv
      rcases List.mem_append.mp hv with h0 | h1
      · obtain ⟨lo,hi,b,hb⟩ := ml v h0
        exact ⟨lo,hi.trans zy,b,hb⟩
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h1
        obtain ⟨lo,hi,b,hb⟩ := mr w hw
        have elo := (E.act_strictMono a).monotone lo
        have ehi := E.act_strictMono a hi
        rw [hac] at elo
        rw [haz] at ehi
        exact ⟨xz.trans elo,ehi,E.app a b,by rw [E.crit_app,hb]⟩

/-- The quantitative requirement is on the local *shell* after the old
cap, not just on the total interval from the initial critical point.
This one-step version does not require an infinite realization. -/
theorem one_root_shell {c a b u v : α} {gen prev root : E.A} {m : ℕ}
    (hg : Short E gen c a b) (hp : Long E prev c a b u)
    (hr : Root E root c a b u v) (hl : LinedC E c m a u) :
    ∃ l : List α, l.length = 2^m-1 ∧ l.Pairwise (· < ·) ∧
      ∀ x ∈ l, u ≤ x ∧ x < v ∧ ∃ e : E.A, E.crit e = x := by
  let w := payWord E gen prev root
  obtain ⟨⟨_,_,hb⟩,hd⟩ := payWord_spec E hg hp hr
  obtain ⟨l,hlen,hpair,hmem⟩ := criticals_after_left ⟨gen,hg.1⟩ hl
  refine ⟨l.map (E.act w), by simp [hlen],
    (List.pairwise_map).mpr (hpair.imp (fun h => E.act_strictMono w h)), ?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1,h2,b,hcr⟩ := hmem y hy
  have lower := (E.act_strictMono w).monotone h1
  have upper := E.act_strictMono w h2
  change E.act w a = u at hb
  change E.act w u = v at hd
  rw [hb] at lower
  rw [hd] at upper
  exact ⟨lower,upper,E.app w b, by rw [E.crit_app,hcr]⟩

theorem RootRun.shell (P : RootRun E) (n : ℕ) :
    ∃ l : List α, l.length = 2^(budget n)-1 ∧ l.Pairwise (· < ·) ∧
      ∀ x ∈ l, P.top n ≤ x ∧ x < P.top (n+1) ∧ ∃ b : E.A, E.crit b = x :=
  one_root_shell P.gen_ok (P.word_ok n) (P.root_ok n) (P.lined n)

/-- The very first root forces three critical points in its own last
edge. In contrast to the known total span, this prohibits a unit gap
at that edge even when earlier pins have already been spread apart. -/
theorem first_root_shell (P : P1Realization E) :
    ∃ l : List α, l.length = 3 ∧ l.Pairwise (· < ·) ∧
      ∀ x ∈ l, P.θ 3 ≤ x ∧ x < P.θ 4 ∧ ∃ b : E.A, E.crit b = x := by
  have ca : P.θ 0 < P.θ 1 := by rw [← P.r1.2.1, ← P.r1.1]; exact E.crit_lt _
  have one : LinedC E (P.θ 0) 1 (P.θ 1) (P.θ 2) :=
    ⟨P.θ 1, ⟨ca,rfl⟩, P.j₁,P.r1.1,P.r1.2.1,P.r1.2.2⟩
  obtain ⟨pc,pa,pb,pd⟩ := P.r2
  have two := lined_aaab E one P.j₂ pc pa pb pd
  exact one_root_shell P.r1 ⟨⟨pc,pa,pb⟩,pd⟩ P.r3 two

/-- A sorted list lying in an ordinal interval pays one ordinal place
per entry. This turns the critical witnesses into a chart-gap inequality. -/
theorem ordinal_list_spacing :
    ∀ (l : List Ordinal.{0}) (a b : Ordinal.{0}),
      l.Pairwise (· < ·) → (∀ x ∈ l, a ≤ x ∧ x < b) → a ≤ b →
      a + (l.length : Ordinal.{0}) ≤ b
  | [],a,b,_,_,h => by simpa using h
  | x::l,a,b,p,h,_ => by
    obtain ⟨hx,p'⟩ := List.pairwise_cons.mp p
    have xa := (h x (by simp)).1
    have xb := (h x (by simp)).2
    have ext := ordinal_list_spacing l (x+1) b p'
      (fun y hy => ⟨Order.add_one_le_of_lt (hx y hy), (h y (by simp [hy])).2⟩)
      (Order.add_one_le_of_lt xb)
    have ha : a+1 ≤ x+1 := by
      rcases xa.lt_or_eq with lt | eq
      · exact (Order.add_one_le_of_lt lt).trans (le_self_add)
      · rw [eq]
    have e : a + (1 + (l.length : Ordinal.{0})) ≤ b :=
      (by rw [← add_assoc]; exact add_le_add_left ha _ : _ ≤ _).trans ext
    have hcomm :
        (1 : Ordinal.{0}) + (l.length : Ordinal.{0}) =
          (l.length : Ordinal.{0}) + 1 := by exact_mod_cast Nat.add_comm 1 l.length
    rw [hcomm] at e
    simpa only [List.length_cons,Nat.cast_succ] using e

theorem first_root_ordinal_gap {E : EmbeddingAlgebra Ordinal.{0}}
    (P : P1Realization E) : P.θ 3 + 3 ≤ P.θ 4 := by
  obtain ⟨l,hlen,hp,hm⟩ := first_root_shell P
  have htop : P.θ 3 ≤ P.θ 4 := (AppRank.p1_theta_strictMono P).2.2.2.le
  simpa [hlen] using ordinal_list_spacing l _ _ hp
    (fun _ hx => ⟨(hm _ hx).1,(hm _ hx).2.1⟩) htop

theorem RootRun.ordinal_gap {E : EmbeddingAlgebra Ordinal.{0}} (P : RootRun E) (n : ℕ) :
    P.top n + ((2^(budget n)-1 : ℕ) : Ordinal.{0}) ≤ P.top (n+1) := by
  obtain ⟨l,hlen,hp,hm⟩ := P.shell n
  have htop : P.top n < P.top (n+1) := by
    obtain ⟨_,_,h1,h2⟩ := P.root_ok n
    obtain ⟨gc,ga,gb⟩ := P.gen_ok
    have ca : P.c < P.a := by simpa only [gc,ga] using E.crit_lt P.gen
    have ab : P.a < P.b := by rw [← ga,← gb]; exact E.act_strictMono P.gen ca
    have hh := E.act_strictMono (P.roots n) ab
    rwa [h1,h2] at hh
  simpa only [hlen] using ordinal_list_spacing l _ _ hp (fun _ hx => ⟨(hm _ hx).1,(hm _ hx).2.1⟩) htop.le

theorem budget_lower : ∀ n, n+2 ≤ budget n
  | 0 => le_rfl
  | n+1 => by
    have h := budget_lower n
    have p : 2 ≤ 2^budget n := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ budget n by omega)
    have q := Nat.mul_le_mul_left (budget n) p
    rw [budget]
    omega

/-- No realization can have a uniform finite cap on its adjacent
ordinal gaps, even though the raw charts can all have unit gaps. -/
theorem RootRun.no_bounded_gaps {E : EmbeddingAlgebra Ordinal.{0}} (P : RootRun E) (B : ℕ) :
    ¬ ∀ n, P.top (n+1) ≤ P.top n + (B : Ordinal.{0}) := by
  intro h
  have g := (P.ordinal_gap B).trans (h B)
  have hle : ((2^(budget B)-1 : ℕ) : Ordinal.{0}) ≤ (B : Ordinal.{0}) :=
    (add_le_add_iff_left _).mp g
  have h' : 2^(budget B)-1 ≤ B := by exact_mod_cast hle
  have hB := budget_lower B
  have hp := Nat.lt_two_pow_self (n := budget B)
  omega

end LogicUnity.CrossRepo.AppRootAction

#print axioms LogicUnity.CrossRepo.AppRootAction.payWord_spec
#print axioms LogicUnity.CrossRepo.AppRootAction.keepWord_spec
#print axioms LogicUnity.CrossRepo.AppRootAction.RootRun.lined
#print axioms LogicUnity.CrossRepo.AppRootAction.criticals_after_left
#print axioms LogicUnity.CrossRepo.AppRootAction.RootRun.shell

#print axioms LogicUnity.CrossRepo.AppRootAction.RootRun.ordinal_gap
#print axioms LogicUnity.CrossRepo.AppRootAction.RootRun.no_bounded_gaps

#print axioms LogicUnity.CrossRepo.AppRootAction.first_root_ordinal_gap
