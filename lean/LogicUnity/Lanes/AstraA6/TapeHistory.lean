import LogicUnity.Lanes.AstraA6.SideTape
import LogicUnity.Lanes.AstraA6.OlderPairReturnsNonempty

/-! The tape of a bare exit records its initial stem run and every
outer replacement, including the exact multiplicity of each copy. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification FossilPacketMode
open Ordinal
open scoped Ordinal

variable {d n : ℕ}

private theorem archive_copies_pos (j : ℕ) : 0 < (2:ℕ)^(j+1)-1 := by
  rw [pow_succ]
  have := Nat.two_pow_pos j
  omega

/-- A complete stem run records the positive counts in descending
order. Each count is copied a positive Mersenne number of times. -/
inductive ArchiveStemRun (w : List ℕ) : ℕ → List ArchiveMark → Prop
  | stop : ArchiveStemRun w 0 []
  | step (k j : ℕ) {ys : List ArchiveMark} (rest : ArchiveStemRun w k ys) :
      ArchiveStemRun w (k+1) (List.replicate (2^(j+1)-1) ⟨w,k+1⟩ ++ ys)

/-- At a zero block the tail becomes empty and the stem count is
Mersenne. At a positive block the new tail is nonempty and smaller. -/
inductive ArchiveOuterChoice : ℕ → List ℕ → ℕ → Prop
  | zero (i : ℕ) : ArchiveOuterChoice 0 [] (2^(i+1)-1)
  | succ (r : ℕ) {tail : List ℕ} {k : ℕ}
      (small : ∀ i ∈ tail, i ≤ r) (ne : tail ≠ []) (pos : 0 < k) :
      ArchiveOuterChoice (r+1) tail k

/-- Each outer step stores copies of the whole current word, then
records a positive stem run for the new word. -/
inductive ArchiveOuterRun : List ℕ → List ArchiveMark → Prop
  | stop : ArchiveOuterRun [] []
  | step (p : List ℕ) (r j : ℕ) {tail : List ℕ} {k : ℕ} {ss ts : List ArchiveMark}
      (choice : ArchiveOuterChoice r tail k) (stems : ArchiveStemRun (p++tail) k ss)
      (rest : ArchiveOuterRun (p++tail) ts) :
      ArchiveOuterRun (p++[r]) (List.replicate (2^(j+1)-1) ⟨p++[r],0⟩ ++ ss ++ ts)

private theorem ArchiveOuterChoice.of_branches {s : EscapeSite d n} {r k : ℕ}
    {w : List ℕ} {p : Pat} (h : s.outerBranches r w k p) : ArchiveOuterChoice r w k := by
  cases r with
  | zero =>
    obtain ⟨rfl,i,rfl,_⟩ := h
    exact .zero i
  | succ r =>
    exact .succ r h.1 (s.pairLinkReturns_word_nonempty (h.2.2 ▸ h.2.1))
      (EscapeSite.outerBranches_stems_pos h)

private theorem stemLeaves_history (g : ArchiveFrame) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) (w : List ℕ) {k : ℕ} {t : EscapeSite d n}
    (xs : List ArchiveMark)
    (h : t ∈ ((g.cap (g.archiveTape u xs)).walkPairWord w).olderStemLeaves k) :
    ∃ ys, ArchiveStemRun w k ys ∧
      t = (g.cap (g.archiveTape u (xs++ys))).walkPairWord w := by
  induction k generalizing xs with
  | zero =>
    refine ⟨[],.stop,?_⟩
    rw [List.append_nil]
    exact h
  | succ k ih =>
    obtain ⟨j,z,⟨_,q,e,mv⟩,leaf⟩ := h
    let ms := List.replicate (2^(j+1)-1) (ArchiveMark.mk w (k+1))
    have copy := (g.archiveTape_pushStem u xs B w k j).1
    change _ = some (((g.cap (g.archiveTape u (xs++ms))).walkPairWord w).olderStemCut k) at copy
    rw [e,Option.bind_some,mv] at copy
    rw [EscapeSite.olderStemCut_injective k (Option.some.inj copy)] at leaf
    obtain ⟨ys,hist,eq⟩ := ih (xs++ms) leaf
    exact ⟨ms++ys,.step k j hist,by simpa only [List.append_assoc] using eq⟩

private theorem bareReach_history (g : ArchiveFrame) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) {a z : EscapeSite d n} {w : List ℕ}
    (R : MixedBareReach a w z) (xs : List ArchiveMark) (eq : a = g.cap (g.archiveTape u xs)) :
    ∃ ys, ArchiveOuterRun w ys ∧ z = g.cap (g.archiveTape u (xs++ys)) := by
  induction R generalizing xs with
  | stop h => exact ⟨[],h ▸ ArchiveOuterRun.stop,by simpa using eq⟩
  | @step a w x next z h rest ih =>
    rcases List.eq_nil_or_concat' w with rfl | ⟨p,r,rfl⟩
    · exact False.elim h
    · obtain ⟨j,v,q,tail,k,_,_,_,e,mv,branch,rfl,leaf⟩ := (a.mixedNext_snoc x p next r).mp h
      let ms := List.replicate (2^(j+1)-1) (ArchiveMark.mk (p++[r]) 0)
      have copy := (g.archiveTape_pushOuter u xs B p r j).1
      change _ = some (((g.cap (g.archiveTape u (xs++ms))).walkPairWord p).outerPost r) at copy
      rw [eq] at e
      rw [e,Option.bind_some,mv] at copy
      have ve := EscapeSite.walkPairWord_injective p (EscapeSite.outerPost_injective r (Option.some.inj copy))
      rw [ve] at leaf
      obtain ⟨ss,stems,xe⟩ := stemLeaves_history g u B (p++tail) (xs++ms) leaf
      obtain ⟨ts,outer,ze⟩ := ih ((xs++ms)++ss) (EscapeSite.walkPairWord_injective _ xe)
      exact ⟨ms++ss++ts,.step p r j (ArchiveOuterChoice.of_branches branch) stems outer,
        by simpa only [List.append_assoc] using ze⟩

/-- Recover the complete marked history at the original caller of a
bare exit, beginning at its nonempty pair-return word. -/
theorem ArchiveFrame.bareExit_history (g : ArchiveFrame) (u : EscapeSite d n) (B : EntriesBounded u.pre)
    {z : EscapeSite d n} (h : (g.cap u).BareExit z) :
    ∃ (w : List ℕ) (k : ℕ) (ss ts : List ArchiveMark),
      w ≠ [] ∧ 0 < k ∧ ArchiveStemRun w k ss ∧ ArchiveOuterRun w ts ∧
      z = g.cap (g.archiveTape u (ss++ts)) := by
  obtain ⟨_,w,k,mem,y,hy,v,_,eq,path⟩ := h
  obtain ⟨ss,stems,e⟩ := stemLeaves_history g u B w [] hy
  rw [List.nil_append] at e
  obtain ⟨ts,outer,ze⟩ := bareReach_history g u B path ss
    (EscapeSite.walkPairWord_injective w (eq.symm.trans e))
  exact ⟨w,k,ss,ts,(g.cap u).pairLinkReturns_word_nonempty mem,
    (g.cap u).pairLinkReturns_olderStemCut_pos mem,stems,outer,ze⟩

theorem bareExit_history (g : FossilPacketMode) (u : EscapeSite d n) (B : EntriesBounded u.pre)
    {z : EscapeSite d n} (h : (g.cap u).BareExit z) :
    ∃ (w : List ℕ) (k : ℕ) (ss ts : List ArchiveMark),
      w ≠ [] ∧ 0 < k ∧ ArchiveStemRun w k ss ∧ ArchiveOuterRun w ts ∧
      z = g.cap (g.archiveTape u (ss++ts)) :=
  g.frame.bareExit_history u B h

private theorem ArchiveStemRun.first {w : List ℕ} {k : ℕ} {xs : List ArchiveMark}
    (h : ArchiveStemRun w k xs) (pos : 0 < k) :
    ∃ ys, xs = ArchiveMark.mk w k :: ys := by
  cases h with
  | stop => exact False.elim (by omega)
  | step k j rest =>
    obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (archive_copies_pos j).ne'
    exact ⟨_,by rw [hq,List.replicate_succ,List.cons_append]⟩

private theorem ArchiveStemRun.marks {w : List ℕ} {k : ℕ} {xs : List ArchiveMark}
    (h : ArchiveStemRun w k xs) : ∀ m ∈ xs, m.word = w ∧ 0 < m.stems := by
  induction h with
  | stop => simp
  | step k j _ ih =>
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
      exact ⟨rfl,Nat.succ_pos _⟩
    · exact ih m hm

private theorem ArchiveStemRun.last {w : List ℕ} {k : ℕ} {xs : List ArchiveMark}
    (h : ArchiveStemRun w k xs) (pos : 0 < k) :
    ∃ ys, xs = ys ++ [⟨w,1⟩] := by
  induction h with
  | stop => exact False.elim (by omega)
  | step k j rest ih =>
    by_cases hp : 0 < k
    · obtain ⟨ys,rfl⟩ := ih hp
      exact ⟨_,List.append_assoc _ _ _ |>.symm⟩
    · obtain rfl : k = 0 := by omega
      cases rest
      obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (archive_copies_pos j).ne'
      exact ⟨_,by rw [hq,List.replicate_succ',List.append_nil]⟩

private theorem ArchiveOuterRun.proper {w : List ℕ} {xs : List ArchiveMark}
    (h : ArchiveOuterRun w xs) : ∀ m ∈ xs, m.Proper := by
  induction h with
  | stop => simp
  | step p r j _ stems _ ih =>
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
        exact Or.inl (by simp)
      · exact Or.inr (stems.marks m hm).2
    · exact ih m hm

/-- The final outer batch copies `[0]`. Only a positive empty-word
stem run follows it, with a Mersenne initial stem count. -/
theorem ArchiveOuterRun.final_zero {w : List ℕ} {xs : List ArchiveMark}
    (h : ArchiveOuterRun w xs) (ne : w ≠ []) :
    ∃ (before after : List ArchiveMark) (j i : ℕ),
      xs = before ++ List.replicate (2^(j+1)-1) ⟨[0],0⟩ ++ after ∧
      ArchiveStemRun [] (2^(i+1)-1) after := by
  have split : (w=[] ∧ xs=[]) ∨
      ∃ (before after : List ArchiveMark) (j i : ℕ),
        xs = before ++ List.replicate (2^(j+1)-1) ⟨[0],0⟩ ++ after ∧
        ArchiveStemRun [] (2^(i+1)-1) after := by
    clear ne
    induction h with
    | stop => exact Or.inl ⟨rfl,rfl⟩
    | @step p r j tail k ss ts choice stems _ ih =>
      apply Or.inr
      rcases ih with ⟨nil,rfl⟩ | ⟨before,after,j',i,eq,hist⟩
      · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp nil
        cases choice with
        | zero i => exact ⟨[],ss,j,i,by simp,stems⟩
        | succ _ _ ne _ => exact (ne rfl).elim
      · refine ⟨List.replicate (2^(j+1)-1) ⟨p++[r],0⟩ ++ ss ++ before,after,j',i,?_,hist⟩
        rw [eq]
        simp only [List.append_assoc]
  exact split.resolve_left (fun H => ne H.1)

/-- The pre-unit tape has an initial nonempty-word stem and a last
outer mark `[0]`. Every packet between that last outer mark and the
terminal unit has the empty word and a positive stem count. -/
theorem ArchiveFrame.bareExit_unit_history (g : ArchiveFrame) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) {z : EscapeSite d n} (h : (g.cap u).BareExit z) :
    ∃ (xs : List ArchiveMark),
      (∀ m ∈ xs ++ [⟨[],1⟩], m.Proper) ∧
      (∃ (w : List ℕ) (k : ℕ) (before after : List ArchiveMark),
        w ≠ [] ∧ 0 < k ∧ xs = (⟨w,k⟩ :: before) ++ ⟨[0],0⟩ :: after ∧
        (∀ m ∈ after, m.word = [] ∧ 0 < m.stems)) ∧
      z = g.cap (g.archiveTape u (xs ++ [⟨[],1⟩])) := by
  obtain ⟨w,k,ss,ts,ne,pos,stems,outer,ze⟩ := ArchiveFrame.bareExit_history g u B h
  obtain ⟨s,ds⟩ := stems.first pos
  obtain ⟨p,a,j,i,dt,run⟩ := outer.final_zero ne
  obtain ⟨t,da⟩ := run.last (archive_copies_pos i)
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (archive_copies_pos j).ne'
  have df : ss++ts = ((⟨w,k⟩ :: (s++p++List.replicate q ⟨[0],0⟩)) ++ ⟨[0],0⟩ :: t) ++ [⟨[],1⟩] := by
    rw [ds,dt,da,hq,List.replicate_succ']
    simp only [List.cons_append,List.nil_append,List.append_assoc]
  refine ⟨_,?_,⟨w,k,_,t,ne,pos,rfl,?_⟩,df ▸ ze⟩
  · rw [←df]
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inr (stems.marks m hm).2
    · exact outer.proper m hm
  · intro m hm
    exact run.marks m (da ▸ List.mem_append_left _ hm)

theorem bareExit_unit_history (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) {z : EscapeSite d n} (h : (g.cap u).BareExit z) :
    ∃ (xs : List ArchiveMark),
      (∀ m ∈ xs ++ [⟨[],1⟩], m.Proper) ∧
      (∃ (w : List ℕ) (k : ℕ) (before after : List ArchiveMark),
        w ≠ [] ∧ 0 < k ∧ xs = (⟨w,k⟩ :: before) ++ ⟨[0],0⟩ :: after ∧
        (∀ m ∈ after, m.word = [] ∧ 0 < m.stems)) ∧
      z = g.cap (g.archiveTape u (xs ++ [⟨[],1⟩])) :=
  g.frame.bareExit_unit_history u B h

private theorem unit_score_lt_word (w : List ℕ) (k : ℕ) (ne : w ≠ []) :
    archiveStateScore [⟨[],1⟩] ⟨[],0⟩ < (ArchiveMark.mk w k).storedWeight := by
  have words : pairWordMeasure [] < pairWordMeasure w := by
    cases w with
    | nil => exact (ne rfl).elim
    | cons r w => exact (opow_pos _ omega0_pos).trans_le le_self_add
  have low : (ArchiveMark.mk [] 1).activeWeight ≤ (ArchiveMark.mk w k).storedWeight :=
    ArchiveMark.active_le_stored (ArchiveMark.priority_word words)
  apply lt_of_lt_of_le _ low
  simp only [archiveStateScore,archiveScore,add_zero,ArchiveMark.activeWeight,ArchiveMark.storedWeight,
    ArchiveMark.priority,pairWordMeasure,mul_zero,zero_add,Nat.cast_one,Nat.cast_zero,opow_one]
  have a : (ω:Ordinal.{0}) < ω^(1+1 : Ordinal.{0}) := by
    simpa only [opow_one] using (isNormal_opow one_lt_omega0).strictMono
      (lt_add_of_pos_right (1 : Ordinal.{0}) zero_lt_one)
  exact (isPrincipal_add_omega0_opow _) a a

/-- Popping a unit decreases the local index. A fresh bare exit
above the remaining tape grows the measure past the original index
by storing a nonempty-word packet before its replacement unit. -/
theorem bareExit_regeneration (g : FossilPacketMode) (u : EscapeSite d n)
    (B : EntriesBounded u.pre) (xs : List ArchiveMark) {z : EscapeSite d n}
    (h : (g.cap (g.archiveTape u xs)).BareExit z) :
    ∃ ys : List ArchiveMark,
      (∀ m ∈ ys ++ [⟨[],1⟩], m.Proper) ∧
      z = g.cap (g.archiveTape u (xs ++ (ys ++ [⟨[],1⟩]))) ∧
      (MixedArchiveIndex.mk (xs++[⟨[],1⟩]) ⟨[],0⟩).measure <
        (MixedArchiveIndex.mk (xs++(ys++[⟨[],1⟩])) ⟨[],0⟩).measure := by
  obtain ⟨ys,proper,⟨w,k,before,after,ne,_,eq,_⟩,ze⟩ :=
    bareExit_unit_history g (g.archiveTape u xs) (g.archiveTape_bound u xs B) h
  refine ⟨ys,proper,by rw [g.archiveTape_append]; exact ze,?_⟩
  simp only [MixedArchiveIndex.measure,archiveStateScore,archiveScore_append,add_assoc]
  apply (isNormal_add_right _).strictMono
  rw [eq,List.cons_append,archiveScore]
  exact (unit_score_lt_word w k ne).trans_le (le_self_add.trans le_self_add)

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.bareExit_history
#print axioms LogicUnity.Lanes.AstraA6.ArchiveOuterRun.final_zero
#print axioms LogicUnity.Lanes.AstraA6.bareExit_unit_history
#print axioms LogicUnity.Lanes.AstraA6.bareExit_regeneration
