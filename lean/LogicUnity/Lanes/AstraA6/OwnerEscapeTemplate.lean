import LogicUnity.Lanes.AstraA6.OwnerEscapeRoll

/-! Finite templates for the heterogeneous width words in an escaped
BO suffix. An optional relative pivot distinguishes a six-row from
a five-row. The alphabet preserves the earlier window choices. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6.BlockAmplification

abbrev EscapeTemplate := List (Option ℕ)

def templateRow (h v w i : ℕ) : Option ℕ → Row × ℕ
  | none=>escapeRollFive h v w (w+i)
  | some p=>([h,v,w,w+p,w+i,w+i+1],3)

def templateRows (h v w : ℕ) : ℕ → EscapeTemplate → Pat
  | _,[]=>[]
  | i,t::ts=>templateRow h v w i t::templateRows h v w (i+1) ts

def templateBlock (h v w : ℕ) (t : EscapeTemplate) : Pat :=
  ([h,v,w,w+1],1)::templateRows h v w 1 t

def TemplateFits : ℕ → EscapeTemplate → Prop
  | _,[]=>True
  | i,none::ts=>TemplateFits (i+1) ts
  | i, some p :: ts => (0 < p) ∧ (p < i) ∧ TemplateFits (i + 1) ts

@[simp] theorem templateRows_length (h v w i : ℕ) (t : EscapeTemplate) :
    (templateRows h v w i t).length=t.length := by
  induction t generalizing i with
  | nil=>rfl
  | cons t ts ih=>simp [templateRows,ih]

@[simp] theorem templateBlock_length (h v w : ℕ) (t : EscapeTemplate) :
    (templateBlock h v w t).length=t.length+1 := by simp [templateBlock]

theorem templateRows_append (h v w : ℕ) (t u : EscapeTemplate) (i : ℕ) :
    templateRows h v w i (t++u)=templateRows h v w i t++templateRows h v w (i+t.length) u := by
  induction t generalizing i with
  | nil=>simp [templateRows]
  | cons x xs ih=>
    simp only [List.cons_append,templateRows,ih,List.length_cons]
    rw [show i+1+xs.length=i+(xs.length+1) by omega]

theorem templateRows_bound {h v w i : ℕ} (hv : h<v) (vw : v≤w) {t : EscapeTemplate}
    (fit : TemplateFits i t) {r : Row × ℕ} (hr : r∈templateRows h v w i t) :
    ∀ x∈r.1, x≤h ∨ (v≤x ∧ x≤w+i+t.length) := by
  induction t generalizing i with
  | nil=>simp [templateRows] at hr
  | cons x xs ih=>
    rw [templateRows,List.mem_cons] at hr
    cases x with
    | none=>
      rcases hr with rfl|rest
      · intro x hx
        simp only [templateRow,escapeRollFive,List.mem_cons,List.not_mem_nil,or_false] at hx
        simp only [List.length_cons]
        omega
      · have D := ih (show TemplateFits (i+1) xs from fit) rest
        simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using D
    | some p=>
      obtain ⟨_,pi,pfit⟩ := fit
      rcases hr with rfl|rest
      · intro x hx
        simp only [templateRow,List.mem_cons,List.not_mem_nil,or_false] at hx
        simp only [List.length_cons]
        omega
      · have D := ih pfit rest
        simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using D

theorem templateBlock_bound {h v w : ℕ} (hv : h<v) (vw : v≤w) {t : EscapeTemplate}
    (fit : TemplateFits 1 t) :
    EscapeAdmissible h v (w+(templateBlock h v w t).length) (templateBlock h v w t) := by
  intro r hr x hx
  rw [templateBlock,List.mem_cons] at hr
  simp only [templateBlock_length]
  rcases hr with rfl|rest
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · have D := templateRows_bound hv vw fit rest x hx
    omega

private theorem escapeRollAddress_sum {h v W j w i : ℕ} (hv : h<v) (vw : v≤w) :
    escapeRollAddress h v W j (w+i)=j+w-v+i := by
  simp [escapeRollAddress,show ¬w+i<h by omega,show w+i≠h by omega]
  omega

/-- The rolling copy leaves the full template unchanged, including
a heterogeneous mix of preceding window widths. -/
theorem templateBlock_escapeRoll {h v w W j : ℕ} (hv : h<v) (vw : v≤w) (t : EscapeTemplate) :
    (templateBlock h v w t).map (escapeRollRow h v W j)=templateBlock W j (j+w-v) t := by
  have V : escapeRollAddress h v W j v=j := by
    simp [escapeRollAddress,show ¬v<h by omega,show v≠h by omega]
  have H : escapeRollAddress h v W j h=W := by simp [escapeRollAddress]
  have B (i : ℕ) : escapeRollAddress h v W j (w+i)=j+w-v+i := escapeRollAddress_sum hv vw
  have row (i : ℕ) (x : Option ℕ) :
      escapeRollRow h v W j (templateRow h v w i x)=templateRow W j (j+w-v) i x := by
    cases x <;>
      simp only [escapeRollRow,templateRow,escapeRollFive,List.map_cons,List.map_nil,H,V,
        show escapeRollAddress h v W j w=j+w-v by simpa only [Nat.add_zero] using B 0,
        Nat.add_assoc,B]
  have rows (i : ℕ) : (templateRows h v w i t).map (escapeRollRow h v W j)=
      templateRows W j (j+w-v) i t := by
    induction t generalizing i with
    | nil=>rfl
    | cons x xs ih=>simp only [templateRows,List.map_cons,row,ih]
  simp only [templateBlock,List.map_cons,escapeRollRow,H,V,
    show escapeRollAddress h v W j w=j+w-v by simpa only [Nat.add_zero] using B 0,
    B,rows,List.map_nil]

private theorem templateRows_suitable {h v w i : ℕ} {t : EscapeTemplate} {r : Row × ℕ}
    (hr : r∈templateRows h v w i t) (hs : suitable r.1=true) :
    ∃ j, r=escapeRollFive h v w j := by
  induction t generalizing i with
  | nil=>simp [templateRows] at hr
  | cons x xs ih=>
    rw [templateRows,List.mem_cons] at hr
    rcases hr with rfl|hr
    · cases x
      · exact ⟨w+i,rfl⟩
      · simp [templateRow,suitable] at hs
    · exact ih hr

/-- Every suitable row added by this full owner block is already
settled by its own anchor, independent of the following suffix. -/
theorem templateBlock_stable {U : Pat} {h v w : ℕ} (hu : U.length+1=w)
    (vw : v<w) (st : Stable U) (t : EscapeTemplate) :
    Stable (U++templateBlock h v w t) := by
  intro tail r hr hs
  rcases List.mem_append.mp hr with old|newR
  · simpa only [List.append_assoc] using st (templateBlock h v w t++tail) r old hs
  · rw [templateBlock,List.mem_cons] at newR
    rcases newR with rfl|newR
    · simp [suitable] at hs
    · obtain ⟨j,rfl⟩ := templateRows_suitable newR hs
      change Triv (U++templateBlock h v w t++tail) ([h,v,w,j,j+1],2)
      apply triv_T _ vw
      have idx : w-1=U.length := by omega
      rw [List.append_assoc,idx,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
      rfl

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.templateBlock_escapeRoll

#print axioms LogicUnity.Lanes.AstraA6.templateBlock_stable
