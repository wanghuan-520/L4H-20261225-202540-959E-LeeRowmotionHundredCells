import Target
import Lean.Elab.Tactic.Omega

namespace AllDiagrams

/-- Decreasing lists of positive row lengths with sum at most n and largest entry at most k. -/
def boundedRows : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | k, n+1 => [] :: (List.range (min k (n+1))).attach.flatMap (fun a =>
    (boundedRows (a.val+1) (n+1-(a.val+1))).map ((a.val+1) :: ·))
termination_by _ n => n
decreasing_by omega

def admissible (k n : ℕ) (w : List ℕ) : Prop :=
  w.SortedGE ∧ (∀ x ∈ w, 0 < x ∧ x ≤ k) ∧ w.sum ≤ n

theorem boundedRows_spec (k n : ℕ) (w : List ℕ) :
    w ∈ boundedRows k n ↔ admissible k n w := by
  induction n using Nat.strong_induction_on generalizing k w with
  | h n ih =>
    cases n with
    | zero =>
      rw [boundedRows]
      cases w with
      | nil => simp [admissible, List.sortedGE_iff_pairwise]
      | cons a w =>
        simp only [List.mem_singleton, List.cons_ne_nil, false_iff]
        rintro ⟨_,hpos,hs⟩
        have := hpos a (by simp)
        simp only [List.sum_cons] at hs
        omega
    | succ n =>
      rw [boundedRows]
      cases w with
      | nil => simp [admissible, List.sortedGE_iff_pairwise]
      | cons a w =>
        simp only [List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
          List.mem_attach, true_and, List.mem_map, List.cons.injEq]
        constructor
        · rintro ⟨⟨a',ha'⟩,w',hw',eq,eq'⟩
          change a'+1 = a at eq
          change w' = w at eq'
          subst a w'
          have ha'bound := List.mem_range.mp ha'
          have ha'k : a'+1 ≤ k := by omega
          have hh := (ih (n+1-(a'+1)) (by omega) (a'+1) w).mp hw'
          obtain ⟨hws,hwp,hwt⟩ := hh
          refine ⟨List.sortedGE_cons.mpr ⟨fun x hx => (hwp x hx).2,hws⟩, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl|hx
            · omega
            · exact ⟨(hwp x hx).1, (hwp x hx).2.trans ha'k⟩
          · simp only [List.sum_cons]
            omega
        · rintro ⟨hws,hwp,hwt⟩
          have ha := hwp a (List.mem_cons_self)
          simp only [List.sum_cons] at hwt
          obtain ⟨a',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
          refine ⟨⟨a',List.mem_range.mpr (by omega)⟩,w,?_,rfl,rfl⟩
          apply (ih (n+1-(a'+1)) (by omega) (a'+1) w).mpr
          obtain ⟨hle,hs⟩ := List.sortedGE_cons.mp hws
          refine ⟨hs, fun x hx => ⟨(hwp x (List.mem_cons_of_mem _ hx)).1,hle x hx⟩, by omega⟩

private theorem le_sum_of_mem {x : ℕ} {w : List ℕ} (h : x ∈ w) : x ≤ w.sum := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h
      omega

theorem rowLens_mem {n : ℕ} (D : YoungDiagram) (h : D.card ≤ n) :
    D.rowLens ∈ boundedRows n n := by
  rw [boundedRows_spec]
  have hs := D.sum_rowLens_eq_card
  refine ⟨D.rowLens_sorted, fun x hx => ⟨D.pos_of_mem_rowLens x hx,?_⟩, hs.trans_le h⟩
  exact (le_sum_of_mem hx).trans (hs.trans_le h)

def rowShape (n : ℕ) (p : {w // w ∈ boundedRows n n}) : YoungDiagram :=
  YoungDiagram.ofRowLens p.val ((boundedRows_spec n n p.val).mp p.property).1

theorem rowShape_covers {n : ℕ} (D : YoungDiagram) (h : D.card ≤ n) :
    rowShape n ⟨D.rowLens,rowLens_mem D h⟩ = D :=
  YoungDiagram.ofRowLens_to_rowLens_eq_self

theorem rowShape_rows (n : ℕ) (p : {w // w ∈ boundedRows n n}) :
    (rowShape n p).rowLens = p.val :=
  YoungDiagram.rowLens_ofRowLens_eq_self
    (fun x hx => (((boundedRows_spec n n p.val).mp p.property).2.1 x hx).1)

def diagrams (n : ℕ) : List YoungDiagram :=
  (boundedRows n n).attach.map (rowShape n)

theorem mem_diagrams {n : ℕ} (D : YoungDiagram) (h : D.card ≤ n) : D ∈ diagrams n :=
  List.mem_map.mpr ⟨⟨D.rowLens,rowLens_mem D h⟩,by simp,rowShape_covers D h⟩

theorem six : (diagrams 6).length = 30 := by decide +kernel

theorem ten : (diagrams 10).length = 139 := by decide +kernel

end AllDiagrams
#print axioms AllDiagrams.mem_diagrams
