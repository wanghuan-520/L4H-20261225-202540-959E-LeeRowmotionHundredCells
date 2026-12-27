import Histogram
import FusedFast

namespace AllDiagrams

open RowMotion

abbrev Bucket := List ℕ × List (List ℕ)

def hist (w : List ℕ) : List ℕ := insSort ((fastAntiRows w).val.map Finset.card)

theorem hist_rows (D : YoungDiagram) : hist D.rowLens = histogram D.rowLens := by
  rw [hist,fastAntiRows_eq,fastAnti_eq]
  simp [histogram,byRows_eq]

def scores (g : Bucket) : List (List ℕ × List (List ℕ)) :=
  g.2.map fun w => (w, fusedScore w)

def bucketCompatible (a b : List ℕ × List (List ℕ)) : Bool :=
  decide (a.2 ≠ b.2) ||
  decide ((byRows a.1).cells = (byRows b.1).cells) ||
  decide ((byRows a.1).cells = (byRows b.1).transpose.cells)

def bucketOK (s : List (List ℕ × List (List ℕ))) : Bool :=
  s.all fun a => s.all (bucketCompatible a)

theorem same_hist_same_bucket (data : List Bucket) (hkeys : (data.map Prod.fst).Nodup)
    {a b : Bucket} (ha : a ∈ data) (hb : b ∈ data) (he : a.1 = b.1) : a = b := by
  induction data with
  | nil => simp at ha
  | cons g data ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hkeys ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · rfl
    · exact False.elim (hkeys.1 (List.mem_map.mpr ⟨_,hb,he.symm⟩))
    · exact False.elim (hkeys.1 (List.mem_map.mpr ⟨_,ha,he⟩))
    · exact ih hkeys.2 ha hb

theorem bucket_sound (n : ℕ) (data : List Bucket)
    (hcover : ∀ w ∈ boundedRows n n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, hist w = g.1)
    (hcheck : ∀ g ∈ data, bucketOK (scores g) = true)
    {D E : YoungDiagram} (hd : D.card ≤ n) (he : E.card ≤ n)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  obtain ⟨a,ha,haD⟩ := hcover D.rowLens (rowLens_mem D hd)
  obtain ⟨b,hb',hbE⟩ := hcover E.rowLens (rowLens_mem E he)
  have hHist := histogram_congr D E hb
  rw [← hist_rows D, ← hist_rows E, hhist a ha _ haD, hhist b hb' _ hbE] at hHist
  have e := same_hist_same_bucket data hkeys ha hb' hHist
  subst b
  have hD : (D.rowLens, fusedScore D.rowLens) ∈ scores a := List.mem_map.mpr ⟨_,haD,rfl⟩
  have hE : (E.rowLens, fusedScore E.rowLens) ∈ scores a := List.mem_map.mpr ⟨_,hbE,rfl⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp (hcheck a ha) _ hD) _ hE
  have eq : fusedScore D.rowLens = fusedScore E.rowLens := by
    rw [fusedScore_eq _ D.rowLens_sorted D.pos_of_mem_rowLens,
      fusedScore_eq _ E.rowLens_sorted E.pos_of_mem_rowLens]
    simp only [score,byRows_eq]
    exact same_signature D E hb
  simp only [bucketCompatible, byRows_eq, eq, ne_self_iff_false, decide_false, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.imp YoungDiagram.ext YoungDiagram.ext

theorem keys_sorted {rows : List Bucket}
    (h : (rows.map Prod.fst).IsChain (· < ·)) : (rows.map Prod.fst).Nodup :=
  h.pairwise.imp (fun e => ne_of_lt e)

end AllDiagrams
