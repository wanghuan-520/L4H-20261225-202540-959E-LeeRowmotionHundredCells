import BucketGen
import EmptyOrbit

namespace AllDiagrams
open RowMotion

theorem bucket_by_key (n : ℕ) (data : List Bucket)
    (key : List ℕ → List ℕ)
    (hkey : ∀ D E : YoungDiagram, leeBag D = leeBag E → key D.rowLens = key E.rowLens)
    (hcover : ∀ w ∈ boundedRows n n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, key w = g.1)
    (hcheck : ∀ g ∈ data, bucketOK (scores g) = true)
    {D E : YoungDiagram} (hd : D.card ≤ n) (he : E.card ≤ n)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  obtain ⟨a,ha,haD⟩ := hcover D.rowLens (rowLens_mem D hd)
  obtain ⟨b,hb',hbE⟩ := hcover E.rowLens (rowLens_mem E he)
  have hHist := hkey D E hb
  rw [hhist a ha _ haD, hhist b hb' _ hbE] at hHist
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

def augmented (w : List ℕ) : List ℕ := emptyRows w :: hist w

theorem augmented_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    augmented D.rowLens = augmented E.rowLens := by
  rw [augmented, augmented, emptyRows_invariant h,hist_rows,hist_rows,histogram_congr D E h]

theorem augmented_data {d : List Bucket}
    (h : d.all (fun g => g.2.all (fun w => decide (augmented w = g.1))) = true) :
    ∀ g ∈ d, ∀ w ∈ g.2, augmented w = g.1 := by
  intro g hg w hw
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) w hw)

end AllDiagrams
