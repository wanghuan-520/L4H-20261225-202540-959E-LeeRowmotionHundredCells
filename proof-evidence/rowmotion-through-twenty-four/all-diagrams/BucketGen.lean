import BucketCheck

namespace AllDiagrams

def preflight (g : Bucket) : Bool :=
  g.2.all fun x => g.2.all fun y =>
    decide ((RowMotion.byRows x).cells = (RowMotion.byRows y).cells) ||
    decide ((RowMotion.byRows x).cells = (RowMotion.byRows y).transpose.cells)

theorem preflight_sound (g : Bucket) (h : preflight g = true) : bucketOK (scores g) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
  simp only [Bool.or_eq_true,decide_eq_true_eq,bucketCompatible] at hc ⊢
  exact hc.imp (fun h' => .inr h') id

theorem all_buckets {d : List Bucket} (h :
    d.all (fun g => preflight g || bucketOK (scores g)) = true) :
    ∀ g ∈ d, bucketOK (scores g) = true := by
  intro g hg
  have hh := List.all_eq_true.mp h g hg
  rw [Bool.or_eq_true] at hh
  rcases hh with e | e
  · exact preflight_sound g e
  · exact e

theorem covers_from_rows {n : ℕ} {d : List Bucket}
    (h : insSort ((d.flatMap Prod.snd : List (List ℕ)) : Multiset (List ℕ)) =
      insSort (↑(boundedRows n n) : Multiset (List ℕ))) :
    ∀ w ∈ boundedRows n n, ∃ g ∈ d, w ∈ g.2 := by
  intro w hw
  have he : w ∈ d.flatMap Prod.snd := by
    have h' := congrArg (fun xs : List (List ℕ) => (↑xs : Multiset (List ℕ))) h
    simp only [insSort_eq, Multiset.sort_eq] at h'
    exact Multiset.mem_coe.mp (h'.symm ▸ Multiset.mem_coe.mpr hw)
  exact List.mem_flatMap.mp he

theorem histogram_data {d : List Bucket}
    (h : d.all (fun g => g.2.all (fun w => decide (hist w = g.1))) = true) :
    ∀ g ∈ d, ∀ w ∈ g.2, hist w = g.1 := by
  intro g hg w hw
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) w hw)

end AllDiagrams
