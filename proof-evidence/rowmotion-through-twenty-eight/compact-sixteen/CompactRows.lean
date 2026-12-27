import EmptyOrbit
import TransposeBag

namespace AllDiagrams
open RowMotion

/-- Enumerate partitions of exactly n with first part at most k. Fuel bounds the row count. -/
def exactRows : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | f+1, k, n =>
    if n = 0 then [[]] else
      (List.range (min k n)).flatMap fun a =>
        (exactRows f (a+1) (n-(a+1))).map ((a+1) :: ·)

theorem exactRows_complete (f k n : ℕ) (w : List ℕ)
    (h : admissible k n w) (hlen : w.length ≤ f) (hsum : w.sum = n) :
    w ∈ exactRows f k n := by
  induction f generalizing k n w with
  | zero =>
    have hw : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    have : n = 0 := by simpa using hsum.symm
    subst n
    simp [exactRows]
  | succ f ih =>
    cases w with
    | nil =>
      have : n = 0 := by simpa using hsum.symm
      subst n
      simp [exactRows]
    | cons a w =>
      rcases h with ⟨hord, hp, _⟩
      obtain ⟨ha0, hak⟩ := hp a List.mem_cons_self
      have hn : 0 < n := by simp only [List.sum_cons] at hsum; omega
      rw [exactRows, ite_eq_right (Nat.ne_of_gt hn), List.mem_flatMap]
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha0)
      have ha : a' < min k n := by simp only [List.sum_cons] at hsum; omega
      refine ⟨a', List.mem_range.mpr ha, List.mem_map.mpr ⟨w, ?_, rfl⟩⟩
      obtain ⟨hle, htail⟩ := List.sortedGE_cons.mp hord
      have hsum' : w.sum = n-(a'+1) := by simp only [List.sum_cons] at hsum; omega
      apply ih _ _ _ ⟨htail, fun x hx => ⟨(hp x (List.mem_cons_of_mem _ hx)).1, hle x hx⟩,
        hsum'.le⟩
      · simpa only [List.length_cons] using Nat.le_of_succ_le_succ hlen
      · exact hsum'

/-- Keep the orientation in which the first row is at most the number of rows. -/
def narrowRows (n : ℕ) : List (List ℕ) :=
  (exactRows n n n).filter fun w => decide (w[0]?.getD 0 ≤ w.length)

theorem head_rowLens (D : YoungDiagram) : D.rowLens[0]?.getD 0 = D.rowLen 0 := by
  by_cases hz : 0 < D.rowLens.length
  · simp [List.getElem?_eq_getElem hz, YoungDiagram.get_rowLens]
  · have hn : D.rowLen 0 = 0 := by
      by_contra h
      have hm : (0,0) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
      exact hz (YoungDiagram.length_rowLens.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hm)
    rw [hn,List.getElem?_eq_none (by omega)]
    rfl

theorem narrowRows_mem (D : YoungDiagram) {n : ℕ} (hc : D.card = n)
    (h : D.rowLen 0 ≤ D.colLen 0) : D.rowLens ∈ narrowRows n := by
  have hA := (boundedRows_spec n n D.rowLens).mp (rowLens_mem D hc.le)
  have hl : D.rowLens.length ≤ D.rowLens.sum := by
    generalize hw : D.rowLens = w
    have hpos : ∀ x ∈ w, 0 < x := by
      rw [← hw]
      exact D.pos_of_mem_rowLens
    clear hw
    induction w with
    | nil => simp
    | cons a w ih =>
      have ha := hpos a List.mem_cons_self
      have htail := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.sum_cons]
      omega
  rw [D.sum_rowLens_eq_card, hc] at hl
  exact List.mem_filter.mpr ⟨exactRows_complete _ _ _ _ hA hl
    (D.sum_rowLens_eq_card.trans hc), by simp [head_rowLens, h]⟩

/-- Three small coefficients of the antichain-size distribution. -/
def shortKey (w : List ℕ) : List ℕ :=
  let anti := (fastAntiRows w).val.map Finset.card
  [anti.card, anti.count 2, anti.count 3]

theorem shortKey_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    shortKey D.rowLens = shortKey E.rowLens := by
  have he : (antiT D).val.map Finset.card = (antiT E).val.map Finset.card := by
    rw [← entire_hist, ← entire_hist, h]
  simp only [shortKey,fastAntiRows_eq,fastAnti_eq,he]

def emptyOnes (w : List ℕ) : ℕ :=
  ((fusedOrbit w ∅).val.map Finset.card).count 1

private noncomputable def bagEmptyOnes (bag : Multiset (Multiset ℕ)) : ℕ :=
  ((bag.filter (fun t => 0 ∈ t)).map (Multiset.count 1)).sum

private theorem bagEmptyOnes_read (D : YoungDiagram) :
    bagEmptyOnes (leeBag D) = ((leeOrbit D ∅).val.map Finset.card).count 1 := by
  classical
  rw [bagEmptyOnes,leeBag,← antiT_eq D,Multiset.filter_map]
  have h : ((antiT D).image (leeOrbit D)).val.filter
      (fun x => 0 ∈ x.val.map Finset.card) = ({leeOrbit D ∅} : Multiset _) := by
    have hf : ((antiT D).image (leeOrbit D)).filter
        (fun x => 0 ∈ x.val.map Finset.card) = {leeOrbit D ∅} := by
      ext O
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun ⟨ho,hz⟩ => (empty_unique D O ho).mp hz
      · rintro rfl
        have ho : leeOrbit D ∅ ∈ (antiT D).image (leeOrbit D) :=
          Finset.mem_image.mpr ⟨∅,empty_anti D,rfl⟩
        exact ⟨ho,(empty_unique D _ ho).mpr rfl⟩
    exact congrArg Finset.val hf
  simp only [Function.comp_def]
  rw [h,Multiset.map_map]
  simp

theorem emptyOnes_inv (D E : YoungDiagram) (h : leeBag D = leeBag E) :
    emptyOnes D.rowLens = emptyOnes E.rowLens := by
  have hr (A : YoungDiagram) : emptyOnes A.rowLens = bagEmptyOnes (leeBag A) := by
    rw [emptyOnes, fusedOrbit_eq _ A.rowLens_sorted A.pos_of_mem_rowLens, byRows_eq,
      linOrbit_eq, orbit_eq A ∅ (empty_anti A), bagEmptyOnes_read]
  rw [hr, hr, h]

def distinguishes (key : List ℕ → ℕ) (g : Bucket) : Bool :=
  let rows := g.2.map fun w => (w,key w)
  rows.all fun a => rows.all fun b => decide (a.1 = b.1 ∨ a.2 ≠ b.2)

theorem distinguishes_sound (key : List ℕ → ℕ) (g : Bucket) (h : distinguishes key g = true)
    {a b : List ℕ} (ha : a ∈ g.2) (hb : b ∈ g.2) (he : key a = key b) : a = b := by
  have hA : (a,key a) ∈ g.2.map (fun w => (w,key w)) := List.mem_map.mpr ⟨a,ha,rfl⟩
  have hB : (b,key b) ∈ g.2.map (fun w => (w,key w)) := List.mem_map.mpr ⟨b,hb,rfl⟩
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h _ hA) _ hB)).resolve_right
    (fun hne => hne he)

theorem narrow_covers_from_rows {n : ℕ} {d : List Bucket}
    (h : (d.flatMap Prod.snd).mergeSort = (narrowRows n).mergeSort) :
    ∀ w ∈ narrowRows n, ∃ g ∈ d, w ∈ g.2 := by
  intro w hw
  apply List.mem_flatMap.mp
  have hm : w ∈ (narrowRows n).mergeSort := (List.mergeSort_perm _ _).mem_iff.mpr hw
  exact (List.mergeSort_perm _ _).mem_iff.mp (h.symm ▸ hm)

private theorem rows_injective : Function.Injective YoungDiagram.rowLens :=
  fun _ _ h => YoungDiagram.equivListRowLens.injective (Subtype.ext h)

theorem exact_bucket_sound (n : ℕ) (data : List Bucket)
    (hcover : ∀ w ∈ narrowRows n, ∃ g ∈ data, w ∈ g.2)
    (hkeys : (data.map Prod.fst).Nodup)
    (hhist : ∀ g ∈ data, ∀ w ∈ g.2, shortKey w = g.1)
    (hcheck : ∀ g ∈ data,
      (preflight g || distinguishes emptyRows g || distinguishes emptyOnes g) = true)
    {D E : YoungDiagram} (hd : D.card = n) (he : E.card = n)
    (hD : D.rowLen 0 ≤ D.colLen 0) (hE : E.rowLen 0 ≤ E.colLen 0)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  obtain ⟨a,ha,haD⟩ := hcover D.rowLens (narrowRows_mem D hd hD)
  obtain ⟨b,hb',hbE⟩ := hcover E.rowLens (narrowRows_mem E he hE)
  have hHist := shortKey_inv D E hb
  rw [hhist a ha _ haD, hhist b hb' _ hbE] at hHist
  have e := same_hist_same_bucket data hkeys ha hb' hHist
  subst b
  have h := hcheck a ha
  simp only [Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · have h' := List.all_eq_true.mp (List.all_eq_true.mp h _ haD) _ hbE
    simp only [byRows_eq, Bool.or_eq_true, decide_eq_true_eq] at h'
    exact h'.imp YoungDiagram.ext YoungDiagram.ext
  · exact Or.inl (rows_injective
      (distinguishes_sound _ a h haD hbE (emptyRows_invariant hb)))
  · exact Or.inl (rows_injective
      (distinguishes_sound _ a h haD hbE (emptyOnes_inv D E hb)))

theorem compare_at_area (n : ℕ)
    (check : ∀ D E : YoungDiagram, D.card = n → E.card = n →
      D.rowLen 0 ≤ D.colLen 0 → E.rowLen 0 ≤ E.colLen 0 →
      leeBag D = leeBag E → D = E ∨ D = E.transpose)
    {D E : YoungDiagram} (hd : D.card = n) (he : E.card = n)
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose := by
  by_cases hD : D.rowLen 0 ≤ D.colLen 0 <;> by_cases hE : E.rowLen 0 ≤ E.colLen 0
  · exact check D E hd he hD hE hb
  · have hEt : E.transpose.rowLen 0 ≤ E.transpose.colLen 0 := by simpa using le_of_not_ge hE
    have h := check D E.transpose hd (E.card_transpose.trans he) hD hEt
      (hb.trans (LeeTranspose.bag_transpose E).symm)
    simpa [or_comm] using h
  · have hDt : D.transpose.rowLen 0 ≤ D.transpose.colLen 0 := by simpa using le_of_not_ge hD
    have h := check D.transpose E (D.card_transpose.trans hd) he hDt hE
      ((LeeTranspose.bag_transpose D).trans hb)
    rcases h with h | h
    · exact Or.inr (by simpa using congrArg YoungDiagram.transpose h)
    · exact Or.inl (by simpa using congrArg YoungDiagram.transpose h)
  · have hDt : D.transpose.rowLen 0 ≤ D.transpose.colLen 0 := by simpa using le_of_not_ge hD
    have hEt : E.transpose.rowLen 0 ≤ E.transpose.colLen 0 := by simpa using le_of_not_ge hE
    have h := check D.transpose E.transpose (D.card_transpose.trans hd) (E.card_transpose.trans he)
      hDt hEt ((LeeTranspose.bag_transpose D).trans (hb.trans (LeeTranspose.bag_transpose E).symm))
    rcases h with h | h
    · exact Or.inl (by simpa using congrArg YoungDiagram.transpose h)
    · exact Or.inr (by simpa using congrArg YoungDiagram.transpose h)


end AllDiagrams

#print axioms AllDiagrams.exact_bucket_sound
