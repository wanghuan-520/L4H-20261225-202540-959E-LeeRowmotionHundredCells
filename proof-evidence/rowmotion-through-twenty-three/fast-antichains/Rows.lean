import FastSignature

namespace RowMotion

theorem rowAntis_congr (width width' : ℕ → ℕ) (r k cap : ℕ)
    (h : ∀ i, r ≤ i → i < r+k → width i = width' i) :
    rowAntis width r k cap = rowAntis width' r k cap := by
  ext A
  simp only [mem_rowAntis, RowAntiSpec]
  apply and_congr_left
  intro _
  exact ⟨fun hb x hx => by
    obtain ⟨hl,hr,hc,hw⟩ := hb x hx
    exact ⟨hl,hr,hc,h x.1 hl hr ▸ hw⟩,fun hb x hx => by
    obtain ⟨hl,hr,hc,hw⟩ := hb x hx
    exact ⟨hl,hr,hc,(h x.1 hl hr).symm ▸ hw⟩⟩

def fastAntiRows (w : List ℕ) : Finset (Finset Cell) :=
  rowAntis (fun i => w[i]?.getD 0) 0 w.length (w[0]?.getD 0)

theorem fastAntiRows_eq (D : YoungDiagram) : fastAntiRows D.rowLens = fastAnti D := by
  have h (i : ℕ) (hi : i < D.rowLens.length) : D.rowLens[i]?.getD 0 = D.rowLen i := by
    simp [List.getElem?_eq_getElem hi, YoungDiagram.get_rowLens]
  have ht : D.rowLens[0]?.getD 0 = D.rowLen 0 := by
    by_cases hz : 0 < D.rowLens.length
    · exact h 0 hz
    have hlen : D.rowLens.length = 0 := by omega
    have hr : D.rowLen 0 = 0 := by
      by_contra hn
      have hm : (0,0) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
      have he : 0 < D.rowLens.length := by
        rw [YoungDiagram.length_rowLens]
        exact YoungDiagram.mem_iff_lt_colLen.mp hm
      omega
    rw [hr,List.getElem?_eq_none (by omega)]
    rfl
  unfold fastAntiRows fastAnti
  rw [ht,← YoungDiagram.length_rowLens]
  exact rowAntis_congr _ _ _ _ _ (fun i _ hi => h i (by simpa using hi))

example : (fastAntiRows []).card = 1 := by decide +kernel
example : (fastAntiRows [10]).card = 11 := by decide +kernel
example : (fastAntiRows [2,2]).card = 6 := by decide +kernel
example : (fastAntiRows [4,4,4,4]).card = 70 := by decide +kernel
example : (fastAntiRows [5,5,5,5,5]).card = 252 := by decide +kernel

end RowMotion

namespace RowMotion

theorem fastAntiRows_byRows (w : List ℕ) (hs : w.SortedGE)
    (hp : ∀ x ∈ w, 0 < x) : fastAntiRows w = antiT (byRows w) := by
  have hrow : (byRows w).rowLens = w := by
    rw [byRows,dite_eq_left hs]
    exact YoungDiagram.rowLens_ofRowLens_eq_self hp
  conv_lhs => rw [← hrow]
  rw [fastAntiRows_eq,fastAnti_eq]

def fastOrbitRows (w : List ℕ) (A : Finset Cell) : Finset (Finset Cell) :=
  (Finset.range (fastAntiRows w).card).image (stepIter (byRows w) A)

def fastScoreRows (w : List ℕ) : List (List ℕ) :=
  let os := (fastAntiRows w).image (fastOrbitRows w)
  (os.val.map (fun O => (O.val.map Finset.card).sort (· ≤ ·))).sort (· ≤ ·)

theorem fastScoreRows_eq (w : List ℕ) (hs : w.SortedGE)
    (hp : ∀ x ∈ w, 0 < x) : fastScoreRows w = score w := by
  have he := fastAntiRows_byRows w hs hp
  have ho : fastOrbitRows w = orbit (byRows w) := by
    funext A
    unfold fastOrbitRows orbit
    rw [he]
  unfold fastScoreRows score signature
  rw [he,ho]

end RowMotion
