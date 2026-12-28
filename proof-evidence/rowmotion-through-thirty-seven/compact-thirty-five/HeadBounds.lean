import FastHeadRows

namespace AllDiagrams

/-- Soundness of the exact-row enumerator, retaining the row bounds used in
the recursion. -/
theorem exactRows_sum_pos_bound {f k n : Nat} {w : List Nat}
    (hw : w ∈ exactRows f k n) :
    w.sum = n ∧ ∀ x ∈ w, 0 < x ∧ x ≤ k := by
  induction f generalizing k n w with
  | zero =>
    by_cases hn : n = 0
    · simp [exactRows, hn] at hw
      subst w
      simp [hn]
    · simp [exactRows, hn] at hw
  | succ f ih =>
    by_cases hn : n = 0
    · simp [exactRows, hn] at hw
      subst w
      simp [hn]
    · rw [exactRows, ite_eq_right hn] at hw
      obtain ⟨a, ha, hw⟩ := List.mem_flatMap.mp hw
      have ha' := List.mem_range.mp ha
      obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hs, hp⟩ := ih ht
      have hak : a + 1 ≤ k := by omega
      have han : a + 1 ≤ n := by omega
      refine ⟨by simp only [List.sum_cons, hs]; omega, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by omega, hak⟩
      · exact ⟨(hp x hx).1, (hp x hx).2.trans hak⟩

private theorem length_le_sum_of_positive (w : List Nat)
    (hp : ∀ x ∈ w, 0 < x) : w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hp a List.mem_cons_self
    have hw := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The first two parts of a narrow exact row list have a small arithmetic
range. This allows coverage-key assignment to be verified on pairs alone. -/
theorem narrowRows_head_bounds {n : Nat} (hn : 0 < n) {w : List Nat}
    (hw : w ∈ narrowRows n) :
    0 < w.headD 0 ∧ w.headD 0 ≤ (n+1)/2 ∧ w[1]?.getD 0 ≤ w.headD 0 := by
  obtain ⟨he, hnarrow⟩ := List.mem_filter.mp hw
  cases n with
  | zero => omega
  | succ n =>
    rw [exactRows, ite_eq_right (Nat.succ_ne_zero n)] at he
    obtain ⟨a, ha, hw⟩ := List.mem_flatMap.mp he
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hs, hp⟩ := exactRows_sum_pos_bound ht
    have hlen := length_le_sum_of_positive tail (fun x hx => (hp x hx).1)
    have hnarrow' : a+1 ≤ tail.length+1 := by
      simpa using of_decide_eq_true hnarrow
    have hs' : a+1 ≤ n+1 := by
      -- membership in the first-row range bounds this value
      have h := List.mem_range.mp ha
      omega
    refine ⟨by simp, by simp only [List.headD_cons]; omega, ?_⟩
    cases tail with
    | nil => simp
    | cons b tail =>
      simpa using (hp b List.mem_cons_self).2

end AllDiagrams
