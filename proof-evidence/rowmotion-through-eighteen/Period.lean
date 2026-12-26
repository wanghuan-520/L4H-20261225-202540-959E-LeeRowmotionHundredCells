import Partition
namespace RowMotion
open Finset
theorem shift (D : YoungDiagram) (A : Finset (ℕ × ℕ)) (ha : A ∈ antiT D)
    (i j : ℕ) (e : (leeNext D)^[i] A = (leeNext D)^[j] A) (h : i ≤ j) :
    A = (leeNext D)^[j-i] A := by
  induction i generalizing j with
  | zero => simpa using e
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
      have hs : ∀ k, (leeNext D)^[k] A ∈ antiT D := by
        intro k
        rw [← step_iter]
        exact step_mem D ha k
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih j (step_injective D (hs i) (hs j) (by rw [step_eq,step_eq,e])) (by omega)

theorem returns (D : YoungDiagram) (A : Finset (ℕ × ℕ)) (ha : A ∈ antiT D) :
    ∃ n : ℕ, 0 < n ∧ (leeNext D)^[n] A = A := by
  have h (n : ℕ) : (leeNext D)^[n] A ∈ antiT D := by rw [← step_iter];exact step_mem D ha n
  obtain ⟨j,hj,he⟩ := early_of_reach (antiT D) (leeNext D) A h (antiT D).card
  exact ⟨_,by omega,(shift D A ha j _ he hj.le).symm⟩

theorem reverse_reach (D : YoungDiagram) (A B : Finset (ℕ × ℕ)) (ha : A ∈ antiT D)
    (h : B ∈ leeOrbit D A) : A ∈ leeOrbit D B := by
  classical
  obtain ⟨_,k,hk⟩ := mem_filter.mp h
  have hm (n : ℕ) : (leeNext D)^[n] A ∈ antiT D := by rw [← step_iter];exact step_mem D ha n
  obtain ⟨j,hj,he⟩ := early_of_reach (antiT D) (leeNext D) A hm k
  obtain ⟨n,hn,hn'⟩ := returns D A ha
  have eq' : (leeNext D)^[n*(j+1)] A = A := by
    clear he hj
    induction j with
    | zero => simpa using hn'
    | succ j ih =>
      rw [Nat.mul_succ,Function.iterate_add_apply,hn',ih]
  refine mem_filter.mpr ⟨(antiT_eq D) ▸ ha, n*(j+1)-j,?_⟩
  rw [← hk,← he,← Function.iterate_add_apply,show n*(j+1)-j+j=n*(j+1) by
    have h1 : j+1 ≤ n*(j+1) := Nat.le_mul_of_pos_left _ hn
    omega,eq']
end RowMotion
