import KernelMerge

namespace AllDiagrams

/-- Enumerate a narrow row sequence with the specified first part directly,
without first enumerating the other first parts. -/
def headRows (n k : Nat) : List (List Nat) :=
  ((exactRows (n-1) k (n-k)).map (k :: ·)).filter
    (fun w => decide (w[0]?.getD 0 ≤ w.length))

theorem narrowRows_mem_headRows {n : Nat} (hn : 0 < n) {w : List Nat}
    (hw : w ∈ narrowRows n) :
    w ∈ headRows n (w.headD 0) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [narrowRows] at hw
    obtain ⟨hrows, hnarrow⟩ := List.mem_filter.mp hw
    rw [exactRows, ite_eq_right (Nat.succ_ne_zero n)] at hrows
    obtain ⟨k, _, htail⟩ := List.mem_flatMap.mp hrows
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp htail
    simp only [headRows, List.headD_cons, Nat.add_sub_cancel, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨tail,ht,rfl⟩, hnarrow⟩

/-- The direct first-part checks suffice to cover every narrow row list. -/
theorem narrowCovers_from_fastHeads {n : Nat} (hn : 0 < n) {table : List Bucket}
    (h : ∀ k ∈ (narrowRows n).map (fun w => w.headD 0),
      kernelMerge (withHead k (table.flatMap Prod.snd)) =
        kernelMerge (headRows n k)) :
    ∀ w ∈ narrowRows n, ∃ g ∈ table, w ∈ g.2 := by
  intro w hw
  have headMem : w.headD 0 ∈ (narrowRows n).map (fun v => v.headD 0) :=
    List.mem_map.mpr ⟨w,hw,rfl⟩
  have hm := (kernelMerge_perm _).mem_iff.mpr (narrowRows_mem_headRows hn hw)
  rw [← h _ headMem] at hm
  exact List.mem_flatMap.mp (List.mem_filter.mp ((kernelMerge_perm _).mem_iff.mp hm)).1

end AllDiagrams

namespace AllDiagrams

/-- Reassemble the rows of the selected first parts. The caller supplies a
list that covers the heads of the partition under consideration. -/
def headRowsIn (n : Nat) (heads : List Nat) : List (List Nat) :=
  heads.flatMap (headRows n)

theorem narrowRows_mem_headRowsIn {n : Nat} (hn : 0 < n) {w : List Nat}
    (hw : w ∈ narrowRows n) {heads : List Nat} (hhead : w.headD 0 ∈ heads) :
    w ∈ headRowsIn n heads :=
  List.mem_flatMap.mpr ⟨w.headD 0,hhead,narrowRows_mem_headRows hn hw⟩

theorem narrowCovers_from_fastHeadGroups {n : Nat} (hn : 0 < n) {table : List Bucket}
    (key : List Nat → Nat) (heads : Nat → List Nat)
    (hheads : ∀ w ∈ narrowRows n, w.headD 0 ∈ heads (key w))
    (h : ∀ k ∈ (narrowRows n).map key,
      kernelMerge (withKey key k (table.flatMap Prod.snd)) =
        kernelMerge (withKey key k (headRowsIn n (heads k)))) :
    ∀ w ∈ narrowRows n, ∃ g ∈ table, w ∈ g.2 := by
  intro w hw
  have hk : key w ∈ (narrowRows n).map key :=
    List.mem_map.mpr ⟨w,hw,rfl⟩
  have hm : w ∈ withKey key (key w) (headRowsIn n (heads (key w))) :=
    List.mem_filter.mpr ⟨narrowRows_mem_headRowsIn hn hw (hheads w hw), by simp⟩
  have hmerged := (kernelMerge_perm _).mem_iff.mpr hm
  rw [← h _ hk] at hmerged
  exact List.mem_flatMap.mp (List.mem_filter.mp ((kernelMerge_perm _).mem_iff.mp hmerged)).1

end AllDiagrams

namespace AllDiagrams

/-- A coverage group may use the original exhaustive enumerator or use direct
first-row families. In either branch every narrow row of that group is covered. -/
theorem narrowCovers_mixed_fastHeads {n : Nat} (hn : 0 < n) {table : List Bucket}
    (key : List Nat → Nat) (heads : Nat → List Nat)
    (h : ∀ k ∈ (narrowRows n).map key,
      (kernelMerge (withKey key k (table.flatMap Prod.snd)) =
        kernelMerge (withKey key k (narrowRows n))) ∨
      ((∀ w ∈ narrowRows n, key w = k → w.headD 0 ∈ heads k) ∧
       kernelMerge (withKey key k (table.flatMap Prod.snd)) =
        kernelMerge (withKey key k (headRowsIn n (heads k))))) :
    ∀ w ∈ narrowRows n, ∃ g ∈ table, w ∈ g.2 := by
  intro w hw
  have hk : key w ∈ (narrowRows n).map key :=
    List.mem_map.mpr ⟨w,hw,rfl⟩
  rcases h (key w) hk with he | ⟨hh, he⟩
  · have hm : w ∈ withKey key (key w) (narrowRows n) :=
      List.mem_filter.mpr ⟨hw, by simp⟩
    have hmerged := (kernelMerge_perm _).mem_iff.mpr hm
    rw [← he] at hmerged
    exact List.mem_flatMap.mp (List.mem_filter.mp ((kernelMerge_perm _).mem_iff.mp hmerged)).1
  · have hm : w ∈ withKey key (key w) (headRowsIn n (heads (key w))) :=
      List.mem_filter.mpr ⟨narrowRows_mem_headRowsIn hn hw (hh w hw rfl), by simp⟩
    have hmerged := (kernelMerge_perm _).mem_iff.mpr hm
    rw [← he] at hmerged
    exact List.mem_flatMap.mp (List.mem_filter.mp ((kernelMerge_perm _).mem_iff.mp hmerged)).1

end AllDiagrams
