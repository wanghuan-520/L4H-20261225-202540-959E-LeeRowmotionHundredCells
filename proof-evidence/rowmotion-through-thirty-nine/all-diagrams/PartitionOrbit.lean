import LinearOrbit
import Period
import Mathlib.Order.Prod.Lex.Basic

namespace AllDiagrams
open Finset RowMotion

def collect {α : Type} [DecidableEq α] (O : α → Finset α) :
    List α → Finset (Finset α)
  | [] => ∅
  | a :: as => insert (O a) (collect O (as.filter fun b => b ∉ O a))
termination_by l => l.length
decreasing_by
  simpa only [List.length_unattach, List.length_cons, List.length_attach] using
    Nat.lt_succ_of_le (List.length_filter_le (p := fun b => decide (b.val ∉ O a)) as.attach)

theorem collect_eq {α : Type} [DecidableEq α] (O : α → Finset α)
    (S : Finset α) (hSame : ∀ a ∈ S, ∀ b ∈ O a, O b = O a)
    (l : List α) (hsub : ∀ a ∈ l, a ∈ S) :
    collect O l = l.toFinset.image O := by
  generalize hl : l.length = len
  induction len using Nat.strong_induction_on generalizing l with
  | h len ih =>
    cases l with
    | nil => simp [collect]
    | cons a as =>
      rw [collect]
      have hlt := List.length_filter_le (p := fun b => decide (b ∉ O a)) as
      rw [ih _ (by simp only [List.length_cons] at hl; omega) _
        (fun b hb => hsub b (List.mem_cons_of_mem _ (List.mem_filter.mp hb).1)) rfl]
      ext B
      simp only [mem_insert, mem_image, List.mem_toFinset, List.mem_filter,
        decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro (rfl | ⟨b,⟨hb,_⟩,rfl⟩)
        · exact ⟨a,.inl rfl,rfl⟩
        · exact ⟨b,.inr hb,rfl⟩
      · rintro ⟨b,hb,rfl⟩
        rcases hb with rfl | hb
        · exact .inl rfl
        · by_cases h : b ∈ O a
          · exact .inl (hSame a (hsub a (by simp)) b h)
          · exact .inr ⟨b,⟨hb,h⟩,rfl⟩

theorem same_orbit (D : YoungDiagram) {a b : Finset (ℕ × ℕ)}
    (ha : a ∈ antiT D) (hb : b ∈ linOrbit D a) : linOrbit D b = linOrbit D a := by
  rw [linOrbit_eq, orbit_eq D a ha] at hb
  have hba := reverse_reach D a b ha hb
  classical
  have hbb := (antiT_eq D).symm ▸ (mem_filter.mp hb).1
  rw [linOrbit_eq, linOrbit_eq, orbit_eq D a ha, orbit_eq D b hbb]
  ext c
  simp only [leeOrbit,mem_filter] at hb hba ⊢
  obtain ⟨_,k,hk⟩ := hb
  obtain ⟨_,j,hj⟩ := hba
  constructor
  · rintro ⟨hc,i,hi⟩
    exact ⟨hc,i+k,by rw [Function.iterate_add_apply,hk,hi]⟩
  · rintro ⟨hc,i,hi⟩
    exact ⟨hc,i+j,by rw [Function.iterate_add_apply,hj,hi]⟩

abbrev Cell := ℕ × ℕ

def code (s : Finset Cell) : List (ℕ ×ₗ ℕ) :=
  insSort (s.val.map toLex)

def decode (l : List (ℕ ×ₗ ℕ)) : Finset Cell :=
  (l.map ofLex).toFinset

theorem decode_code (s : Finset Cell) : decode (code s) = s := by
  ext x
  rw [decode, List.mem_toFinset, List.mem_map]
  rcases x with ⟨a,b⟩
  simp [code, insSort_eq, Multiset.mem_sort]

def antiList (D : YoungDiagram) : List (Finset Cell) :=
  (insSort ((antiT D).val.map code)).map decode

theorem antiList_spec (D : YoungDiagram) (a : Finset Cell) :
    a ∈ antiList D ↔ a ∈ antiT D := by
  simp [antiList, insSort_eq, List.mem_map, decode_code]

def partitionScore (w : List ℕ) : List (List ℕ) :=
  let D := byRows w
  insSort ((collect (linOrbit D) (antiList D)).val.map fun O =>
    insSort (O.val.map Finset.card))

theorem partitionScore_eq (w : List ℕ) : partitionScore w = fastScore w := by
  dsimp only [partitionScore]
  rw [collect_eq _ (antiT (byRows w))
    (fun _ ha _ hb => same_orbit _ ha hb) _ (fun a ha => (antiList_spec _ _).mp ha)]
  have eq : (antiList (byRows w)).toFinset = antiT (byRows w) := by
    ext a
    simp [antiList_spec]
  rw [eq, ← linScore_eq]
  rfl

end AllDiagrams
