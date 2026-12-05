import SmoothWindow

namespace SmoothWindow
open Finset OMA.S_oeis_a325480

/-- Divide the interval into consecutive blocks of four. If it has more chosen
entries than blocks, two chosen entries are at distance one, two, or three. -/
theorem short_gap_four {n : ℕ} {A : Finset ℕ} (hA : A ⊆ range n)
    (hc : (n+3)/4 < A.card) :
    ∃ i ∈ A, ∃ j ∈ A, i < j ∧ j ≤ i+3 := by
  have hcount : (range ((n+3)/4)).card < A.card := by simpa using hc
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i : ℕ => i/4) hcount (by
      intro i hi
      have hh := mem_range.mp (hA hi)
      exact mem_range.mpr (show i/4 < (n+3)/4 by omega))
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,hi,j,hj,h,by omega⟩
  · exact ⟨j,hj,i,hi,h,by omega⟩

/-- Every qualifying window in the complete 37-entry table contains two smooth
numbers differing by at most three. -/
theorem near_smooth_pair {m n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 39) (hm : m ∈ S n) :
    ∃ i < n, ∃ j < n, i < j ∧ j ≤ i+3 ∧ smooth n (m+i) ∧ smooth n (m+j) := by
  have hcard : (n+3)/4 < ((range (n+1)).filter Nat.Prime).card := by
    interval_cases n <;> decide
  obtain ⟨i,hi,j,hj,hij,hgap⟩ := short_gap_four (filter_subset _ _)
    (hcard.trans_le (smooth_window_bound hm))
  exact ⟨i, mem_range.mp (mem_filter.mp hi).1, j, mem_range.mp (mem_filter.mp hj).1,
    hij, hgap, (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩

end SmoothWindow
