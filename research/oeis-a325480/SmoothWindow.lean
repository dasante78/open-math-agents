import OMAStatements.S_oeis_a325480

namespace SmoothWindow
open Finset OMA.S_oeis_a325480

/-- All prime factors are at most the limit. -/
def smooth (n x : ℕ) : Prop := ∀ p ∈ x.primeFactors, p ≤ n

instance (n x : ℕ) : Decidable (smooth n x) := by
  unfold smooth
  infer_instance

/-- Every full interval of length at least p contains a multiple of p. -/
theorem small_dvd_window {p n : ℕ} (m : ℕ) (hp : 0 < p) (hle : p ≤ n) :
    ∃ j < n, p ∣ m + j := by
  by_cases hz : m % p = 0
  · exact ⟨0, by omega, by simpa using Nat.dvd_of_mod_eq_zero hz⟩
  · refine ⟨p - m%p, by have := Nat.mod_lt m hp; omega, m / p + 1, ?_⟩
    have h := Nat.mod_add_div m p
    have hlt := Nat.mod_lt m hp
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- A divisor at least as large as the window length cannot hit two different entries. -/
theorem large_dvd_unique {m n p i j : ℕ} (hnp : n ≤ p) (hi : i<n) (hj : j<n)
    (hpi : p ∣ m+i) (hpj : p ∣ m+j) : i=j := by
  have h {x y : ℕ} (hx : x < y) (hy : y < n) (hpx : p ∣ m+x) (hpy : p ∣ m+y) : False := by
    have hd := Nat.dvd_sub hpy hpx
    have he : (m+y) - (m+x) = y-x := by omega
    rw [he] at hd
    have := Nat.le_of_dvd (by omega : 0 < y-x) hd
    omega
  by_contra ne
  rcases lt_or_gt_of_ne ne with hh | hh
  · exact h hh hj hpi hpj
  · exact h hh hi hpj hpi

theorem smooth_window_bound {m n : ℕ} (hm : m ∈ S n) :
    ((range (n+1)).filter Nat.Prime).card ≤ ((range n).filter (fun j => smooth n (m+j))).card := by
  obtain ⟨hmpos, hcard⟩ := hm
  let P := (∏ j ∈ range n, (m+j)).primeFactors
  have hp0 : (∏ j ∈ range n, (m+j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros;omega)
  have inc {p j : ℕ} (hj : j < n) (hp : p ∈ (m+j).primeFactors) : p ∈ P := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans
      (Finset.dvd_prod_of_mem (fun j => m+j) (mem_range.mpr hj)), hp0⟩
  have hsmall : (range (n+1)).filter Nat.Prime ⊆ P.filter (· ≤ n) := by
    intro p hp
    obtain ⟨hpn, hprime⟩ := mem_filter.mp hp
    have hle : p ≤ n := by have := mem_range.mp hpn; omega
    obtain ⟨j,hj,hd⟩ := small_dvd_window m hprime.pos hle
    exact mem_filter.mpr ⟨inc hj (Nat.mem_primeFactors.mpr ⟨hprime,hd,by omega⟩), hle⟩
  let bad := (range n).filter (fun j => ¬smooth n (m+j))
  have he (j : bad) : ∃ p, p ∈ (m+j.val).primeFactors ∧ n < p := by
    have hn := (mem_filter.mp j.property).2
    change ¬ (∀ p ∈ (m+j.val).primeFactors, p ≤ n) at hn
    push Not at hn
    exact hn
  choose f hf using he
  let g (j : bad) : P.filter (fun p => ¬p ≤ n) :=
    ⟨f j, mem_filter.mpr ⟨inc (mem_range.mp (mem_filter.mp j.property).1) (hf j).1,
      Nat.not_le.mpr (hf j).2⟩⟩
  have hg : Function.Injective g := by
    intro i j e
    apply Subtype.ext
    have eq : f i = f j := congrArg Subtype.val e
    exact large_dvd_unique (hf i).2.le (mem_range.mp (mem_filter.mp i.property).1)
      (mem_range.mp (mem_filter.mp j.property).1)
      (Nat.dvd_of_mem_primeFactors (hf i).1) (eq ▸ Nat.dvd_of_mem_primeFactors (hf j).1)
  have hbad := Finset.card_le_card_of_injective hg
  have hs := Finset.card_le_card hsmall
  have ht := Finset.card_filter_add_card_filter_not (s := range n) (fun j => smooth n (m+j))
  have hv := Finset.card_filter_add_card_filter_not (s := P) (fun p => p ≤ n)
  change P.card ≤ n at hcard
  change bad.card ≤ _ at hbad
  change _ + bad.card = _ at ht
  rw [Finset.card_range] at ht
  omega

theorem primeCounting_le_smooth {m n : ℕ} (hm : m ∈ S n) :
    n.primeCounting ≤ ((range n).filter (fun j => smooth n (m+j))).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact smooth_window_bound hm

end SmoothWindow
