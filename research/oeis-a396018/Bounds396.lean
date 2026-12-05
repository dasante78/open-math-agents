import FiveWindows

/-! Integer score inequalities used in the two independent exclusions. -/
namespace ConsecutiveFactors
open Finset

/-- If powers of two below the logarithmic weights fit in the factors, their sum fits in the total logarithm. `c` accounts for a stripped factor and `hdiv` keeps that factor separate from the counted factors. -/
theorem weighted_log_bound {S : Finset ℕ} {n c d e : ℕ} (hn : 0<n)
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, 2 ^ w p ≤ p ^ e)
    (hc : 2^d ≤ c^e) (hdiv : c * ∏ p ∈ S, p ∣ n) : d + ∑ p ∈ S, w p ≤ (n^e).log2 := by
  apply (Nat.le_log2 (by positivity)).2
  rw [pow_add, ← Finset.prod_pow_eq_pow_sum S w 2]
  calc
    2 ^ d * ∏ x ∈ S, 2 ^ w x ≤ c^e * ∏ x ∈ S, x^e :=
      Nat.mul_le_mul hc (Finset.prod_le_prod' hw)
    _ = (c * ∏ x ∈ S, x)^e := by rw [mul_pow, Finset.prod_pow]
    _ ≤ n^e := Nat.pow_le_pow_left (Nat.le_of_dvd hn hdiv) e

/-- The integer deficiency score yields an upper bound on the cardinality of the factor set. -/
theorem sieve_bound {S : Finset ℕ} {n c d e cap : ℕ} (hn : 0<n)
    (w : ℕ → ℕ) (hcap : ∀ p ∈ S, w p ≤ cap) (hw : ∀ p ∈ S, 2^w p ≤ p^e)
    (hc : 2^d ≤ c^e) (hdiv : c * ∏ p ∈ S, p ∣ n) :
    d + S.card * cap ≤ (n^e).log2 + ∑ p ∈ S, (cap-w p) := by
  have h := weighted_log_bound hn w hw hc hdiv
  have hsum : (∑ p ∈ S, w p) + (∑ p ∈ S, (cap-w p)) = S.card*cap := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ p ∈ S, (w p + (cap - w p)) = ∑ _p ∈ S, cap := by
        apply Finset.sum_congr rfl; intro x hx; exact Nat.add_sub_of_le (hcap x hx)
      _ = _ := by simp
  omega

#print axioms sieve_bound
end ConsecutiveFactors
