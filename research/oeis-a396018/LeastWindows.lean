import FiveWindows
namespace ConsecutiveFactors.Least
open OMA.S_oeis_a396018
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
private theorem pf2 : Nat.primeFactors 2 = {2} := (show Nat.Prime 2 by norm_num).primeFactors
private theorem pf3 : Nat.primeFactors 3 = {3} := (show Nat.Prime 3 by norm_num).primeFactors
private theorem pf5 : Nat.primeFactors 5 = {5} := (show Nat.Prime 5 by norm_num).primeFactors
private theorem pf7 : Nat.primeFactors 7 = {7} := (show Nat.Prime 7 by norm_num).primeFactors
private theorem pf11 : Nat.primeFactors 11 = {11} := (show Nat.Prime 11 by norm_num).primeFactors
private theorem pf13 : Nat.primeFactors 13 = {13} := (show Nat.Prime 13 by norm_num).primeFactors
private theorem pf17 : Nat.primeFactors 17 = {17} := (show Nat.Prime 17 by norm_num).primeFactors
private theorem pf19 : Nat.primeFactors 19 = {19} := (show Nat.Prime 19 by norm_num).primeFactors
private theorem pf29 : Nat.primeFactors 29 = {29} := (show Nat.Prime 29 by norm_num).primeFactors
private theorem pf31 : Nat.primeFactors 31 = {31} := (show Nat.Prime 31 by norm_num).primeFactors
private theorem pf37 : Nat.primeFactors 37 = {37} := (show Nat.Prime 37 by norm_num).primeFactors
private theorem pf43 : Nat.primeFactors 43 = {43} := (show Nat.Prime 43 by norm_num).primeFactors
private theorem pf53 : Nat.primeFactors 53 = {53} := (show Nat.Prime 53 by norm_num).primeFactors
private theorem pf61 : Nat.primeFactors 61 = {61} := (show Nat.Prime 61 by norm_num).primeFactors
private theorem pf67 : Nat.primeFactors 67 = {67} := (show Nat.Prime 67 by norm_num).primeFactors
private theorem pf71 : Nat.primeFactors 71 = {71} := (show Nat.Prime 71 by norm_num).primeFactors
private theorem pf83 : Nat.primeFactors 83 = {83} := (show Nat.Prime 83 by norm_num).primeFactors
private theorem pf131 : Nat.primeFactors 131 = {131} := (show Nat.Prime 131 by norm_num).primeFactors
private theorem pf179 : Nat.primeFactors 179 = {179} := (show Nat.Prime 179 by norm_num).primeFactors
private theorem pf229 : Nat.primeFactors 229 = {229} := (show Nat.Prime 229 by norm_num).primeFactors
private theorem pf239 : Nat.primeFactors 239 = {239} := (show Nat.Prime 239 by norm_num).primeFactors
private theorem pf241 : Nat.primeFactors 241 = {241} := (show Nat.Prime 241 by norm_num).primeFactors
private theorem pf307 : Nat.primeFactors 307 = {307} := (show Nat.Prime 307 by norm_num).primeFactors
private theorem pf353 : Nat.primeFactors 353 = {353} := (show Nat.Prime 353 by norm_num).primeFactors
private theorem pf463 : Nat.primeFactors 463 = {463} := (show Nat.Prime 463 by norm_num).primeFactors
private theorem pf467 : Nat.primeFactors 467 = {467} := (show Nat.Prime 467 by norm_num).primeFactors
private theorem pf751 : Nat.primeFactors 751 = {751} := (show Nat.Prime 751 by norm_num).primeFactors
private theorem pf3769 : Nat.primeFactors 3769 = {3769} := (show Nat.Prime 3769 by norm_num).primeFactors
private theorem pf16657 : Nat.primeFactors 16657 = {16657} := (show Nat.Prime 16657 by norm_num).primeFactors
private theorem pf19597 : Nat.primeFactors 19597 = {19597} := (show Nat.Prime 19597 by norm_num).primeFactors

/-- The actual first 30-factor window from the new independent sweep. -/
theorem first30_witness : IsWitness 30 1073111417507 := by
  constructor
  · decide
  · change (1073111417507 * 1073111417508 * 1073111417509 * 1073111417510 * 1073111417511).primeFactors.card = 30
    rw [show 1073111417507 * 1073111417508 * 1073111417509 * 1073111417510 * 1073111417511 = 29 * 67 * 71 * 467 * 16657 * 2 * 2 * 3 * 13 * 37 * 53 * 179 * 19597 * 31 * 83 * 239 * 463 * 3769 * 2 * 5 * 11 * 17 * 19 * 131 * 307 * 751 * 3 * 7 * 43 * 61 * 229 * 241 * 353 by norm_num]
    simp (disch := decide) only [Nat.primeFactors_mul, pf2, pf3, pf5, pf7, pf11, pf13, pf17, pf19, pf29, pf31, pf37, pf43, pf53, pf61, pf67, pf71, pf83, pf131, pf179, pf229, pf239, pf241, pf307, pf353, pf463, pf467, pf751, pf3769, pf16657, pf19597]
    decide

/-- The exhaustive lower-bound checks are deliberately visible hypotheses. -/
theorem exact_leasts
    (before30 : ∀ m < 1073111417507, ¬ IsWitness 30 m)
    (before31 : ∀ m < 847744334359, ¬ IsWitness 31 m) :
    IsLeast {m | IsWitness 30 m} 1073111417507 ∧ IsLeast {m | IsWitness 31 m} 847744334359 := by
  constructor
  · exact ⟨first30_witness,fun m h => by_contra fun hn => before30 m (Nat.lt_of_not_ge hn) h⟩
  · exact ⟨ConsecutiveFactors.window31,fun m h => by_contra fun hn => before31 m (Nat.lt_of_not_ge hn) h⟩

#print axioms first30_witness
#print axioms exact_leasts
end ConsecutiveFactors.Least
