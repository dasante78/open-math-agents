import OMAStatements.S_oeis_a396018

/-! Positive witnesses from the public team note by @thejaytang. The only hypothesis in
`not_monotone_of_cover` is the finite interval exclusion checked by the two C++ programs.
The registered conjecture itself is never invoked. -/
namespace ConsecutiveFactors
open OMA.S_oeis_a396018
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
private theorem primeset2 : Nat.primeFactors 2 = {2} := (show Nat.Prime 2 by norm_num).primeFactors
private theorem primeset3 : Nat.primeFactors 3 = {3} := (show Nat.Prime 3 by norm_num).primeFactors
private theorem primeset5 : Nat.primeFactors 5 = {5} := (show Nat.Prime 5 by norm_num).primeFactors
private theorem primeset7 : Nat.primeFactors 7 = {7} := (show Nat.Prime 7 by norm_num).primeFactors
private theorem primeset11 : Nat.primeFactors 11 = {11} := (show Nat.Prime 11 by norm_num).primeFactors
private theorem primeset13 : Nat.primeFactors 13 = {13} := (show Nat.Prime 13 by norm_num).primeFactors
private theorem primeset17 : Nat.primeFactors 17 = {17} := (show Nat.Prime 17 by norm_num).primeFactors
private theorem primeset19 : Nat.primeFactors 19 = {19} := (show Nat.Prime 19 by norm_num).primeFactors
private theorem primeset23 : Nat.primeFactors 23 = {23} := (show Nat.Prime 23 by norm_num).primeFactors
private theorem primeset29 : Nat.primeFactors 29 = {29} := (show Nat.Prime 29 by norm_num).primeFactors
private theorem primeset31 : Nat.primeFactors 31 = {31} := (show Nat.Prime 31 by norm_num).primeFactors
private theorem primeset37 : Nat.primeFactors 37 = {37} := (show Nat.Prime 37 by norm_num).primeFactors
private theorem primeset41 : Nat.primeFactors 41 = {41} := (show Nat.Prime 41 by norm_num).primeFactors
private theorem primeset43 : Nat.primeFactors 43 = {43} := (show Nat.Prime 43 by norm_num).primeFactors
private theorem primeset47 : Nat.primeFactors 47 = {47} := (show Nat.Prime 47 by norm_num).primeFactors
private theorem primeset53 : Nat.primeFactors 53 = {53} := (show Nat.Prime 53 by norm_num).primeFactors
private theorem primeset59 : Nat.primeFactors 59 = {59} := (show Nat.Prime 59 by norm_num).primeFactors
private theorem primeset61 : Nat.primeFactors 61 = {61} := (show Nat.Prime 61 by norm_num).primeFactors
private theorem primeset79 : Nat.primeFactors 79 = {79} := (show Nat.Prime 79 by norm_num).primeFactors
private theorem primeset83 : Nat.primeFactors 83 = {83} := (show Nat.Prime 83 by norm_num).primeFactors
private theorem primeset89 : Nat.primeFactors 89 = {89} := (show Nat.Prime 89 by norm_num).primeFactors
private theorem primeset97 : Nat.primeFactors 97 = {97} := (show Nat.Prime 97 by norm_num).primeFactors
private theorem primeset101 : Nat.primeFactors 101 = {101} := (show Nat.Prime 101 by norm_num).primeFactors
private theorem primeset103 : Nat.primeFactors 103 = {103} := (show Nat.Prime 103 by norm_num).primeFactors
private theorem primeset107 : Nat.primeFactors 107 = {107} := (show Nat.Prime 107 by norm_num).primeFactors
private theorem primeset113 : Nat.primeFactors 113 = {113} := (show Nat.Prime 113 by norm_num).primeFactors
private theorem primeset127 : Nat.primeFactors 127 = {127} := (show Nat.Prime 127 by norm_num).primeFactors
private theorem primeset149 : Nat.primeFactors 149 = {149} := (show Nat.Prime 149 by norm_num).primeFactors
private theorem primeset179 : Nat.primeFactors 179 = {179} := (show Nat.Prime 179 by norm_num).primeFactors
private theorem primeset191 : Nat.primeFactors 191 = {191} := (show Nat.Prime 191 by norm_num).primeFactors
private theorem primeset193 : Nat.primeFactors 193 = {193} := (show Nat.Prime 193 by norm_num).primeFactors
private theorem primeset251 : Nat.primeFactors 251 = {251} := (show Nat.Prime 251 by norm_num).primeFactors
private theorem primeset257 : Nat.primeFactors 257 = {257} := (show Nat.Prime 257 by norm_num).primeFactors
private theorem primeset269 : Nat.primeFactors 269 = {269} := (show Nat.Prime 269 by norm_num).primeFactors
private theorem primeset311 : Nat.primeFactors 311 = {311} := (show Nat.Prime 311 by norm_num).primeFactors
private theorem primeset331 : Nat.primeFactors 331 = {331} := (show Nat.Prime 331 by norm_num).primeFactors
private theorem primeset347 : Nat.primeFactors 347 = {347} := (show Nat.Prime 347 by norm_num).primeFactors
private theorem primeset577 : Nat.primeFactors 577 = {577} := (show Nat.Prime 577 by norm_num).primeFactors
private theorem primeset587 : Nat.primeFactors 587 = {587} := (show Nat.Prime 587 by norm_num).primeFactors
private theorem primeset773 : Nat.primeFactors 773 = {773} := (show Nat.Prime 773 by norm_num).primeFactors
private theorem primeset877 : Nat.primeFactors 877 = {877} := (show Nat.Prime 877 by norm_num).primeFactors
private theorem primeset937 : Nat.primeFactors 937 = {937} := (show Nat.Prime 937 by norm_num).primeFactors
private theorem primeset977 : Nat.primeFactors 977 = {977} := (show Nat.Prime 977 by norm_num).primeFactors
private theorem primeset1223 : Nat.primeFactors 1223 = {1223} := (show Nat.Prime 1223 by norm_num).primeFactors
private theorem primeset1433 : Nat.primeFactors 1433 = {1433} := (show Nat.Prime 1433 by norm_num).primeFactors
private theorem primeset1741 : Nat.primeFactors 1741 = {1741} := (show Nat.Prime 1741 by norm_num).primeFactors
private theorem primeset1907 : Nat.primeFactors 1907 = {1907} := (show Nat.Prime 1907 by norm_num).primeFactors
private theorem primeset7937 : Nat.primeFactors 7937 = {7937} := (show Nat.Prime 7937 by norm_num).primeFactors
private theorem primeset17209 : Nat.primeFactors 17209 = {17209} := (show Nat.Prime 17209 by norm_num).primeFactors

/-- Independent kernel verification of an explicit 31-factor window. -/
theorem window31 : IsWitness 31 847744334359 := by
  constructor
  · decide
  · change (847744334359 * 847744334360 * 847744334361 * 847744334362 * 847744334363).primeFactors.card = 31
    rw [show 847744334359 * 847744334360 * 847744334361 * 847744334362 * 847744334363 = 13 * 19 * 47 * 149 * 257 * 1907 * 2 * 2 * 2 * 5 * 7 * 11 * 23 * 43 * 53 * 59 * 89 * 3 * 3 * 31 * 97 * 101 * 331 * 937 * 2 * 17 * 41 * 347 * 1223 * 1433 * 83 * 113 * 193 * 269 * 1741 by norm_num]
    simp (disch := decide) only [Nat.primeFactors_mul, primeset2, primeset3, primeset5, primeset7, primeset11, primeset13, primeset17, primeset19, primeset23, primeset31, primeset41, primeset43, primeset47, primeset53, primeset59, primeset83, primeset89, primeset97, primeset101, primeset113, primeset149, primeset193, primeset257, primeset269, primeset331, primeset347, primeset937, primeset1223, primeset1433, primeset1741, primeset1907]
    decide

/-- Independent kernel verification of an explicit 30-factor window. -/
theorem window30 : IsWitness 30 1300739029707 := by
  constructor
  · decide
  · change (1300739029707 * 1300739029708 * 1300739029709 * 1300739029710 * 1300739029711).primeFactors.card = 30
    rw [show 1300739029707 * 1300739029708 * 1300739029709 * 1300739029710 * 1300739029711 = 3 * 13 * 17 * 37 * 103 * 587 * 877 * 2 * 2 * 19 * 41 * 127 * 191 * 17209 * 7 * 31 * 773 * 977 * 7937 * 2 * 3 * 5 * 29 * 107 * 179 * 251 * 311 * 11 * 23 * 43 * 43 * 61 * 79 * 577 by norm_num]
    simp (disch := decide) only [Nat.primeFactors_mul, primeset2, primeset3, primeset5, primeset7, primeset11, primeset13, primeset17, primeset19, primeset23, primeset29, primeset31, primeset37, primeset41, primeset43, primeset61, primeset79, primeset103, primeset107, primeset127, primeset179, primeset191, primeset251, primeset311, primeset577, primeset587, primeset773, primeset877, primeset977, primeset7937, primeset17209]
    decide

/-- The finite exclusion is precisely what remains to turn these witnesses into a disproof. -/
theorem not_monotone_of_cover
    (cover : ∀ m ≤ 847744334359, ¬ IsWitness 30 m) :
    ¬ (type_of% @OMA.S_oeis_a396018.main) := by
  classical
  intro increasing
  let h : ({m : ℕ | IsWitness 30 m} : Set ℕ).Nonempty := ⟨_, window30⟩
  let g : ({m : ℕ | IsWitness 31 m} : Set ℕ).Nonempty := ⟨_, window31⟩
  have small := increasing 30 31 (by decide) (by decide) (Nat.find h) (Nat.find g)
     h.isLeast_natFind g.isLeast_natFind
  exact cover _ (le_trans (Nat.le_of_lt small) (Nat.find_min' g window31)) (Nat.find_spec h)

#print axioms window30
#print axioms window31
#print axioms not_monotone_of_cover
end ConsecutiveFactors
