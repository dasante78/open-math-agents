import SmoothFive
namespace SmoothWindow
private abbrev modulus : ℕ := 4455360

private def far (x y : ℕ) : Prop :=
  (x+5<y ∧ y+5<x+modulus) ∨ (y+5<x ∧ x+5<y+modulus)
private instance (x y : ℕ) : Decidable (far x y) := by unfold far; infer_instance

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
private lemma sieve : ∀ i j : Fin 48,
    far (2^(6+i.val)%modulus) (3^(2+j.val)%modulus) ∧
    far ((5*2^(6+i.val))%modulus) (3^(2+j.val)%modulus) ∧
    far (2^(6+i.val)%modulus) ((5*3^(2+j.val))%modulus) := by decide +kernel

private lemma periodic (b s : ℕ) (h : b^(s+48)%modulus=b^s%modulus) (i : ℕ) :
    b^(s+i)%modulus=b^(s+i%48)%modulus := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i<48
    · rw [Nat.mod_eq_of_lt small]
    have eq : i-48+48=i := by omega
    calc
      b^(s+i)%modulus = (b^(s+48)*b^(i-48))%modulus := by rw [←pow_add]; congr 2; omega
      _ = (b^s*b^(i-48))%modulus := by rw [Nat.mul_mod, h, ←Nat.mul_mod]
      _ = b^(s+(i-48)%48)%modulus := by rw [←pow_add]; exact ih _ (by omega)
      _ = _ := by rw [show (i-48)%48=i%48 by omega]

private lemma far_impossible {x y : ℕ} (h : far (x%modulus) (y%modulus))
    (h₁ : x≤y+5) (h₂ : y≤x+5) : False := by
  change (_ ∧ _) ∨ (_ ∧ _) at h
  rcases h with h|h <;> dsimp only [modulus] at h <;> omega

theorem small_powers {k e c d : ℕ} (mult : (c=1 ∧ d=1) ∨ (c=5 ∧ d=1) ∨ (c=1 ∧ d=5))
    (h₁ : c*2^k≤d*3^e+5) (h₂ : d*3^e≤c*2^k+5) :
    c*2^k≤165 ∧ d*3^e≤165 := by
  by_cases lk : k<6
  · have bound := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) (by omega : k≤5)
    norm_num at bound
    rcases mult with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  by_cases le : e<2
  · have bound := pow_le_pow_right₀ (by decide : 1≤(3:ℕ)) (by omega : e≤1)
    norm_num at bound
    rcases mult with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  let i : Fin 48 := ⟨(k-6)%48, Nat.mod_lt _ (by decide)⟩
  let j : Fin 48 := ⟨(e-2)%48, Nat.mod_lt _ (by decide)⟩
  have h2 := periodic 2 6 (by decide) (k-6)
  have h3 := periodic 3 2 (by decide) (e-2)
  change 2^(6+(k-6))%modulus=2^(6+i.val)%modulus at h2
  change 3^(2+(e-2))%modulus=3^(2+j.val)%modulus at h3
  rw [show 6+(k-6)=k by omega] at h2
  rw [show 2+(e-2)=e by omega] at h3
  have hm2 : (5*2^k)%modulus=(5*2^(6+i.val))%modulus := by rw [Nat.mul_mod, h2, ←Nat.mul_mod]
  have hm3 : (5*3^e)%modulus=(5*3^(2+j.val))%modulus := by rw [Nat.mul_mod, h3, ←Nat.mul_mod]
  obtain ⟨h,k',l⟩ := sieve i j
  rw [←h2, ←h3] at h; rw [←hm2, ←h3] at k'; rw [←h2, ←hm3] at l
  rcases mult with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [one_mul] at *
  · exact False.elim (far_impossible h h₁ h₂)
  · exact False.elim (far_impossible k' h₁ h₂)
  · exact False.elim (far_impossible l h₁ h₂)

#print axioms small_powers
end SmoothWindow
