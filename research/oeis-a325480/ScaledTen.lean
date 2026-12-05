import SieveTen
import PeelTen
namespace SmoothWindow.Ten

private lemma indexOf {c : ℕ} (h : coeff c) : ∃ i, coeffVal i=c := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private lemma low : ∀ a b : Fin 10, ∀ c d : Fin 4, ∀ g : Fin 10,
    g.val*(coeffVal c * 2^a.val) ≠ g.val*(coeffVal d * 3^b.val) →
    g.val*(coeffVal c * 2^a.val) ≤ g.val*(coeffVal d * 3^b.val)+9 →
    g.val*(coeffVal d * 3^b.val) ≤ g.val*(coeffVal c * 2^a.val)+9 →
    g.val*(coeffVal c * 2^a.val)≤729 ∧ g.val*(coeffVal d * 3^b.val)≤729 := by decide +kernel

private lemma powerClose {c d a b g : ℕ} (hc : coeff c) (hd : coeff d) (gp : 0 < g) (gb : g≤9)
    (neq : g*(c*2^a)≠g*(d*3^b)) (h₁ : g*(c*2^a)≤g*(d*3^b)+9) (h₂ : g*(d*3^b)≤g*(c*2^a)+9) :
    g*(c*2^a)≤729 ∧ g*(d*3^b)≤729 := by
  have ga: c*2^a ≤ d*3^b+9 := by apply Nat.le_of_mul_le_mul_left (c:=g) _ gp;rw [Nat.mul_add];omega
  have gb': d*3^b ≤ c*2^a+9 := by apply Nat.le_of_mul_le_mul_left (c:=g) _ gp;rw [Nat.mul_add];omega
  obtain ⟨A,B⟩ := powers hc hd ga gb'
  have ab : a<10 := by
    by_contra! big
    have p := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) big
    norm_num at p
    rcases hc with rfl|rfl|rfl|rfl <;> omega
  have bb : b<10 := by
    by_contra! big
    have p := pow_le_pow_right₀ (by decide : 1≤(3:ℕ)) big
    norm_num at p
    rcases hd with rfl|rfl|rfl|rfl <;> omega
  obtain ⟨i,rfl⟩ := indexOf hc; obtain ⟨j,rfl⟩ := indexOf hd
  exact low ⟨a,ab⟩ ⟨b,bb⟩ i j ⟨g, by omega⟩ neq h₁ h₂

private theorem normalized {a b c d g : ℕ}
    (ac : a ∈ Nat.smoothNumbers 4) (bc : b ∈ Nat.smoothNumbers 4) (cp : a.Coprime b)
    (hc : coeff c) (hd : coeff d) (gp : 0 < g) (gb : g≤9) (ne : g*(c*a)≠g*(d*b))
    (h₁ : g*(c*a)≤g*(d*b)+9) (h₂ : g*(d*b)≤g*(c*a)+9) :
    g*(c*a)≤729 ∧ g*(d*b)≤729 := by
  by_cases al : a≤1
  · have bnd : c*a≤35 := by rcases hc with rfl|rfl|rfl|rfl <;> omega
    have := Nat.mul_le_mul gb bnd; omega
  by_cases bl : b≤1
  · have bnd : d*b≤35 := by rcases hd with rfl|rfl|rfl|rfl <;> omega
    have := Nat.mul_le_mul gb bnd; omega
  have nond {p : ℕ} (hp : 1<p) (pa : p∣a) : ¬p∣b := by
    intro pb
    have h := Nat.dvd_gcd pa pb
    rw [cp.gcd_eq_one] at h
    have := Nat.eq_one_of_dvd_one h; omega
  have nond' {p : ℕ} (hp : 1<p) (pb : p∣b) : ¬p∣a := by intro pa; exact nond hp pa pb
  by_cases two : 2∣a
  · have nb := nond (by decide : 1<2) two
    have tb := other_dvd bc.1 (by omega) (fun r pr d => (prime_choice bc pr d).symm) nb
    obtain ⟨k,rfl⟩ := pure ac.1 (fun r pr d => prime_choice ac pr d) (nond' (by decide : 1<3) tb)
    obtain ⟨e,rfl⟩ := pure bc.1 (fun r pr d => (prime_choice bc pr d).symm) nb
    exact powerClose hc hd gp gb ne h₁ h₂
  · have ta := other_dvd ac.1 (by omega) (fun r pr d => (prime_choice ac pr d).symm) two
    obtain ⟨e,rfl⟩ := pure ac.1 (fun r pr d => (prime_choice ac pr d).symm) two
    obtain ⟨k,rfl⟩ := pure bc.1 (fun r pr d => prime_choice bc pr d) (nond (by decide : 1<3) ta)
    exact (powerClose hd hc gp gb ne.symm h₂ h₁).symm

theorem close {x y : ℕ} (hx : fine x) (hy : fine y) (ne : x≠y)
    (h₁ : x≤y+9) (h₂ : y≤x+9) : x≤729 ∧ y≤729 := by
  obtain ⟨c,u,cc,hu,rfl⟩ := hx; obtain ⟨d,v,dc,hv,rfl⟩ := hy
  let g := u.gcd v
  let a := u/g; let b := v/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hu.1)
  have gu : g∣u := Nat.gcd_dvd_left _ _; have gv : g∣v := Nat.gcd_dvd_right _ _
  have gcu : g∣c*u := dvd_mul_of_dvd_right gu _; have gdv : g∣d*v := dvd_mul_of_dvd_right gv _
  have bound : g≤9 := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := Nat.le_of_dvd (by omega : 0<d*v-c*u) (Nat.dvd_sub gdv gcu); omega
    · have := Nat.le_of_dvd (by omega : 0<c*u-d*v) (Nat.dvd_sub gcu gdv); omega
  have ua : g*a=u := Nat.mul_div_cancel' gu; have vb : g*b=v := Nat.mul_div_cancel' gv
  have ru : g*(c*a)=c*u := by rw [←ua]; ring
  have rv : g*(d*b)=d*v := by rw [←vb]; ring
  rw [←ru,←rv] at ne h₁ h₂ ⊢
  exact normalized (smooth_div hu gu) (smooth_div hv gv) (Nat.coprime_div_gcd_div_gcd gp)
    cc dc gp bound ne h₁ h₂

open OMA.S_oeis_a325480 in
theorem cutoff {n m : ℕ} (lo : 7≤n) (hi : n≤10) (hm : m∈S n) : m≤729 := by
  obtain ⟨i,j,ij,jn,xi,xj⟩ := pair lo hi hm
  have h := close xi xj (by omega) (by omega) (by omega)
  omega
#print axioms cutoff
end SmoothWindow.Ten
