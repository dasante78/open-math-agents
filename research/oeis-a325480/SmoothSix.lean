import PowerSieve
import SixTable
namespace SmoothWindow
open Finset OMA.S_oeis_a325480

private lemma normalized {a b c : ℕ}
    (ac : a ∈ Nat.smoothNumbers 4) (bc : b ∈ Nat.smoothNumbers 4) (cp : a.Coprime b)
    (co : c=1 ∨ c=5) (h₁ : c*a ≤ b+5) (h₂ : b ≤ c*a+5) : c*a≤165 ∧ b≤165 := by
  by_cases al : a≤1
  · rcases co with rfl|rfl <;> omega
  by_cases bl : b≤1
  · omega
  have nond {p : ℕ} (hp : 1<p) (pa : p∣a) : ¬p∣b := by
    intro pb
    have h := Nat.dvd_gcd pa pb
    rw [cp.gcd_eq_one] at h
    have := Nat.eq_one_of_dvd_one h; omega
  have nond' {p : ℕ} (hp : 1<p) (pb : p∣b) : ¬p∣a := by intro pa; exact nond hp pa pb
  by_cases two : 2∣a
  · have nb := nond (by decide : 1<2) two
    have tb := other_dvd bc.1 (by omega) (fun r pr d => (prime_choice bc pr d).symm) nb
    obtain ⟨k,hk⟩ := pure ac.1 (fun r pr d => prime_choice ac pr d) (nond' (by decide : 1<3) tb)
    obtain ⟨e,he⟩ := pure bc.1 (fun r pr d => (prime_choice bc pr d).symm) nb
    subst a; subst b
    have x := small_powers (k:=k) (e:=e) (c:=c) (d:=1) (by rcases co with rfl|rfl <;> simp)
      (by simpa using h₁) (by simpa using h₂)
    simpa using x
  · have ta := other_dvd ac.1 (by omega) (fun r pr d => (prime_choice ac pr d).symm) two
    obtain ⟨e,he⟩ := pure ac.1 (fun r pr d => (prime_choice ac pr d).symm) two
    obtain ⟨k,hk⟩ := pure bc.1 (fun r pr d => prime_choice bc pr d) (nond (by decide : 1<3) ta)
    subst a; subst b
    have x := small_powers (k:=k) (e:=e) (c:=1) (d:=c) (by rcases co with rfl|rfl <;> simp)
      (by simpa using h₂) (by simpa using h₁)
    simpa using x.symm

/-- Two 3-smooth integers within five of a 1:1 or 5:1 ratio are bounded. -/
theorem scaled_close {u v c : ℕ}
    (hu : u ∈ Nat.smoothNumbers 4) (hv : v ∈ Nat.smoothNumbers 4) (co : c=1 ∨ c=5)
    (ne : c*u ≠ v) (h₁ : c*u≤v+5) (h₂ : v≤c*u+5) : c*u≤825 ∧ v≤825 := by
  let g := u.gcd v
  let a := u/g; let b := v/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hu.1)
  have gu : g∣u := Nat.gcd_dvd_left _ _; have gv : g∣v := Nat.gcd_dvd_right _ _
  have gcu : g∣c*u := dvd_mul_of_dvd_right gu _
  have bound : g≤5 := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := Nat.le_of_dvd (by omega : 0<v-c*u) (Nat.dvd_sub gv gcu); omega
    · have := Nat.le_of_dvd (by omega : 0<c*u-v) (Nat.dvd_sub gcu gv); omega
  have ua : g*a=u := Nat.mul_div_cancel' gu; have vb : g*b=v := Nat.mul_div_cancel' gv
  have rr : g*(c*a)=c*u := by rw [←ua]; ring
  have h₁' : c*a ≤ b+5 := by
    apply Nat.le_of_mul_le_mul_left (c:=g) _ gp
    rw [Nat.mul_add, vb, rr]
    omega
  have h₂' : b ≤ c*a+5 := by
    apply Nat.le_of_mul_le_mul_left (c:=g) _ gp
    rw [Nat.mul_add, vb, rr]
    omega
  obtain ⟨x,y⟩ := normalized (smooth_div hu gu) (smooth_div hv gv)
    (Nat.coprime_div_gcd_div_gcd gp) co h₁' h₂'
  have r := Nat.mul_le_mul bound x; have s := Nat.mul_le_mul bound y
  rw [rr] at r; rw [vb] at s
  exact ⟨r,s⟩

private lemma choose_interior {m : ℕ} (many : 3 ≤ (entries m 6).card) :
    ∃ i ∈ entries m 6, i≠0 ∧ i≠5 := by
  by_contra! h
  have inc : entries m 6 ⊆ {0,5} := by
    intro i hi; simp only [mem_insert, mem_singleton]
    by_cases iv : i=0
    · exact Or.inl iv
    · exact Or.inr (h i hi iv)
  have sz := card_le_card inc
  have sc : ({0,5}: Finset ℕ).card=2 := by decide
  omega

theorem six_cutoff {m : ℕ} (hm : m∈S 6) : m≤825 := by
  have many := many_entries (Or.inr rfl) hm
  by_cases few : ((entries m 6).filter (fun i => 5∣m+i)).card ≤ 1
  · obtain ⟨i,j,ij,jn,hi,hj⟩ := pair_good (by decide) hm.1 many few
    have upper := scaled_close (c:=1) hi hj (Or.inl rfl) (by simp;omega) (by simp;omega) (by simp;omega)
    omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge few)
  obtain ⟨ea,da⟩ := mem_filter.mp ha; obtain ⟨eb,db⟩ := mem_filter.mp hb
  have an := mem_range.mp (mem_filter.mp ea).1; have bn := mem_range.mp (mem_filter.mp eb).1
  have ab : (a=0 ∧ b=5) ∨ (a=5 ∧ b=0) := by omega
  have h0 : 0∈entries m 6 ∧ 5∣m := by rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
  have h5 : 5∈entries m 6 ∧ 5∣m+5 := by rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
  obtain ⟨i,en,no,nf⟩ := choose_interior many
  obtain ⟨ir,is⟩ := mem_filter.mp en
  have il := mem_range.mp ir
  have nd : ¬5∣m+i := by omega
  have mp : 0 < m := hm.1
  have vi := no_five_smooth (by decide : 6≤6) (by omega) is nd
  have quotient {z : ℕ} (hz : 0 < z) (hs : smooth 6 z) (d : 5∣z) (no5 : ¬5∣z/5) :
      z/5 ∈ Nat.smoothNumbers 4 := by
    have mult := Nat.div_mul_cancel d
    apply no_five_smooth (by decide : 6≤6) (by omega) _ no5
    intro p mem
    exact hs p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd d) hz.ne' mem)
  by_cases left : ¬5∣m/5
  · have s0 := (mem_filter.mp h0.1).2
    simp only [Nat.add_zero] at s0
    have good := quotient mp s0 h0.2 left
    have mult := Nat.mul_div_cancel' h0.2
    have h := scaled_close (c:=5) good vi (Or.inr rfl) (by omega) (by omega) (by omega)
    omega
  · have right : ¬5∣(m+5)/5 := by omega
    have s5 := (mem_filter.mp h5.1).2
    have good := quotient (by omega) s5 h5.2 right
    have mult := Nat.mul_div_cancel' h5.2
    have h := scaled_close (c:=5) good vi (Or.inr rfl) (by omega) (by omega) (by omega)
    omega

theorem six : IsGreatest (S 6) 45 := by
  refine ⟨OMA.R_oeis_a325480_R1.mem_S6_45, ?_⟩
  intro m hm
  by_contra! bad
  exact (Nat.not_lt_of_ge (factorBound hm)) (six_table (by omega) (six_cutoff hm))
#print axioms six
end SmoothWindow
