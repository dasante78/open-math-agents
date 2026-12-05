import SmoothWindow
import OMAReductions.R_oeis_a325480_R1
import Mathlib.NumberTheory.SmoothNumbers

/-! Five consecutive integers with at most five distinct prime factors.
The four elementary lemmas on powers and gaps through two are adapted from
@drobison00's public proof in OpenMath-Inc/openmath PR 162176. -/
namespace SmoothWindow
open Finset OMA.S_oeis_a325480
lemma power_gap (k e : ℕ) (h : 2^k+1=3^e ∨ 3^e+1=2^k) : 2^k≤8 ∧ 3^e≤9 := by
  by_cases small : k≤3
  · have b := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) small
    norm_num at b
    omega
  have tw (t : ℕ) : 2^(t+4)%80=16 ∨ 2^(t+4)%80=32 ∨ 2^(t+4)%80=64 ∨ 2^(t+4)%80=48 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t+1+4=(t+4)+1 by omega,pow_succ,Nat.mul_mod]
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have th (t : ℕ) : 3^t%80=1 ∨ 3^t%80=3 ∨ 3^t%80=9 ∨ 3^t%80=27 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have a := tw (k-4)
  rw [show k-4+4=k by omega] at a
  have b := th e
  omega

lemma prime_choice {a : ℕ} (h : a ∈ Nat.smoothNumbers 4) {p : ℕ}
    (hp : p.Prime) (d : p∣a) : p=2 ∨ p=3 := by
  have s := Nat.mem_smoothNumbers'.1 h p hp d
  have big := hp.two_le
  omega

lemma pure {a p q : ℕ} (hz : a ≠ 0) (h : ∀ r, r.Prime → r∣a → r=p ∨ r=q)
    (nd : ¬q∣a) : ∃ k : ℕ, a=p^k := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hz ?_⟩
  intro r pr d
  exact (h r pr d).resolve_right (by rintro rfl; exact nd d)

lemma consecutive_smooth {a b : ℕ} (ha : a ∈ Nat.smoothNumbers 4)
    (hb : b ∈ Nat.smoothNumbers 4) (adj : a+1=b ∨ b+1=a) : a≤9 ∧ b≤9 := by
  have odd_side {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (hy : y ∈ Nat.smoothNumbers 4)
      (odd : ¬2∣x) (one : x+1=y ∨ y+1=x) : x≤9 ∧ y≤9 := by
    obtain ⟨e,he⟩ := pure hx.1 (fun r pr d => (prime_choice hx pr d).symm) odd
    by_cases ez : e=0
    · simp [ez] at he
      omega
    have three : 3∣x := he ▸ dvd_pow_self 3 ez
    have nd : ¬3∣y := by omega
    obtain ⟨k,hk⟩ := pure hy.1 (fun r pr d => prime_choice hy pr d) nd
    have h := power_gap k e (by omega)
    omega
  by_cases xodd : ¬2∣a
  · exact odd_side ha hb xodd adj
  · have yodd : ¬2∣b := by omega
    have h := odd_side hb ha yodd adj.symm
    omega

lemma short_two {a b : ℕ} (ha : a ∈ Nat.smoothNumbers 4) (hb : b ∈ Nat.smoothNumbers 4)
    (lt : a < b) (near : b ≤ a+2) : a ≤ 16 := by
  by_cases one : a+1=b
  · have close := consecutive_smooth ha hb (Or.inl one)
    omega
  have gap : a+2=b := by omega
  by_cases even : 2∣a
  · have e2 : 2∣b := by omega
    have half {x : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (he : 2∣x) : x/2 ∈ Nat.smoothNumbers 4 := by
      apply Nat.mem_smoothNumbers'.2
      intro q pr dq
      exact Nat.mem_smoothNumbers'.1 hx q pr (dq.trans (Nat.div_dvd_of_dvd he))
    have near := consecutive_smooth (half ha even) (half hb e2) (Or.inl (by omega))
    omega
  · by_contra! large
    have three {x : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (odd : ¬2∣x) (lo : 1<x) : 3∣x := by
      obtain ⟨e,eq⟩ := pure hx.1 (fun r pr d => (prime_choice hx pr d).symm) odd
      have ne : e ≠ 0 := by rintro rfl; simp at eq; omega
      exact eq ▸ dvd_pow_self 3 ne
    have x := three ha even (by omega)
    have y := three hb (by omega) (by omega)
    omega


lemma smooth_div {x k : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (hk : k ∣ x) :
    x/k ∈ Nat.smoothNumbers 4 := Nat.mem_smoothNumbers'.2 fun q pr dq =>
      Nat.mem_smoothNumbers'.1 hx q pr (dq.trans (Nat.div_dvd_of_dvd hk))

lemma other_dvd {x p q : ℕ} (hx : x ≠ 0) (large : 1 < x)
    (h : ∀ r, r.Prime → r ∣ x → r=p ∨ r=q) (nd : ¬q ∣ x) : p ∣ x := by
  obtain ⟨e,eq⟩ := pure hx h nd
  have en : e ≠ 0 := by rintro rfl; simp at eq; omega
  exact eq ▸ dvd_pow_self p en

lemma short_four {a b : ℕ} (ha : a ∈ Nat.smoothNumbers 4) (hb : b ∈ Nat.smoothNumbers 4)
    (lt : a < b) (near : b ≤ a+4) : a ≤ 32 := by
  by_cases small : b ≤ a+2
  · have := short_two ha hb lt small; omega
  by_contra! big
  by_cases three : a+3=b
  · by_cases hd : 3∣a
    · have hd' : 3∣b := by omega
      have := consecutive_smooth (smooth_div ha hd) (smooth_div hb hd') (Or.inl (by omega))
      omega
    · have := other_dvd ha.1 (by omega) (fun r pr d => prime_choice ha pr d) hd
      have := other_dvd hb.1 (by omega) (fun r pr d => prime_choice hb pr d) (by omega)
      omega
  · have four : a+4=b := by omega
    by_cases hd : 2∣a
    · have hd' : 2∣b := by omega
      have := short_two (smooth_div ha hd) (smooth_div hb hd') (by omega) (by omega)
      omega
    · have := other_dvd ha.1 (by omega) (fun r pr d => (prime_choice ha pr d).symm) hd
      have := other_dvd hb.1 (by omega) (fun r pr d => (prime_choice hb pr d).symm) (by omega)
      omega

lemma no_five_smooth {n v : ℕ} (hn : n ≤ 6) (hv : 0 < v)
    (h : smooth n v) (h5 : ¬ 5∣v) : v ∈ Nat.smoothNumbers 4 := by
  apply Nat.mem_smoothNumbers'.2
  intro p hp hd
  have bound := h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hv.ne'⟩)
  by_contra! big
  have cases : p=4 ∨ p=5 ∨ p=6 := by omega
  rcases cases with rfl|rfl|rfl
  · norm_num at hp
  · exact h5 hd
  · norm_num at hp

def entries (m n : ℕ) := (range n).filter fun i => smooth n (m+i)

lemma many_entries {m n : ℕ} (hn : n=5 ∨ n=6) (hm : m ∈ S n) : 3 ≤ (entries m n).card := by
  have h := smooth_window_bound hm
  have e : ((range (n+1)).filter Nat.Prime).card=3 := by rcases hn with rfl|rfl <;> decide
  rw [e] at h
  exact h

lemma pair_good {m n : ℕ} (hn : n ≤ 6) (hm : 0 < m) (many : 3 ≤ (entries m n).card)
    (few : ((entries m n).filter (fun i => 5∣m+i)).card ≤ 1) :
    ∃ i j, i<j ∧ j<n ∧ m+i ∈ Nat.smoothNumbers 4 ∧ m+j ∈ Nat.smoothNumbers 4 := by
  let A := entries m n
  let G := A.filter fun i => ¬ 5∣m+i
  have c := card_filter_add_card_filter_not (s:=A) (fun i => 5∣m+i)
  change _ + G.card = A.card at c
  change 3 ≤ A.card at many
  change (A.filter _).card ≤ 1 at few
  have g : 1 < G.card := by omega
  obtain ⟨i,hi,j,hj,hd⟩ := Finset.one_lt_card.mp g
  have mem {a : ℕ} (ha : a∈G) : a<n ∧ m+a ∈ Nat.smoothNumbers 4 := by
    obtain ⟨ent,nd⟩ := mem_filter.mp ha
    obtain ⟨rn,sm⟩ := mem_filter.mp ent
    exact ⟨mem_range.mp rn, no_five_smooth hn (by omega) sm nd⟩
  have h1 := mem hi; have h2 := mem hj
  rcases lt_or_gt_of_ne hd with lt|lt
  · exact ⟨i,j,lt,h2.1,h1.2,h2.2⟩
  · exact ⟨j,i,lt,h1.1,h2.2,h1.2⟩

def componentFactors (m n : ℕ) := (range n).biUnion fun j => (m+j).primeFactors

lemma factorBound {n m : ℕ} (hm : m ∈ S n) : (componentFactors m n).card ≤ n := by
  obtain ⟨hp,hh⟩ := hm
  apply (Finset.card_le_card ?_).trans hh
  apply Finset.biUnion_subset.mpr
  intro j hj
  apply Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun i => m+i) hj)
  exact (Finset.prod_pos (fun i _ => Nat.add_pos_left (by omega : 0 < m) i)).ne'

set_option maxRecDepth 10000 in
lemma fiveTable : ∀ k : Fin 8, 5 < (componentFactors (25+k.val) 5).card := by decide +kernel

theorem five : IsGreatest (S 5) 24 := by
  refine ⟨OMA.R_oeis_a325480_R1.mem_S5_24, ?_⟩
  intro m hm
  have few : ((entries m 5).filter (fun i => 5∣m+i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ea,da⟩ := mem_filter.mp ha
    obtain ⟨eb,db⟩ := mem_filter.mp hb
    exact large_dvd_unique (n:=5) (by decide) (mem_range.mp (mem_filter.mp ea).1)
      (mem_range.mp (mem_filter.mp eb).1) da db
  obtain ⟨i,j,ij,jn,hi,hj⟩ := pair_good (by decide) hm.1 (many_entries (Or.inl rfl) hm) few
  have upper := short_four hi hj (by omega) (by omega)
  by_contra! bad
  have tbl := fiveTable ⟨m-25, by omega⟩
  rw [show 25+(m-25)=m by omega] at tbl
  exact (Nat.not_lt_of_ge (factorBound hm)) tbl

#print axioms five
end SmoothWindow
