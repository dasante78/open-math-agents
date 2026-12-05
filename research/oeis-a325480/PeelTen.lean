import SmoothFive
namespace SmoothWindow.Ten
open Finset OMA.S_oeis_a325480

def fine (z : ℕ) : Prop := ∃ c u : ℕ, (c=1 ∨ c=5 ∨ c=7 ∨ c=35) ∧
    u ∈ Nat.smoothNumbers 4 ∧ z=c*u

lemma factor_fine {z n : ℕ} (nz : 0 < z) (hn : n≤10) (hz : smooth n z)
    (no25 : ¬25∣z) (no49 : ¬49∣z) : fine z := by
  have divide {c : ℕ} (hc : c∣z) (n5 : ¬5∣z/c) (n7 : ¬7∣z/c) :
      z/c ∈ Nat.smoothNumbers 4 := by
    apply Nat.mem_smoothNumbers'.2
    intro p pr d
    have h := hz p (Nat.mem_primeFactors.mpr ⟨pr,d.trans (Nat.div_dvd_of_dvd hc),nz.ne'⟩)
    by_contra! big
    have hi : p≤10 := by omega
    interval_cases p <;> first | exact n5 d | exact n7 d | norm_num at pr
  have finish {c : ℕ} (cc : c=1 ∨ c=5 ∨ c=7 ∨ c=35) (hc : c∣z)
      (n5 : ¬5∣z/c) (n7 : ¬7∣z/c) : fine z :=
    ⟨c,z/c,cc,divide hc n5 n7,(Nat.mul_div_cancel' hc).symm⟩
  by_cases h5 : 5∣z <;> by_cases h7 : 7∣z
  · have dvd : 35∣z := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 7) h5 h7
    have e := Nat.mul_div_cancel' dvd
    exact finish (c:=35) (by simp) dvd (by omega) (by omega)
  · have e := Nat.mul_div_cancel' h5
    exact finish (c:=5) (by simp) h5 (by omega) (by omega)
  · have e := Nat.mul_div_cancel' h7
    exact finish (c:=7) (by simp) h7 (by omega) (by omega)
  · exact finish (c:=1) (by simp) (one_dvd _) (by simpa) (by simpa)

private lemma peel_card {n m p : ℕ} (T : Finset ℕ) (ht : T ⊆ range n) (hp : n≤p) :
    T.card ≤ (T.filter (fun i => ¬p∣m+i)).card + 1 := by
  have one : (T.filter (fun i => p∣m+i)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨aa,da⟩ := mem_filter.mp ha; obtain ⟨bb,db⟩ := mem_filter.mp hb
    exact large_dvd_unique hp (mem_range.mp (ht aa)) (mem_range.mp (ht bb)) da db
  have eq := card_filter_add_card_filter_not (s:=T) (fun i => p∣m+i)
  omega

theorem pair {m n : ℕ} (lo : 7≤n) (hi : n≤10) (hm : m∈S n) :
    ∃ i j, i<j ∧ j<n ∧ fine (m+i) ∧ fine (m+j) := by
  let E := entries m n
  let A := E.filter (fun i => ¬25∣m+i)
  let B := A.filter (fun i => ¬49∣m+i)
  have pr : ((range (n+1)).filter Nat.Prime).card=4 := by interval_cases n <;> decide
  have many : 4≤E.card := (pr ▸ smooth_window_bound hm)
  have sub : E ⊆ range n := filter_subset _ _
  have carda := peel_card (m:=m) E sub (by omega : n≤25)
  have cardb := peel_card (m:=m) A ((filter_subset _ _).trans sub) (by omega : n≤49)
  change E.card ≤ A.card+1 at carda; change A.card ≤ B.card+1 at cardb
  have two : 1<B.card := by omega
  obtain ⟨i,ii,j,jj,ne⟩ := one_lt_card.mp two
  have mem {k : ℕ} (h : k∈B) : k<n ∧ fine (m+k) := by
    obtain ⟨ha,no49⟩ := mem_filter.mp h
    obtain ⟨he,no25⟩ := mem_filter.mp ha
    obtain ⟨hr,hs⟩ := mem_filter.mp he
    exact ⟨mem_range.mp hr,factor_fine (by have := hm.1;omega) hi hs no25 no49⟩
  have x := mem ii; have y := mem jj
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨i,j,lt,y.1,x.2,y.2⟩
  · exact ⟨j,i,lt,x.1,y.2,x.2⟩
#print axioms pair
end SmoothWindow.Ten
