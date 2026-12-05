import ScaledTen
import ArithTen
namespace SmoothWindow.Ten
open OMA.S_oeis_a325480
theorem result7 : IsGreatest (S 7) 48 := by
  refine ⟨mem7, ?_⟩
  intro m hm
  by_contra! large
  exact (Nat.not_lt_of_ge (factorBound hm)) (upper7 (by omega) (cutoff (by decide) (by decide) hm))
#print axioms result7
theorem result8 : IsGreatest (S 8) 49 := by
  refine ⟨mem8, ?_⟩
  intro m hm
  by_contra! large
  exact (Nat.not_lt_of_ge (factorBound hm)) (upper8 (by omega) (cutoff (by decide) (by decide) hm))
#print axioms result8
theorem result9 : IsGreatest (S 9) 120 := by
  refine ⟨mem9, ?_⟩
  intro m hm
  by_contra! large
  exact (Nat.not_lt_of_ge (factorBound hm)) (upper9 (by omega) (cutoff (by decide) (by decide) hm))
#print axioms result9
theorem result10 : IsGreatest (S 10) 120 := by
  refine ⟨mem10, ?_⟩
  intro m hm
  by_contra! large
  exact (Nat.not_lt_of_ge (factorBound hm)) (upper10 (by omega) (cutoff (by decide) (by decide) hm))
#print axioms result10
end SmoothWindow.Ten
