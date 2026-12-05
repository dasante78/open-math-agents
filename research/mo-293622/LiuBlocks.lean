import OMAStatements.S_mo_293622
/-! The private upstream definition is repeated verbatim under a public name.
The definitional equivalence below checks the complete quantified target. -/
namespace LiuBlocks
def BlockProp {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ A : Fin n → Finset ℤ,
    (∀ i, (A i).card = a i) →
    (∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) →
    let U := Finset.univ.biUnion A
    ∃ color : Finset ℤ → Bool,
      ∀ (k : Fin n) (base : Finset ℤ) (B : {x : ℤ // x ∈ A k} → Finset ℤ),
        base ⊆ U → (∀ x, B x ⊆ U) →
        (∀ x, Disjoint base (B x)) → Pairwise (fun x y => Disjoint (B x) (B y)) →
        (∀ x, B x ∩ A k = {x.val} ∧ IsLeast (↑(B x) : Set ℤ) x.val) →
        ∃ I J : Finset {x : ℤ // x ∈ A k},
          color (base ∪ I.biUnion B) ≠ color (base ∪ J.biUnion B)

theorem agreesWithUpstream :
    (∃ a : ℕ → ℕ, (∀ i, 0 < a i) ∧
      ∀ m : ℕ, BlockProp (fun i : Fin (m + 1) => a i.val)) ↔
    (type_of% @OMA.S_mo_293622.main) := Iff.rfl
end LiuBlocks
