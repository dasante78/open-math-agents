import OMAStatements.S_mo_293622
/-! Explicit colorings answering Lu Liu, arXiv:2012.13588, Question 4.22. The construction extends the example in Proposition 3.4. -/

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

namespace LiuBlocks
open Finset
theorem monotone {n : ℕ} {a b : Fin n → ℕ} (h : ∀ i, a i ≤ b i) (good : BlockProp a) : BlockProp b := by
  classical
  intro A hA horder
  have sub (i) : ∃ s ⊆ A i, s.card = a i :=
    Finset.exists_subset_card_eq (by rw [hA]; exact h i)
  choose S hS hcard using sub
  let U := univ.biUnion S
  obtain ⟨f,hf⟩ := good S hcard (fun i j hij x hx y hy => horder i j hij x (hS i hx) y (hS j hy))
  refine ⟨fun X => f (X ∩ U), ?_⟩
  intro k base B _ _ dis pair shape
  let inc : {x : ℤ // x ∈ S k} ↪ {x : ℤ // x ∈ A k} :=
    ⟨fun x => ⟨x.val,hS k x.property⟩, fun x y hxy => Subtype.ext (congrArg (fun z : {v : ℤ // v ∈ A k} => z.val) hxy)⟩
  let C := fun x => B (inc x) ∩ U
  have memU (x : {x : ℤ // x ∈ S k}) : x.val ∈ U := mem_biUnion.mpr ⟨k,mem_univ _,x.property⟩
  obtain ⟨I,J,hmix⟩ := hf k (base ∩ U) C inter_subset_right (fun _ => inter_subset_right)
    (fun x => (dis _).mono inter_subset_left inter_subset_left)
    (fun x y hxy => (pair (fun h => hxy (inc.injective h))).mono inter_subset_left inter_subset_left) (by
      intro x
      obtain ⟨hbase,hmin⟩ := shape (inc x)
      have hx : x.val ∈ B (inc x) := hmin.1
      constructor
      · ext z
        constructor
        · intro hz
          obtain ⟨⟨hz,_⟩,hs⟩ := mem_inter.mp hz |>.imp_left mem_inter.mp
          have ha : z ∈ B (inc x) ∩ A k := mem_inter.mpr ⟨hz,hS _ hs⟩
          rwa [hbase] at ha
        · intro hz
          have ez : z = x.val := mem_singleton.mp hz
          subst z
          exact mem_inter.mpr ⟨mem_inter.mpr ⟨hx,memU x⟩, x.property⟩
      · exact ⟨mem_inter.mpr ⟨hx,memU x⟩, fun z hz => hmin.2 (mem_inter.mp hz).1⟩)
  have liftEq (L : Finset {x : ℤ // x ∈ S k}) :
      (base ∪ (L.map inc).biUnion B) ∩ U = (base ∩ U) ∪ L.biUnion C := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_map, C]
    aesop
  exact ⟨I.map inc,J.map inc,by simpa only [liftEq] using hmix⟩
end LiuBlocks


namespace LiuBlocks.Power

def tone (p q : ℤ) (M S : Finset ℤ) : Bool :=
  xor (decide (p ∈ S ∧ q ∈ S)) (decide (Odd (S ∩ M).card))

def markParity (M S : Finset ℤ) : Bool := decide (Odd (S ∩ M).card)

theorem markParity_union (M : Finset ℤ) {S T : Finset ℤ} (h : Disjoint S T) :
    markParity M (S ∪ T) = xor (markParity M S) (markParity M T) := by
  unfold markParity
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left h)]
  simp only [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one (S ∩ M).card with hs | hs <;>
    rcases Nat.mod_two_eq_zero_or_one (T ∩ M).card with ht | ht <;>
    simp [Nat.add_mod,hs,ht]

private theorem nonconstant (z u v : Bool) :
    ¬ (z = xor z u ∧ z = xor z v ∧ z = xor true (xor z (xor u v))) := by
  cases z <;> cases u <;> cases v <;> decide

/-- The four choices of none, either one, or both of the two distinguished
generators form a square on which the quadratic term has odd total parity. -/
theorem pivot0 (p q : ℤ) (M A base : Finset ℤ) (B : {x // x ∈ A} → Finset ℤ)
    (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) (hbase : ∀ x, Disjoint base (B x))
    (hpair : Pairwise (fun x y => Disjoint (B x) (B y))) (hA : ∀ x, B x ∩ A = {x.val}) :
    ∃ I J : Finset {x // x ∈ A},
      tone p q M (base ∪ I.biUnion B) ≠ tone p q M (base ∪ J.biUnion B) := by
  classical
  let x : {x // x ∈ A} := ⟨p,hp⟩
  let y : {x // x ∈ A} := ⟨q,hq⟩
  have hxy : x ≠ y := fun he => hpq (congrArg Subtype.val he)
  have memB (v : {x // x ∈ A}) (j : ℤ) (hj : j ∈ A) : j ∈ B v ↔ j = v.val := by
    have e : j ∈ B v ↔ j ∈ B v ∩ A := by simp [hj]
    rw [e,hA v,Finset.mem_singleton]
  have hx : p ∈ B x := (memB x p hp).2 rfl
  have hy : q ∈ B y := (memB y q hq).2 rfl
  have hnx : q ∉ B x := fun h => hpq ((memB x q hq).1 h).symm
  have hny : p ∉ B y := fun h => hpq ((memB y p hp).1 h)
  have bp : p ∉ base := fun h => (Finset.disjoint_left.mp (hbase x) h) hx
  have bq : q ∉ base := fun h => (Finset.disjoint_left.mp (hbase y) h) hy
  have dxy : Disjoint (B x) (B y) := hpair hxy
  have dboth : Disjoint base (B x ∪ B y) := Finset.disjoint_union_right.mpr ⟨hbase x,hbase y⟩
  by_contra hn
  push Not at hn
  apply nonconstant (markParity M base) (markParity M (B x)) (markParity M (B y))
  have t0 : tone p q M base = markParity M base := by simp [tone,markParity,bp]
  have tx : tone p q M (base ∪ B x) = xor (markParity M base) (markParity M (B x)) := by
    rw [← markParity_union M (hbase x)]
    simp [tone,markParity,bq,hnx]
  have ty : tone p q M (base ∪ B y) = xor (markParity M base) (markParity M (B y)) := by
    rw [← markParity_union M (hbase y)]
    simp [tone,markParity,bp,hny]
  have txy : tone p q M (base ∪ (B x ∪ B y)) =
      xor true (xor (markParity M base) (xor (markParity M (B x)) (markParity M (B y)))) := by
    rw [← markParity_union M dxy,← markParity_union M dboth]
    simp [tone,markParity,hx,hy]
  exact ⟨by simpa only [Finset.biUnion_empty,Finset.union_empty,Finset.singleton_biUnion,t0,tx] using hn ∅ {x},
    by simpa only [Finset.biUnion_empty,Finset.union_empty,Finset.singleton_biUnion,t0,ty] using hn ∅ {y},
    by simpa only [Finset.biUnion_empty,Finset.union_empty,Finset.biUnion_insert,Finset.singleton_biUnion,
      t0,txy] using hn ∅ {x,y}⟩

end LiuBlocks.Power
#print axioms LiuBlocks.Power.pivot0

namespace LiuBlocks.Power
open Finset
theorem singleton_generator {r : ℕ} (A : Fin (r+1) → Finset ℤ)
    (order : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y)
    (k : Fin (r+1)) (B : {x : ℤ // x ∈ A k} → Finset ℤ)
    (hU : ∀ x, B x ⊆ univ.biUnion A)
    (hpair : Pairwise (fun x y => Disjoint (B x) (B y)))
    (hs : ∀ x, B x ∩ A k = {x.val} ∧ IsLeast (↑(B x) : Set ℤ) x.val)
    (hcard : ((univ.filter (fun j => k < j)).biUnion A).card < (A k).card) :
    ∃ x, B x = {x.val} := by
  classical
  let T := (univ.filter (fun j => k < j)).biUnion A
  by_contra! bad
  have extra (x : {x : ℤ // x ∈ A k}) : ∃ y ∈ B x, y ≠ x.val := by
    by_contra! same
    exact bad x (by ext z; constructor
                    · intro hz; exact mem_singleton.mpr (same z hz)
                    · intro hz; have he := mem_singleton.mp hz; subst z; exact (hs x).2.1)
  choose f hf hne using extra
  have later (x) : f x ∈ T := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hU x (hf x))
    apply mem_biUnion.mpr
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩,hj⟩
    rcases lt_trichotomy k j with h | h | h
    · exact h
    · exfalso
      subst j
      have hit := mem_inter.mpr ⟨hf x,hj⟩
      rw [(hs x).1] at hit
      exact hne x (mem_singleton.mp hit)
    · have := order j k h _ hj _ x.property
      have hle := (hs x).2.2 (hf x)
      omega
  let g : {x : ℤ // x ∈ A k} → {z : ℤ // z ∈ T} := fun x => ⟨f x,later x⟩
  have inj : Function.Injective g := by
    intro x y hxy
    by_contra hn
    have eqf : f x = f y := congrArg Subtype.val hxy
    exact disjoint_left.mp (hpair hn) (hf x) (eqf.symm ▸ hf y)
  exact (Nat.not_le_of_lt hcard) (Finset.card_le_card_of_injective inj)

theorem singleton_flip (p q x : ℤ) (M base : Finset ℤ)
    (hx : x ∈ M) (hx' : x ∉ base) (hp : x ≠ p) (hq : x ≠ q) :
    xor (decide (p ∈ base ∧ q ∈ base)) (decide (Odd (base ∩ M).card)) ≠
    xor (decide (p ∈ base ∪ {x} ∧ q ∈ base ∪ {x})) (decide (Odd ((base ∪ {x}) ∩ M).card)) := by
  have hset : (base ∪ {x}) ∩ M = insert x (base ∩ M) := by ext z; simp; grind
  have hxm : x ∉ base ∩ M := by simpa [hx] using hx'
  rw [hset,card_insert_of_notMem hxm]
  simp only [mem_union,mem_singleton,Ne.symm hp,Ne.symm hq,or_false]
  by_cases h : Odd (base ∩ M).card <;> by_cases a : (p ∈ base ∧ q ∈ base) <;> simp [h,a,Nat.odd_add_one]

theorem later_card_pow {r : ℕ} (A : Fin (r+1) → Finset ℤ) (k : Fin (r+1))
    (h : ∀ j : Fin (r+1), k < j → (A j).card = 2^(r-j.val)) :
    ((univ.filter (fun j => k < j)).biUnion A).card < 2^(r-k.val) := by
  let S := univ.filter (fun j => k < j)
  let f := fun j : Fin (r+1) => r-j.val
  have inj : Set.InjOn f (↑S) := by
    intro i _ j _ he
    apply Fin.ext
    dsimp [f] at he
    have := i.isLt; have := j.isLt; omega
  have sub : S.image f ⊆ range (r-k.val) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hh : k < j := (mem_filter.mp hj).2
    apply mem_range.mpr
    dsimp [f]; have := j.isLt; change k.val < j.val at hh; omega
  have eqsum : (∑ j ∈ S, (A j).card) = ∑ z ∈ S.image f, 2^z := by
    rw [sum_image inj]
    exact sum_congr rfl fun j hj => h j (mem_filter.mp hj).2
  calc
    _ ≤ ∑ j ∈ S, (A j).card := card_biUnion_le
    _ = _ := eqsum
    _ ≤ ∑ z ∈ range (r-k.val), 2^z := sum_le_sum_of_subset sub
    _ < _ := by have hh := geom_sum_mul_add (1:ℕ) (r-k.val); simp at hh; omega
end LiuBlocks.Power

namespace LiuBlocks.Power
open Finset

/-- One block with at least two points, then a finite sequence of blocks of descending sizes. -/
def descending (a r : ℕ) (j : Fin (r+1)) := if j.val = 0 then a else 2^(r-j.val)

/-- One block of size a followed by r blocks of the same size n. -/
def repeated (a n r : ℕ) (j : Fin (r+1)) := if j.val = 0 then a else n

theorem descending_good (a r : ℕ) (ha : 2 ≤ a) : BlockProp (descending a r) := by
  classical
  intro A hA order
  have h0 : 1 < (A 0).card := by simpa [hA, descending] using (by omega : 1 < a)
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp h0
  let M := univ.biUnion A \ A 0
  refine ⟨tone p q M, ?_⟩
  intro k base B hb hB hd hpair hs
  by_cases hk : k = 0
  · subst k
    exact pivot0 p q M (A 0) base B hp hq hpq hd hpair (fun x => (hs x).1)
  · have hk0 : 0 < k.val := by by_contra! h; exact hk (Fin.ext (by simpa using h))
    have hsmall : ((univ.filter (fun j => k < j)).biUnion A).card < (A k).card := by
      rw [hA, descending, if_neg (by omega)]
      apply later_card_pow
      intro j hj
      have hjv : k.val < j.val := hj
      simp [hA, descending, show j.val ≠ 0 by omega]
    obtain ⟨x,one⟩ := singleton_generator A order k B hB hpair hs hsmall
    have ke : (0 : Fin (r+1)) < k := hk0
    have earlier (z) (hz : z ∈ A 0) : z < x.val := order 0 k ke z hz x.val x.property
    have mx : x.val ∈ M := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨k,mem_univ _,x.property⟩, fun h => (lt_irrefl _) (earlier _ h)⟩
    have xb : x.val ∉ base := fun h => disjoint_left.mp (hd x) h (hs x).2.1
    have d := singleton_flip p q x.val M base mx xb (ne_of_gt (earlier _ hp)) (ne_of_gt (earlier _ hq))
    refine ⟨∅,{x},?_⟩
    simpa [tone,one] using d

/-- The explicit answer to Question 4.22 of Lu Liu, arXiv:2012.13588.
For any fixed number of later blocks, a sufficiently large common size works. -/
theorem repeated_good {a n r : ℕ} (ha : 2 ≤ a) (hn : 2^(r-1) ≤ n) :
    BlockProp (repeated a n r) := by
  apply LiuBlocks.monotone (a := descending a r) _ (descending_good a r ha)
  intro j
  by_cases hj : j.val = 0
  · simp [repeated,descending,hj]
  · simp only [repeated,descending,hj,if_false]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r-j.val ≤ r-1)).trans hn

theorem no_uniform_length (a : ℕ) (ha : 2 ≤ a) :
    ¬ ∃ r : ℕ, ∀ n : ℕ, 0 < n → ¬ BlockProp (repeated a n r) := by
  rintro ⟨r,h⟩
  exact h (2^(r-1)) (by positivity) (repeated_good ha le_rfl)
end LiuBlocks.Power

namespace LiuBlocks.Power
theorem four_equal_tail {n : ℕ} (hn : 4 ≤ n) : BlockProp ![2,n,n,n] := by
  have h := repeated_good (a := 2) (n := n) (r := 3) (by decide) hn
  have eq : repeated 2 n 3 = ![2,n,n,n] := by funext i; fin_cases i <;> rfl
  rwa [eq] at h
end LiuBlocks.Power
