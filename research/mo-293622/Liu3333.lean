import OMAStatements.S_mo_293622
/-!
# A coloring for four ordered three-element blocks

This answers the positive finite starter in Jiayi Liu's MathOverflow question
293622 (https://mathoverflow.net/questions/293622). For ordered blocks A₀ to A₃,
color a subset S by bit c₀ + 4 c₁ + 16 c₂ + 64 c₃ of the 256-bit numeral in
`tone`, where cⱼ is the size of S ∩ Aⱼ and bit zero is the least significant.

For any cube based at block k, a block before k contributes a constant count.
The pivot block contributes the number of selected generators. Each later
block has a base count and three generator counts whose sum is at most three.
There are 35 such profiles. `rowsMixed` checks all their combinations in the
Lean kernel. The final theorem proves that every legal choice of actual sets
has one of these patterns, and transfers its two different colors back to the
original sets. No SAT solver or external certificate checker is used here.

The statement about all finite prefixes of a single infinite sequence is left
open. The definitional equivalence below checks the local property against the
private upstream definition without using the upstream proposition as an axiom.

Credit: @dasante78
-/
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
namespace LiuBlocks.Positive
set_option maxRecDepth 8000
abbrev M := Fin 8
abbrev Bk := Fin 4
abbrev T := Fin 3
def evalRow (z : ℕ) (m : M) : ℕ := (z >>> (2*m.val))%4
def tone (a b c d : ℕ) : Bool := (0xeec1eec1cc12112ceec1ec96c852152add16d812113e62e5316e152e62e5ee52 : ℕ).testBit (a+4*b+16*c+64*d)
def mix (a b c d : ℕ) : Prop := ∃ m : M,
  tone (evalRow a m) (evalRow b m) (evalRow c m) (evalRow d m) ≠
  tone (evalRow a 0) (evalRow b 0) (evalRow c 0) (evalRow d 0)
instance (a b c d : ℕ) : Decidable (mix a b c d) := by unfold mix; infer_instance
def fixedRow (b : Bk) : ℕ := 0x5555*b.val
def middle : ℕ := 0xe994
def tailRow : Fin 35 → ℕ := ![0x0,0x5500,0xaa00,0xff00,0x5050,0xa550,0xfa50,0xa0a0,0xf5a0,0xf0f0,0x4444,0x9944,0xee44,0x9494,0xe994,0xe4e4,0x8888,0xdd88,0xd8d8,0xcccc,0x5555,0xaa55,0xff55,0xa5a5,0xfaa5,0xf5f5,0x9999,0xee99,0xe9e9,0xdddd,0xaaaa,0xffaa,0xfafa,0xeeee,0xffff]
def weights : Fin 35 → Bk → ℕ := ![![0,0,0,0],![0,0,0,1],![0,0,0,2],![0,0,0,3],![0,0,1,0],![0,0,1,1],![0,0,1,2],![0,0,2,0],![0,0,2,1],![0,0,3,0],![0,1,0,0],![0,1,0,1],![0,1,0,2],![0,1,1,0],![0,1,1,1],![0,1,2,0],![0,2,0,0],![0,2,0,1],![0,2,1,0],![0,3,0,0],![1,0,0,0],![1,0,0,1],![1,0,0,2],![1,0,1,0],![1,0,1,1],![1,0,2,0],![1,1,0,0],![1,1,0,1],![1,1,1,0],![1,2,0,0],![2,0,0,0],![2,0,0,1],![2,0,1,0],![2,1,0,0],![3,0,0,0]]
def pick (m : M) : Finset T := Finset.univ.filter (fun i => m.val.testBit i.val)
lemma rowFixed : ∀ b m, evalRow (fixedRow b) m = b.val := by decide
lemma rowMiddle : ∀ m, evalRow middle m = (pick m).card := by decide
lemma rowTail : ∀ r m, evalRow (tailRow r) m = weights r 0 + ∑ i ∈ pick m, weights r i.succ := by decide
lemma classify (a b c d : ℕ) (h : a+b+c+d ≤ 3) : ∃ r : Fin 35,
    weights r 0 = a ∧ weights r 1 = b ∧ weights r 2 = c ∧ weights r 3 = d := by
  have ck : ∀ a b c d : Bk, a.val+b.val+c.val+d.val ≤ 3 → ∃ r : Fin 35,
      weights r 0 = a.val ∧ weights r 1 = b.val ∧ weights r 2 = c.val ∧ weights r 3 = d.val := by decide
  exact ck ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ h

set_option maxHeartbeats 1200000 in
private theorem first0 : ∀ b c : Fin 35, mix middle (tailRow 0) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first1 : ∀ b c : Fin 35, mix middle (tailRow 1) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first2 : ∀ b c : Fin 35, mix middle (tailRow 2) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first3 : ∀ b c : Fin 35, mix middle (tailRow 3) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first4 : ∀ b c : Fin 35, mix middle (tailRow 4) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first5 : ∀ b c : Fin 35, mix middle (tailRow 5) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first6 : ∀ b c : Fin 35, mix middle (tailRow 6) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first7 : ∀ b c : Fin 35, mix middle (tailRow 7) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first8 : ∀ b c : Fin 35, mix middle (tailRow 8) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first9 : ∀ b c : Fin 35, mix middle (tailRow 9) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first10 : ∀ b c : Fin 35, mix middle (tailRow 10) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first11 : ∀ b c : Fin 35, mix middle (tailRow 11) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first12 : ∀ b c : Fin 35, mix middle (tailRow 12) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first13 : ∀ b c : Fin 35, mix middle (tailRow 13) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first14 : ∀ b c : Fin 35, mix middle (tailRow 14) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first15 : ∀ b c : Fin 35, mix middle (tailRow 15) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first16 : ∀ b c : Fin 35, mix middle (tailRow 16) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first17 : ∀ b c : Fin 35, mix middle (tailRow 17) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first18 : ∀ b c : Fin 35, mix middle (tailRow 18) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first19 : ∀ b c : Fin 35, mix middle (tailRow 19) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first20 : ∀ b c : Fin 35, mix middle (tailRow 20) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first21 : ∀ b c : Fin 35, mix middle (tailRow 21) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first22 : ∀ b c : Fin 35, mix middle (tailRow 22) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first23 : ∀ b c : Fin 35, mix middle (tailRow 23) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first24 : ∀ b c : Fin 35, mix middle (tailRow 24) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first25 : ∀ b c : Fin 35, mix middle (tailRow 25) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first26 : ∀ b c : Fin 35, mix middle (tailRow 26) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first27 : ∀ b c : Fin 35, mix middle (tailRow 27) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first28 : ∀ b c : Fin 35, mix middle (tailRow 28) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first29 : ∀ b c : Fin 35, mix middle (tailRow 29) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first30 : ∀ b c : Fin 35, mix middle (tailRow 30) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first31 : ∀ b c : Fin 35, mix middle (tailRow 31) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first32 : ∀ b c : Fin 35, mix middle (tailRow 32) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first33 : ∀ b c : Fin 35, mix middle (tailRow 33) (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1200000 in
private theorem first34 : ∀ b c : Fin 35, mix middle (tailRow 34) (tailRow b) (tailRow c) := by decide
lemma first (a b c : Fin 35) : mix middle (tailRow a) (tailRow b) (tailRow c) := by
  fin_cases a
  · exact first0 b c
  · exact first1 b c
  · exact first2 b c
  · exact first3 b c
  · exact first4 b c
  · exact first5 b c
  · exact first6 b c
  · exact first7 b c
  · exact first8 b c
  · exact first9 b c
  · exact first10 b c
  · exact first11 b c
  · exact first12 b c
  · exact first13 b c
  · exact first14 b c
  · exact first15 b c
  · exact first16 b c
  · exact first17 b c
  · exact first18 b c
  · exact first19 b c
  · exact first20 b c
  · exact first21 b c
  · exact first22 b c
  · exact first23 b c
  · exact first24 b c
  · exact first25 b c
  · exact first26 b c
  · exact first27 b c
  · exact first28 b c
  · exact first29 b c
  · exact first30 b c
  · exact first31 b c
  · exact first32 b c
  · exact first33 b c
  · exact first34 b c
set_option maxHeartbeats 3000000 in
lemma second : ∀ (a : Bk) (b c : Fin 35), mix (fixedRow a) middle (tailRow b) (tailRow c) := by decide
set_option maxHeartbeats 1500000 in
lemma third : ∀ (a b : Bk) (c : Fin 35), mix (fixedRow a) (fixedRow b) middle (tailRow c) := by decide
lemma fourth : ∀ a b c : Bk, mix (fixedRow a) (fixedRow b) (fixedRow c) middle := by decide
lemma rowsMixed (k : Bk) (r : Bk → ℕ) (before : ∀ i, i < k → ∃ b, r i = fixedRow b)
    (atK : r k = middle) (after : ∀ i, k < i → ∃ b, r i = tailRow b) :
    mix (r 0) (r 1) (r 2) (r 3) := by
  fin_cases k
  · have e0 : r 0 = middle := atK
    obtain ⟨v1,e1⟩ := after 1 (by decide)
    obtain ⟨v2,e2⟩ := after 2 (by decide)
    obtain ⟨v3,e3⟩ := after 3 (by decide)
    rw [e0,e1,e2,e3]
    exact first v1 v2 v3
  · obtain ⟨v0,e0⟩ := before 0 (by decide)
    have e1 : r 1 = middle := atK
    obtain ⟨v2,e2⟩ := after 2 (by decide)
    obtain ⟨v3,e3⟩ := after 3 (by decide)
    rw [e0,e1,e2,e3]
    exact second v0 v2 v3
  · obtain ⟨v0,e0⟩ := before 0 (by decide)
    obtain ⟨v1,e1⟩ := before 1 (by decide)
    have e2 : r 2 = middle := atK
    obtain ⟨v3,e3⟩ := after 3 (by decide)
    rw [e0,e1,e2,e3]
    exact third v0 v1 v3
  · obtain ⟨v0,e0⟩ := before 0 (by decide)
    obtain ⟨v1,e1⟩ := before 1 (by decide)
    obtain ⟨v2,e2⟩ := before 2 (by decide)
    have e3 : r 3 = middle := atK
    rw [e0,e1,e2,e3]
    exact fourth v0 v1 v2
end LiuBlocks.Positive
namespace LiuBlocks.Positive
private lemma counting (S A : Finset ℤ) (E : T → Finset ℤ) (I : Finset T)
    (hs : ∀ i, Disjoint S (E i)) (he : Pairwise fun i j => Disjoint (E i) (E j)) :
    ((S ∪ I.biUnion E) ∩ A).card = (S ∩ A).card + ∑ i ∈ I, (E i ∩ A).card := by
  classical
  rw [Finset.union_inter_distrib_right,Finset.biUnion_inter]
  have hd : Disjoint (S ∩ A) (I.biUnion fun i => E i ∩ A) := by
    apply Finset.disjoint_left.mpr
    intro z hz hm
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hm
    exact Finset.disjoint_left.mp (hs i) (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hi).1
  rw [Finset.card_union_of_disjoint hd,Finset.card_biUnion]
  exact fun i _ j _ hn => (he hn).mono Finset.inter_subset_left Finset.inter_subset_left

/-- Four ordered blocks of three elements admit the coloring requested in
[MathOverflow 293622](https://mathoverflow.net/questions/293622). -/
theorem yes_3333 : LiuBlocks.BlockProp (fun _ : Fin 4 => 3) := by
  classical
  intro A hA hord
  let color (S : Finset ℤ) := tone ((S ∩ A 0).card) ((S ∩ A 1).card) ((S ∩ A 2).card) ((S ∩ A 3).card)
  refine ⟨color,?_⟩
  intro k base B _ _ hb hd hanchor
  let e : T ≃ ↥(A k) := (Finset.equivFinOfCardEq (hA k)).symm
  let E (t : T) := B (e t)
  have hbase (t : T) : Disjoint base (E t) := hb (e t)
  have hpair : Pairwise (fun i j => Disjoint (E i) (E j)) := fun {_ _} ne => hd (e.injective.ne ne)
  let b (j : Bk) := (base ∩ A j).card
  let w (j : Bk) (t : T) := (E t ∩ A j).card
  have budget (j : Bk) : b j + w j 0 + w j 1 + w j 2 ≤ 3 := by
    have h := counting base (A j) E Finset.univ hbase hpair
    have hh := Finset.card_le_card (Finset.inter_subset_right (s₁ := base ∪ Finset.univ.biUnion E) (s₂ := A j))
    rw [h,hA j] at hh
    change b j + ∑ t : T, w j t ≤ 3 at hh
    simpa [Fin.sum_univ_three,Nat.add_assoc] using hh
  have prior (j : Bk) (lt : j<k) (t : T) : w j t=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hm,ha⟩ := Finset.mem_inter.mp hx
    exact (not_lt_of_ge ((hanchor (e t)).2.2 hm)) (hord j k lt x ha (e t).val (e t).property)
  have bk : b k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hm,ha⟩ := Finset.mem_inter.mp hx
    let z : ↥(A k) := ⟨x,ha⟩
    exact Finset.disjoint_left.mp (hb z) hm (hanchor z).2.1
  have wk (t : T) : w k t = 1 := by
    change (B (e t) ∩ A k).card = 1
    simp [(hanchor (e t)).1]
  have row (j : Bk) : ∃ r : ℕ,
      (j<k → ∃ a, r=fixedRow a) ∧ (j=k → r=middle) ∧ (k<j → ∃ s, r=tailRow s) ∧
      ∀ m : M, evalRow r m = b j + ∑ t ∈ pick m, w j t := by
    rcases lt_trichotomy j k with h | rfl | h
    · obtain hb' := budget j
      let a : Bk := ⟨b j,by omega⟩
      refine ⟨fixedRow a,fun _ => ⟨a,rfl⟩,fun q => (ne_of_lt h q).elim,fun q => (lt_asymm h q).elim,?_⟩
      intro m; rw [rowFixed]; simp [a,prior j h]
    · refine ⟨middle,fun q => (lt_irrefl _ q).elim,fun _ => rfl,fun q => (lt_irrefl _ q).elim,?_⟩
      intro m; rw [rowMiddle,bk]; simp [wk]
    · obtain ⟨s,e0,e1,e2,e3⟩ := classify _ _ _ _ (budget j)
      have ew (i : T) : weights s i.succ = w j i := by
        fin_cases i <;> first | exact e1 | exact e2 | exact e3
      refine ⟨tailRow s,fun q => (lt_asymm h q).elim,fun q => (ne_of_gt h q).elim,fun _ => ⟨s,rfl⟩,?_⟩
      intro m; simp [rowTail,e0,ew]
  choose r hpre hat hafter hcounts using row
  obtain ⟨m,hm⟩ := rowsMixed k r hpre (hat k rfl) hafter
  let ids (u : M) := (pick u).map e.toEmbedding
  have unions (u : M) : (ids u).biUnion B = (pick u).biUnion E := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_biUnion.mpr ⟨t,ht,hx⟩
    · intro hx
      obtain ⟨t,ht,hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨e t,Finset.mem_map.mpr ⟨t,ht,rfl⟩,hx⟩
  have count (j : Bk) (u : M) : ((base ∪ (ids u).biUnion B) ∩ A j).card = evalRow (r j) u := by
    rw [unions,counting base (A j) E (pick u) hbase hpair]
    exact (hcounts j u).symm
  refine ⟨ids m, ids 0, ?_⟩
  simpa only [color,count] using hm
/-- The same answer written as the tuple in the original question. -/
theorem yes_3333_tuple : LiuBlocks.BlockProp ![3,3,3,3] := by
  have e : (![3,3,3,3] : Fin 4 → ℕ) = fun _ => 3 := by funext i; fin_cases i <;> rfl
  rw [e]; exact yes_3333
end LiuBlocks.Positive
