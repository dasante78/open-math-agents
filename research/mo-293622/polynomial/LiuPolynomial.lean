import Mathlib
import OMAStatements.S_mo_293622

/-! Explicit polynomial colorings for Liu's ordered binary blocks.
Each pivot marks more distinct squarefree Boolean monomials than all later
blocks of the same degree together. Earlier marks become constant, and
monomials of lower degree cannot cancel a marked term of the pivot.
This sufficient criterion includes five blocks of size three and ten of
size four. It does not assert the existence of an infinite witness. -/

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

namespace LiuBlocks.Polynomial
open Finset
variable {α ι : Type*} [DecidableEq α]

/-- The squarefree Boolean monomial with support S, evaluated at the subset X. -/
def value (S X : Finset α) : ZMod 2 := if S ⊆ X then 1 else 0

/-- Summing a monomial over the cube on T extracts its coefficient at T. -/
theorem extract (S T : Finset α) :
    ∑ X ∈ T.powerset, value S X = if S = T then 1 else 0 := by
  classical
  rw [show ∑ X ∈ T.powerset, value S X =
      ((T.powerset.filter (fun X => S ⊆ X)).card : ZMod 2) by
    simp [value, Finset.sum_boole]]
  have hI : T.powerset.filter (fun X => S ⊆ X) = Finset.Icc S T := by
    ext X
    simp [and_comm]
  rw [hI]
  by_cases h : S ⊆ T
  · rw [Finset.card_Icc_finset h]
    by_cases he : S = T
    · subst S; simp
    · have hlt := Finset.card_lt_card (lt_of_le_of_ne h he)
      have hpos : T.card - S.card ≠ 0 := by omega
      simp [he,hpos,show (2 : ZMod 2) = 0 by decide]
  · have he : S ≠ T := fun e => h (e ▸ Finset.Subset.rfl)
    have empty : Finset.Icc S T = ∅ := Finset.Icc_eq_empty h
    simp [he,empty]

/-- A family with precisely one monomial of nonempty support T cannot be constant. -/
theorem nonconstant (idx : Finset ι) (m : ι → Finset α) (T : Finset α) (hT : T.Nonempty)
    (hone : ∃! i, i ∈ idx ∧ m i = T) :
    ∃ X Y : Finset α, (∑ i ∈ idx, value (m i) X) ≠ ∑ i ∈ idx, value (m i) Y := by
  classical
  by_contra! hc
  let c := ∑ i ∈ idx, value (m i) ∅
  have hzero : ∑ X ∈ T.powerset, (∑ i ∈ idx, value (m i) X) = 0 := by
    calc
      _ = ∑ _X ∈ T.powerset, c :=
        Finset.sum_congr rfl (fun X _ => hc X ∅)
      _ = 0 := by
        have hpos : T.card ≠ 0 := ne_of_gt (Finset.card_pos.mpr hT)
        simp [Finset.card_powerset,hpos, nsmul_eq_mul,show (2 : ZMod 2) = 0 by decide]
  obtain ⟨i,hi,huniq⟩ := hone
  rw [Finset.sum_comm] at hzero
  simp_rw [extract] at hzero
  have hcount : idx.filter (fun j => m j = T) = {i} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨huniq j,fun e => e ▸ hi⟩
  simp [Finset.sum_boole,hcount] at hzero

end LiuBlocks.Polynomial
namespace LiuBlocks.Polynomial
open Finset
variable {α β ι : Type*} [DecidableEq α] [DecidableEq β]

/-- Restricting the union of marked generators to a monomial either kills it
or yields the product of the pivot variables on which it depends. -/
theorem pullback (U S : Finset β) (dep : β → Finset α) (X : Finset α) :
    value S (U.filter (fun b => dep b ⊆ X)) =
    if S ⊆ U then value (S.biUnion dep) X else 0 := by
  classical
  simp only [value, Finset.biUnion_subset]
  split_ifs <;> simp_all [Finset.subset_iff]
  all_goals grind

/-- A collection of distinct pivot monomials cannot be cancelled by fewer
monomials of at least the same degree. -/
theorem dominant (own : Finset (Finset α)) (other : Finset ι) (g : ι → Finset α)
    (d : ℕ) (hd : 0 < d) (hown : ∀ S ∈ own, S.card = d)
    (hcount : (other.filter (fun i => d ≤ (g i).card)).card < own.card) :
    ∃ X Y : Finset α,
      (∑ S ∈ own, value S X) + (∑ i ∈ other, value (g i) X) ≠
      (∑ S ∈ own, value S Y) + (∑ i ∈ other, value (g i) Y) := by
  classical
  let large := other.filter (fun i => d ≤ (g i).card)
  have hnot : ¬ own ⊆ large.image g := by
    intro sub
    have h := (Finset.card_le_card sub).trans Finset.card_image_le
    change large.card < own.card at hcount
    omega
  obtain ⟨T,hT,hfree⟩ := Finset.not_subset.mp hnot
  have haway (i) (hi : i ∈ other) : g i ≠ T := by
    intro e
    apply hfree
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by simp [e,hown T hT]⟩,e⟩
  have hne : T.Nonempty := Finset.card_pos.mp (hown T hT ▸ hd)
  have hex : ∃! u, u ∈ own.disjSum other ∧ Sum.elim id g u = T := by
    refine ⟨Sum.inl T, by simpa, ?_⟩
    rintro (s|i) hh
    · simp_all
    · exact (haway i (by simpa using hh.1) hh.2).elim
  obtain ⟨X,Y,hXY⟩ := nonconstant (own.disjSum other) (Sum.elim id g) T hne hex
  exact ⟨X,Y, by simpa [Finset.sum_disjSum] using hXY⟩

end LiuBlocks.Polynomial
namespace LiuBlocks.Polynomial
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
def deps (B : α → Finset ℤ) (z : ℤ) := Finset.univ.filter (fun i => z ∈ B i)
def support (B : α → Finset ℤ) (S : Finset ℤ) := S.biUnion (deps B)
def fullCube (base : Finset ℤ) (B : α → Finset ℤ) := base ∪ Finset.univ.biUnion B

theorem dep_card (B : α → Finset ℤ) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (S : Finset ℤ) : (support B S).card ≤ S.card := by
  calc
    _ ≤ ∑ z ∈ S, (deps B z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, 1 := Finset.sum_le_sum (fun z _ => Finset.card_le_one.mpr (by
      intro i hi j hj
      by_contra h
      exact Finset.disjoint_left.mp (dis h) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2))
    _ = S.card := by simp

theorem cube_as_filter (base : Finset ℤ) (B : α → Finset ℤ)
    (db : ∀ i, Disjoint base (B i)) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (X : Finset α) :
    base ∪ X.biUnion B = (fullCube base B).filter (fun z => deps B z ⊆ X) := by
  ext z
  simp only [fullCube,Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Finset.mem_filter, deps,Finset.subset_iff]
  constructor
  · rintro (hz|⟨i,hi,hiz⟩)
    · exact ⟨Or.inl hz,fun j hj => (Finset.disjoint_left.mp (db j) hz hj).elim⟩
    · refine ⟨Or.inr ⟨i,hiz⟩,fun j hj => ?_⟩
      by_cases he : j=i
      · simpa [he] using hi
      · exact (Finset.disjoint_left.mp (dis he) hj hiz).elim
  · rintro ⟨hz,sub⟩
    rcases hz with hz | ⟨i,hi⟩
    · exact Or.inl hz
    · exact Or.inr ⟨i,sub (by simpa using hi),hi⟩

theorem cube_term (base : Finset ℤ) (B : α → Finset ℤ)
    (db : ∀ i, Disjoint base (B i)) (dis : Pairwise fun i j => Disjoint (B i) (B j))
    (S : Finset ℤ) (X : Finset α) :
    value S (base ∪ X.biUnion B) =
      if S ⊆ fullCube base B then value (support B S) X else 0 := by
  rw [cube_as_filter base B db dis]
  exact pullback _ _ _ _

theorem support_pivot {A : Finset ℤ} {B : {z // z ∈ A} → Finset ℤ}
    (ha : ∀ i, B i ∩ A = {i.val}) {S : Finset ℤ} (hs : S ⊆ A) :
    (support B S).image Subtype.val = S := by
  ext z
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨w,hw,hwi⟩ := Finset.mem_biUnion.mp hi
    have hh : w ∈ B i ∩ A := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hwi).2,hs hw⟩
    rw [ha i,Finset.mem_singleton] at hh
    simpa [← hh] using hw
  · intro hz
    let i : {z // z ∈ A} := ⟨z,hs hz⟩
    have hi : i.val ∈ B i ∩ A := by rw [ha i];simp
    exact Finset.mem_image.mpr ⟨i,Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_inter.mp hi).1⟩⟩,rfl⟩

theorem support_earlier {A : Finset ℤ} {B : {z // z ∈ A} → Finset ℤ}
    (ha : ∀ i, IsLeast (↑(B i) : Set ℤ) i.val) {S : Finset ℤ}
    (hs : ∀ z ∈ S, ∀ i ∈ A, z < i) : support B S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨z,hz,hzi⟩ := Finset.mem_biUnion.mp hi
  exact (not_le_of_gt (hs z hz i i.property)) ((ha i).2 (Finset.mem_filter.mp hzi).2)

end LiuBlocks.Polynomial
namespace LiuBlocks.Polynomial
open Finset
variable {n : ℕ} {ι : Type*}

/-- A sufficient criterion for an explicit, parity-defined coloring on ordered
blocks. Each marked support is a monomial in the point indicators.
Degrees weakly decrease from block to block. Each block has more marks than
the later blocks of the same degree combined. -/
theorem criterion (A : Fin n → Finset ℤ)
    (ord : ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y)
    (P : Finset ι) (group : ι → Fin n) (mon : ι → Finset ℤ) (d : Fin n → ℕ)
    (hpos : ∀ k, 0 < d k) (hdeg : Antitone d)
    (hsub : ∀ i ∈ P, mon i ⊆ A (group i)) (hcard : ∀ i ∈ P, (mon i).card = d (group i))
    (hdist : ∀ i ∈ P, ∀ j ∈ P, group i = group j → mon i = mon j → i=j)
    (larger : ∀ k, (P.filter (fun i => k < group i ∧ d (group i) = d k)).card <
      (P.filter (fun i => group i = k)).card) :
    ∃ color : Finset ℤ → Bool,
      ∀ (k : Fin n) (base : Finset ℤ) (B : {x : ℤ // x ∈ A k} → Finset ℤ),
        (∀ x, Disjoint base (B x)) → Pairwise (fun x y => Disjoint (B x) (B y)) →
        (∀ x, B x ∩ A k = {x.val} ∧ IsLeast (↑(B x) : Set ℤ) x.val) →
        ∃ I J : Finset {x : ℤ // x ∈ A k},
          color (base ∪ I.biUnion B) ≠ color (base ∪ J.biUnion B) := by
  classical
  let bit : ZMod 2 → Bool := fun a => decide (a=0)
  have hinj : Function.Injective bit := by decide
  refine ⟨fun X => bit (∑ i ∈ P, value (mon i) X),?_⟩
  intro k base B db dis anchor
  let own := P.filter (fun i => group i=k)
  let later := P.filter (fun i => k < group i ∧ d (group i) = d k)
  let live := P.filter (fun i => mon i ⊆ fullCube base B)
  let reduced := fun i => support B (mon i)
  have project (i) (hi : i ∈ own) : (reduced i).image Subtype.val = mon i := by
    have hs := hsub i (Finset.mem_filter.mp hi).1
    rw [(Finset.mem_filter.mp hi).2] at hs
    exact support_pivot (fun x => (anchor x).1) hs
  have hprojection : Set.InjOn reduced (↑own) := by
    intro i hi j hj eqr
    apply hdist i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    rw [← project i hi,← project j hj,eqr]
  have missing : ¬ own.image reduced ⊆ later.image reduced := by
    intro sub
    have h := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_image_of_injOn hprojection] at h
    exact (Nat.not_lt.mpr h) (larger k)
  obtain ⟨T,hT,hnone⟩ := Finset.not_subset.mp missing
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT
  obtain ⟨hpP,hpk⟩ := Finset.mem_filter.mp hp
  have hprec : (reduced p).card = d k := by
    have eqc := congrArg Finset.card (project p hp)
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard p hpP,hpk] at eqc
    exact eqc
  have hne : (reduced p).Nonempty := Finset.card_pos.mp (hprec ▸ hpos k)
  have hplive : p ∈ live := by
    apply Finset.mem_filter.mpr
    refine ⟨hpP,fun z hz => ?_⟩
    have hzA := hsub p hpP hz
    rw [hpk] at hzA
    let x : {t // t ∈ A k} := ⟨z,hzA⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,(anchor x).2.1⟩)
  have unique : ∃! i, i ∈ live ∧ reduced i = reduced p := by
    refine ⟨p,⟨hplive,rfl⟩,?_⟩
    rintro i ⟨hi,eqr⟩
    have hiP := (Finset.mem_filter.mp hi).1
    rcases lt_trichotomy (group i) k with he|he|he
    · have hz : reduced i = ∅ := support_earlier (fun x => (anchor x).2)
        (fun z hz y hy => ord _ _ he z (hsub i hiP hz) y hy)
      rw [← eqr,hz] at hne
      exact (Finset.not_nonempty_empty hne).elim
    · exact hprojection (Finset.mem_filter.mpr ⟨hiP,he⟩) hp eqr
    · have hle : (reduced i).card ≤ (mon i).card := dep_card B dis _
      rw [eqr,hprec,hcard i hiP] at hle
      exact (hnone (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
        ⟨hiP,he,le_antisymm (hdeg he.le) hle⟩,eqr⟩)).elim
  obtain ⟨I,J,hIJ⟩ := nonconstant live reduced (reduced p) hne unique
  have eval (X) : (∑ i ∈ P, value (mon i) (base ∪ X.biUnion B)) =
      ∑ i ∈ live, value (reduced i) X := by
    simp_rw [cube_term base B db dis]
    exact (Finset.sum_filter _ _).symm
  refine ⟨I,J,?_⟩
  change bit _ ≠ bit _
  exact fun e => hIJ ((eval I).symm.trans ((hinj e).trans (eval J)))

end LiuBlocks.Polynomial
namespace LiuBlocks.Polynomial
open Finset

/-- Size-only polynomial criterion for Liu's exact ordered-block property. -/
theorem numeric {n : ℕ} (a d w : Fin n → ℕ) (hpos : ∀ k, 0 < d k)
    (hdeg : ∀ i j, i ≤ j → d j ≤ d i)
    (hcap : ∀ k, w k ≤ (a k).choose (d k))
    (hmore : ∀ k, (∑ j : Fin n, if k < j ∧ d j = d k then w j else 0) < w k) :
    BlockProp a := by
  classical
  intro A sizes ord
  have capacity (k) : w k ≤ ((A k).powersetCard (d k)).card := by
    rw [Finset.card_powersetCard,sizes]; exact hcap k
  choose Q sub cc using fun k => Finset.exists_subset_card_eq (capacity k)
  let P : Finset (Σ _ : Fin n, Finset ℤ) := Finset.univ.sigma Q
  have all (i : Σ _ : Fin n, Finset ℤ) (hi : i ∈ P) : i.2 ⊆ A i.1 ∧ i.2.card = d i.1 :=
    Finset.mem_powersetCard.mp (sub i.1 (Finset.mem_sigma.mp hi).2)
  have count (pr : Fin n → Prop) [DecidablePred pr] :
      (P.filter (fun i => pr i.1)).card = ∑ j, if pr j then w j else 0 := by
    unfold P
    rw [Finset.filter_sigma,Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hp : pr j <;> simp [hp,cc]
  have more (k) : (P.filter (fun i => k < i.1 ∧ d i.1 = d k)).card <
      (P.filter (fun i => i.1 = k)).card := by
    rw [count (fun j => k < j ∧ d j = d k),count (fun j => j = k)]
    simpa using hmore k
  obtain ⟨c,hc⟩ := criterion A ord P Sigma.fst Sigma.snd d hpos (fun _ _ h => hdeg _ _ h)
    (fun i hi => (all i hi).1) (fun i hi => (all i hi).2)
    (fun ⟨i,s⟩ _ ⟨j,t⟩ _ e f => by change i=j at e; change s=t at f; subst j; subst t; rfl) more
  exact ⟨c,fun k base B _ _ db dis anchor => hc k base B db dis anchor⟩

theorem simple3221 : BlockProp ![3,2,2,1] :=
  numeric _ ![3,2,1,1] ![1,1,2,1] (by decide) (by decide) (by decide) (by decide)

theorem five_threes : BlockProp (fun _ : Fin 5 => 3) :=
  numeric _ ![3,2,2,1,1] ![1,2,1,2,1] (by decide) (by decide) (by decide) (by decide)

theorem ten_fours : BlockProp (fun _ : Fin 10 => 4) :=
  numeric _ ![4,3,3,3,2,2,2,1,1,1] ![1,4,2,1,4,2,1,4,2,1]
    (by decide) (by decide) (by decide) (by decide)

end LiuBlocks.Polynomial
#print axioms LiuBlocks.Polynomial.numeric
#print axioms LiuBlocks.Polynomial.simple3221
#print axioms LiuBlocks.Polynomial.five_threes
#print axioms LiuBlocks.Polynomial.ten_fours
