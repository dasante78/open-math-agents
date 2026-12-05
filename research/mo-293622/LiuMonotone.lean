import LiuBlocks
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
