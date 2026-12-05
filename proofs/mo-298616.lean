import OMAStatements.S_mo_298616

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hs hm hg hn β a c d p q M v f
  have I {g : ℝ → ℝ} (h : Continuous g) (x : ℝ) :=
    (h.integral_hasStrictDerivAt a x).hasDerivAt
  have hσ (x) : σ x ^ 2 ≠ 0 := pow_ne_zero _ (hn x)
  have hp : Continuous p := by dsimp [p]; fun_prop (disch := assumption)
  have hq : Continuous q := by dsimp [q]; fun_prop (disch := assumption)
  have hM (x) : HasDerivAt M (M x * p x) x := (I hp x).exp
  have hMc : Continuous M := continuous_iff_continuousAt.2 fun x => (hM x).continuousAt
  have hnM (x) : M x ≠ 0 := Real.exp_ne_zero _
  have hv (x) : HasDerivAt v (q x - p x * v x) x := by
    convert (((I (hMc.mul hq) x).const_add d).div (hM x) (hnM x)) using 1 <;> try rfl
    simp only [v, Pi.mul_apply]
    field_simp [hnM x]
  have hc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have hf : deriv f = v := funext fun x => ((I hc x).const_add c).deriv
  refine ⟨by simp [f], by simp [hf, v, M], fun x => ?_⟩
  rw [hf, (hv x).deriv]
  dsimp [p, q]
  field_simp [hn x]
  ring
