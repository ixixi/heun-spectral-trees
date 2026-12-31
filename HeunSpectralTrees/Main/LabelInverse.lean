module

public import HeunSpectralTrees.Main.LabelDerivative

/-! # Local inverse at a simple polynomial and restriction to complex lines -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Filter Topology Polynomial

variable {k : ℕ} {p x : JointPoint k}

theorem inverse_of_simple_labels (hi : Function.Injective p.1) :
    ∃ G : JointPoint k → JointPoint k, G (jointOfRoots p) = p ∧
      AnalyticAt ℂ G (jointOfRoots p) ∧
      ∀ᶠ q in 𝓝 (jointOfRoots p), jointOfRoots (G q) = q := by
  let L := (fderiv ℂ jointOfRoots p).toLinearMap
  let e := (LinearEquiv.ofBijective L (bijective_joint_derivative hi)).toContinuousLinearEquiv
  have hf : HasStrictFDerivAt jointOfRoots e.toContinuousLinearMap p :=
    (analyticAt_jointOfRoots p).hasStrictFDerivAt
  let R := hf.toOpenPartialHomeomorph jointOfRoots
  have hp : p ∈ R.source := hf.mem_toOpenPartialHomeomorph_source
  refine ⟨R.symm,R.left_inv hp,?_,?_⟩
  · exact R.analyticAt_symm' (i:=e) hp (analyticAt_jointOfRoots p) rfl
  · filter_upwards [R.open_target.mem_nhds (R.map_source hp)] with q hq
    exact R.right_inv hq

theorem label_to_coefficient {F : JointPoint k → ℝ} (hi : Function.Injective p.1)
    (h : ∃ f : JointPoint k → ℂ, ∀ᶠ y in 𝓝 p,
      DifferentiableAt ℂ f y ∧ F (jointOfRoots y) = (f y).re) :
    ∃ f : JointPoint k → ℂ, ∀ᶠ x in 𝓝 (jointOfRoots p),
      DifferentiableAt ℂ f x ∧ F x = (f x).re := by
  obtain ⟨G,hG,hA,hR⟩ := inverse_of_simple_labels hi
  obtain ⟨f,hf⟩ := h
  have ht := hA.continuousAt.tendsto
  rw [hG] at ht
  refine ⟨f ∘ G,?_⟩
  filter_upwards [ht.eventually hf,hR,hA.eventually_analyticAt] with y hy hr ha
  exact ⟨hy.1.comp y ha.differentiableAt,(congrArg F hr).symm.trans hy.2⟩

theorem analytic_along_line {F : JointPoint k → ℝ}
    (h : ∃ f : JointPoint k → ℂ, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y ∧ F y = (f y).re)
    (a b : JointPoint k) (z : ℂ) (hz : x = a + z • b) :
    AnalyticAt ℝ (fun s : ℂ => F (a+s • b)) z := by
  obtain ⟨f,hf⟩ := h
  let l := fun s : ℂ => a + s • b
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have ht : Tendsto l (𝓝 z) (𝓝 x) := hz.symm ▸ hl.continuous.tendsto z
  have ha : AnalyticAt ℂ (f ∘ l) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((ht.eventually hf).mono fun s hs => hs.1.comp s (hl s))
  refine ((Complex.reCLM.analyticAt _).comp (ha.restrictScalars (𝕜:=ℝ))).congr ?_
  filter_upwards [ht.eventually hf] with s hs
  exact hs.2.symm

end HeunSpectralTrees
