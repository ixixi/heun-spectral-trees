module

public import HeunSpectralTrees.Selection.CountsMoving
public import HeunSpectralTrees.Geometry.EndExtension
public import HeunSpectralTrees.Geometry.Motion
public import HeunSpectralTrees.WidthClosure.Embedding

/-!
# Joint inverse of the end chart and normalized outgoing lines
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {p : Marked k} {P G : Marked k × ℂ → ℂ} {A : Marked k → ℝ → ℂ}
    {s r ρ : ℝ}

def MotionEnd (p : Marked k) (P G : Marked k × ℂ → ℂ) (r ρ : ℝ) : Prop :=
  0 < r ∧ 0 < ρ ∧ AnalyticAt ℂ P (p,0) ∧
  AnalyticAt ℂ G (p,0) ∧
  (∀ᶠ q in 𝓝 p, EndPatch k (rootPolynomial q.1) q.2
    (fun z ↦ P (q,z)) (fun z ↦ G (q,z)) r ρ)

theorem MotionEnd.of_patch (hr : 0 < r) (hρ : 0 < ρ)
    (hP : ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
      HasDerivAt (fun z ↦ P (q.1,z))
        (dslope (Geometry.endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2)
    (he : ∀ᶠ q in 𝓝 p, EndPatch k (rootPolynomial q.1) q.2
      (fun z ↦ P (q,z)) (fun z ↦ G (q,z)) r ρ) : MotionEnd p P G r ρ := by
  refine ⟨hr,hρ,hP.self_of_nhds.1,?_,he⟩
  let F := fun q : Marked k × ℂ ↦ q.2 * Complex.exp (P q)
  have hf : AnalyticAt ℂ F (p,0) :=
    ((ContinuousLinearMap.snd ℂ (Marked k) ℂ).analyticAt _).mul hP.self_of_nhds.1.cexp'
  have hz : F (p,0) = 0 := zero_mul _
  have hen : deriv (fun z ↦ F (p,z)) 0 ≠ 0 := by
    change deriv (endMap (fun z ↦ P (p,z))) 0 ≠ 0
    have hd := endMap_deriv (monic_rootPolynomial p.1) hP.self_of_nhds.2
    exact hd.deriv.trans_ne (mul_ne_zero (Complex.exp_ne_zero _)
      ((Geometry.endFactor_zero k (monic_rootPolynomial _) _).trans_ne one_ne_zero))
  obtain ⟨H,h₀,hH,_,hfh⟩ := analytic_chart_inverse hf hen
  rw [hz] at h₀ hH hfh
  apply hH.congr
  have ht : Tendsto H (𝓝 (p,0)) (𝓝 0) := by simpa only [h₀] using hH.continuousAt.tendsto
  filter_upwards [hfh,ht.eventually (ball_mem_nhds _ hr),
    (continuous_fst.tendsto (p,(0:ℂ))).eventually he] with q hq hq' h'
  have h := (h'.2.2.1 _ hq').2.2.1
  change G (q.1,F (q.1,H q)) = H q at h
  rw [hq] at h
  exact h.symm

theorem motion_end (p : Marked k) : ∃ P G r ρ, MotionEnd p P G r ρ := by
  obtain ⟨P,G,r,ρ,hr,hρ,_,hP,he⟩ := end_patch p
  exact ⟨P,G,r,ρ,MotionEnd.of_patch hr hρ hP he⟩

def outgoing (G : Marked k × ℂ → ℂ) (c : Marked k → ℂ) (q : Marked k) (u : ℝ) : ℂ :=
  (G (q,c q / (Real.exp u:ℂ)))⁻¹

variable {c : Marked k → ℂ}

theorem MotionEnd.outgoing_limit (h : MotionEnd p P G r ρ)
    (hc : ContinuousAt c p) (hn : c p ≠ 0) :
    Tendsto (fun u : Marked k × ℝ ↦ outgoing G c u.1 u.2 / (Real.exp u.2:ℂ))
      (𝓝 p ×ˢ atTop) (𝓝 (c p)⁻¹) := by
  let L := (𝓝 p ×ˢ (atTop : Filter ℝ))
  have h₁ : Tendsto Prod.fst L (𝓝 p) := tendsto_fst
  have h₂ : Tendsto Prod.snd L atTop := tendsto_snd
  have ht := hc.tendsto.comp h₁
  have hu : Tendsto (fun u : Marked k × ℝ ↦ c u.1 / (Real.exp u.2:ℂ)) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact ht.norm.div_atTop (Real.tendsto_exp_atTop.comp h₂)
  have h₀ := h.2.2.2.2.self_of_nhds
  have hg := h.2.2.2.1.continuousAt.tendsto.comp (h₁.prodMk_nhds hu)
  rw [show G (p,0) = 0 from h₀.2.1] at hg
  have hv := h.2.2.1.continuousAt.tendsto.comp (h₁.prodMk_nhds hg)
  rw [show P (p,0) = 0 from h₀.1] at hv
  have hd := (Complex.continuous_exp.continuousAt.tendsto.comp hv).div ht hn
  rw [Complex.exp_zero,one_div] at hd
  apply hd.congr'
  filter_upwards [h₁.eventually h.2.2.2.2,hu.eventually (ball_mem_nhds _ h.2.1),
    ht.eventually_ne hn] with u he hz hd
  let w := c u.1 / (Real.exp u.2:ℂ)
  change c u.1 ≠ 0 at hd
  have he' := Complex.ofReal_ne_zero.mpr (Real.exp_pos u.2).ne'
  have hi := he.inverse_ne_zero hz (div_ne_zero hd he')
  have hh := (he.2.2.2 _ hz).2.1
  change G (u.1,w) * Complex.exp (P (u.1,G (u.1,w))) = c u.1 / (Real.exp u.2:ℂ) at hh
  change G (u.1,w) ≠ 0 at hi
  change Complex.exp (P (u.1,G (u.1,w))) / c u.1 = (G (u.1,w))⁻¹ / (Real.exp u.2:ℂ)
  rw [div_eq_div_iff hd he']
  field_simp
  field_simp at hh
  linear_combination hh

end HeunSpectralTrees.Selection
