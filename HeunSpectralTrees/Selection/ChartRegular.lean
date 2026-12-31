module

public import HeunSpectralTrees.Selection.ChartAuxiliary
public import HeunSpectralTrees.Selection.ChartAscent
public import HeunSpectralTrees.Geometry.Inverse

/-!
# The metric Lipschitz bound at every ordinary point
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Complex Polynomial
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {t z : ℂ} {μ : ProbabilityMeasure ℂ}

theorem auxiliary_regular (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (ht : z ≠ t) (hq : Q.eval z ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ContinuousAt (regularValue μ) z ∧
    ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z),
      dist (regularValue μ p.1) (regularValue μ p.2) ≤ distanceTo k Q t p.1 {p.2} := by
  obtain ⟨r,w,hr,hw₀,hw,hi,hf,hq',_,F,hF₀,_,hF⟩ := regular_inverse hk ht hq
  obtain ⟨B,c,hB,_,hmax⟩ := auxiliary_envelope hk isOpen_ball (convex_ball 0 r) hw hi hq' hf hs he
  have hL : LipschitzOnWith 1 (regularValue μ ∘ w) (ball 0 r) :=
    envelope_lipschitz (fun a ha ↦ norm_eq_one_of_pow_eq_one (hB ha) hk.ne') hmax
  have hfc := hF.self_of_nhds.2.2.1.continuousAt
  have hdist := flat_distance hk hd hm (hF.mono fun _ h ↦ h.2.2.1)
  constructor
  · have hc := (hL.continuousOn _ hF.self_of_nhds.1).continuousAt
      (isOpen_ball.mem_nhds hF.self_of_nhds.1)
    refine (hc.comp hfc).congr ?_
    filter_upwards [hF] with x hx
    simp only [Function.comp_apply,hx.2.1]
  filter_upwards [hdist,continuous_fst.continuousAt.eventually hF,
    continuous_snd.continuousAt.eventually hF] with p hp hp₁ hp₂
  have h := hL.dist_le_mul _ hp₁.1 _ hp₂.1
  simp only [Function.comp_apply,hp₁.2.1,hp₂.2.1,NNReal.coe_one,one_mul] at h
  rwa [hp,← dist_eq_norm,dist_comm (F p.2)]

end HeunSpectralTrees.Selection
