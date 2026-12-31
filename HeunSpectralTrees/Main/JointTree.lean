module

public import HeunSpectralTrees.Main.ArmTree
public import HeunSpectralTrees.Periods.JointTest
public import HeunSpectralTrees.Periods.JointBranch

/-! # Combining selection, the finite tree and the exterior characterization -/

@[expose] public noncomputable section
namespace HeunSpectralTrees
open Geometry Selection Periods Polynomial MeasureTheory ProbabilityTheory Filter Topology
open Bornology Metric Operator Planar Transfer Set

variable {k : ℕ} (A : Operator k)

theorem Planar.Piece.ordinary_point {Q : ℂ[X]} {μ : Measure ℂ} {V s : Set ℂ}
    (e : Piece k Q μ V s) {t : ℂ} (ht : t ∈ s) : ordinaryPoint k Q t := by
  obtain ⟨x,hx,rfl⟩ := e.arc.le ht
  obtain ⟨_,_,hp,_⟩ := e.g.star.pairs e.i
  have h := hp x ⟨e.ha.1.1.trans_lt hx.1,(hx.2.trans_le e.hb.1.2).trans e.g.cut.2⟩
  refine ⟨h.regular,⟨_,_,h.left,h.right,h.ne⟩,?_⟩
  intro γ δ η hγ hδ hη hn
  rcases h.exhaust _ hγ with rfl|rfl <;> rcases h.exhaust _ hδ with rfl|rfl
  · exact (hn rfl).elim
  · exact h.exhaust _ hη
  · exact (h.exhaust _ hη).symm
  · exact (hn rfl).elim

set_option maxHeartbeats 700000 in
theorem selection_with_tree (hk : 3 ≤ k)
    (hn : ¬ Collinear ℝ ((A.Q k).roots.toFinset : Set ℂ))
    (hc : IsPreconnected {x ∈ oneRayDomain k | (monicPolynomial x.1).Separable})
    (hf : FullOrientation k)
    (hr : ∀ ξ, (A.Q k).eval ξ = 0 →
      ∃ d r z θ, ArmChart k (A.Q k) ξ d r z θ ∧ d = Nat.card (LocalRay k (A.Q k) ξ)) :
    ∃ μ : ProbabilityMeasure ℂ, ∃ V : Set ℂ, EmbeddedTree k (A.Q k) μ V ∧
      Tendsto A.spectralMeasure atTop (𝓝 μ) ∧
      Tendsto (fun i => hausdorffDist ((A.spectralRoots i).toFinset : Set ℂ)
        (spectralTree k (A.Q k))) atTop (𝓝 0) ∧
      logKernel μ = (fun t => metricHeight k (A.Q k) t - heightConstant k) ∧
      Continuous (logKernel μ) ∧ NullSingletonClass (μ : Measure ℂ) ∧
      (∀ z, Integrable (fun x => Real.log ‖z-x‖) (μ : Measure ℂ)) ∧
      (μ : Measure ℂ).support = spectralTree k (A.Q k) ∧
      (μ : Measure ℂ).support ⊆ convexHull ℝ ((A.Q k).rootSet ℂ) ∧
      IsCompact (μ : Measure ℂ).support ∧ dimH (μ : Measure ℂ).support ≤ 1 ∧
      volume (μ : Measure ℂ).support = 0 ∧ admissible k (A.Q k) μ ∧
      solvesExterior k (A.Q k) μ ∧
      auxiliaryLocus k (A.Q k) = (μ : Measure ℂ).support ∧
      recoverPolynomial k (fun m => ∫ z, z^m ∂(μ : Measure ℂ)) = A.Q k ∧
      (∀ a, (A.Q k).IsRoot a → ((A.translate a).Q k).IsRoot 0 ∧
        ∃ κ : Kernel ℝ ℂ, ∃ _h : IsMarkovKernel κ, FrozenLimits (A.translate a) κ ∧
          IsCompact (κ ∘ₘ mixingMeasure).support ∧
          ∀ z : ℂ, ¬ IsBounded (connectedComponentIn
            ((μ.map (· - a) : Measure ℂ).support ∪ (κ ∘ₘ mixingMeasure).support)ᶜ z) →
            logKernel (μ.map (· - a)) z = logKernel (κ ∘ₘ mixingMeasure) z) ∧
      (∀ ρ : Measure ℂ, admissible k (A.Q k) ρ ∧ solvesExterior k (A.Q k) ρ ↔
        ρ = (μ : Measure ℂ)) ∧
      (∀ B : ℕ → Operator k, CoefficientsTendsto B A →
        ∀ N : ℕ → ℕ, Tendsto N atTop atTop →
        Tendsto (fun i => (B i).spectralMeasure (N i)) atTop (𝓝 μ)) ∧
      ∃ ν : ProbabilityMeasure ℂ, ν ≠ μ ∧ (ν : Measure ℂ).support =
        convexHull ℝ ((A.Q k).rootSet ℂ) ∧ (ν : Measure ℂ) ≪ volume ∧
        solvesExterior k (A.Q k) ν ∧
        ∀ᶠ z in cobounded ℂ, cauchy ν z = cauchy μ z := by
  have hk' : 1 < k := by omega
  obtain ⟨μ,hw,hh,he,hu,h₀,hi,ht,hs,hK,hD,hz,ha,hP,hL,hR,hF,hν⟩ :=
    spectral_consequences A hk' hn hc
  have hm := multiplicity_lt_order A.degree_top hn
  obtain ⟨V,hT⟩ := tree_of_charts hk A.degree_top A.monic hm hK ht (congrFun he) hf hr
  obtain ⟨ρ,hρ,_,_,huniq,hvary⟩ := noncollinear_uniqueness A hk' hn hc hT.complement
  have hρμ : ρ = μ := tendsto_nhds_unique hρ hw
  subst ρ
  exact ⟨μ,V,hT,hw,hh,he,hu,h₀,hi,ht,hs,hK,hD,hz,ha,hP,hL,hR,hF,huniq,hvary,hν⟩

end HeunSpectralTrees
