module

public import HeunSpectralTrees.Geometry.JointRegular

/-! # Simultaneous chart control in a neighborhood of a time -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {s : ℝ}

theorem uniform_ray_window (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s)
    {P : Marked k × ℂ → Prop} (h : ∀ᶠ q in 𝓝 (p,γ s), P q) :
    ∃ r > (0:ℝ), ∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 →
      ∀ t ∈ ball s r, 0 < t ∧ P (q.1,q.2 t) := by
  let W := {q : Marked k × (ℝ → ℂ) | RayAt q.1 q.2}
  let L := (𝓝[W] (p,γ)) ×ˢ (𝓝 s)
  let X := fun q : (Marked k × (ℝ → ℂ)) × ℝ => q.1.1.1
  let T := fun q : (Marked k × (ℝ → ℂ)) × ℝ => q.1.1.2
  let G := fun q : (Marked k × (ℝ → ℂ)) × ℝ => q.1.2
  have hu : Tendsto Prod.fst L (𝓝 (p,γ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have ht : Tendsto Prod.snd L (𝓝 s) := tendsto_snd
  have hp : Tendsto (fun q => q.1.1) L (𝓝 p) := (continuous_fst.tendsto _).comp hu
  have hX : Tendsto X L (𝓝 p.1) := (continuous_fst.tendsto _).comp hp
  have hT : Tendsto T L (𝓝 p.2) := (continuous_snd.tendsto _).comp hp
  have hG : Tendsto G L (𝓝 γ) := (continuous_snd.tendsto _).comp hu
  have hr : ∀ᶠ q in L, IsShortestRay k (rootPolynomial (X q)) (T q) (G q) :=
    (show Tendsto Prod.fst L (𝓝[W] (p,γ)) from tendsto_fst).eventually
      (show ∀ᶠ q in 𝓝[W] (p,γ), q ∈ W from self_mem_nhdsWithin)
  have he := moving_ray_eval hk hm hX hT hG hr ht
  have hv := (ht.eventually (lt_mem_nhds hs)).and ((hp.prodMk_nhds he).eventually h)
  obtain ⟨U,hU,V,hV,h₀⟩ := eventually_prod_iff.mp hv
  obtain ⟨r,hr,hr'⟩ := eventually_nhds_iff_ball.mp hV
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hU] with q hq hδ t ht'
  exact h₀ (hq hδ) (hr' _ ht')

theorem regular_window (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k) (hs : 0 < s) :
    ∃ (U G : Marked k × ℂ → ℂ) (r ρ : ℝ), 0 < r ∧ 0 < ρ ∧
      (∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 → ∀ t ∈ ball s r,
        0 < t ∧ AnalyticAt ℂ U (q.1,q.2 t) ∧ G (q.1,U (q.1,q.2 t)) = q.2 t ∧
        U (q.1,q.2 t) ∈ ball (0:ℂ) ρ ∧
        (∀ᶠ u in 𝓝 (q.1,q.2 t), G (u.1,U u) = u.2 ∧ AnalyticAt ℂ U u ∧
          deriv (fun w => U (u.1,w)) u.2^k = (u.2-u.1.2)/(rootPolynomial u.1.1).eval u.2) ∧
        deriv (fun z => U (q.1,z)) (q.2 t)^k =
          (q.2 t-q.1.2)/(rootPolynomial q.1.1).eval (q.2 t)) ∧
      ∀ᶠ q in 𝓝 p, ∀ z ∈ ball (0:ℂ) ρ, AnalyticAt ℂ G (q,z) ∧ U (q,G (q,z)) = z ∧
        density k (rootPolynomial q.1) q.2 (G (q,z)) * ‖deriv (fun w => G (q,w)) z‖ = 1 := by
  obtain ⟨ht,hq⟩ := hγ.regular hk (natDegree_rootPolynomial p.1) hm hs
  obtain ⟨U,G,h₀,hU,hG⟩ := regular_patch (p := p) hk ht hq
  rw [nhds_prod_eq] at hG
  obtain ⟨V,hV,B,hB,h⟩ := eventually_prod_iff.mp hG
  obtain ⟨ρ,hρ,hρ'⟩ := eventually_nhds_iff_ball.mp hB
  have hu : Tendsto U (𝓝 (p,γ s)) (𝓝 0) := by
    rw [← h₀]
    exact hU.self_of_nhds.1.continuousAt
  obtain ⟨r,hr,h'⟩ := uniform_ray_window (γ := γ) hk hm hs
    (hU.and ((hu.eventually (ball_mem_nhds _ hρ)).and (eventually_eventually_nhds.mpr hU)))
  refine ⟨U,G,r,ρ,hr,hρ,?_,?_⟩
  · filter_upwards [h'] with q hq hh x hx
    obtain ⟨h₁,⟨h₂,h₃,h₄⟩,h₅,h₆⟩ := hq hh x hx
    exact ⟨h₁,h₂,h₃,h₅,h₆.mono fun _ hv => ⟨hv.2.1,hv.1,hv.2.2⟩,h₄⟩
  · filter_upwards [hV] with q hh z hz
    exact h hh (hρ' z hz)

end HeunSpectralTrees.Geometry
