module

public import HeunSpectralTrees.Geometry.LocalLabel
public import HeunSpectralTrees.Geometry.RayCompact

/-! # Continuous directions on the unique-ray locus -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {a : ℂ} {γ : ℝ → ℂ} {g : ℂ → ℂ} {τ : ℝ}
variable {G : ℂ → ℝ → ℂ}

theorem continuousAt_unique_ray (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (h : ∀ z, IsShortestRay k Q z (G z)) (hn : ¬ IsTie k Q a) :
    ContinuousAt G a := by
  apply tendsto_nhds.mpr
  intro V ho hv
  have hh : ∀ γ, IsShortestRay k Q a γ → (a,γ) ∈ Prod.snd ⁻¹' V := by
    intro γ hγ
    have he : γ = G a := by_contra fun hne => hn ⟨γ,G a,hγ,h a,hne⟩
    exact he.symm ▸ hv
  exact (eventually_shortestRay_mem hk hd hQ hm (ho.preimage continuous_snd) hh).mono
    fun z hz => hz _ (h z)

def departureCoefficient (k : ℕ) (a : ℂ) (γ : ℝ → ℂ) : ℂ :=
  limUnder (𝓝[>] 0) (scaledPosition k a γ)

theorem IsShortestRay.coefficient_eq (hγ : IsShortestRay k Q a γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval a ≠ 0) (hτ : 0 < τ)
    (hg : (coneExponent k:ℂ)^k * Q.eval a ∈ rootChart (k+1) g)
    (h : ∀ r ∈ Ioc 0 τ, scaledPosition k a γ r ^ (k+1) ∈ rootChart (k+1) g) :
    departureCoefficient k a γ =
      branchLabel k g (scaledPosition k a γ τ) * g ((coneExponent k:ℂ)^k * Q.eval a) := by
  obtain ⟨b,_,hb,hx⟩ := hγ.departure_coefficient hk hd hQ hm hq
  have hx' : Tendsto (scaledPosition k a γ) (𝓝[>] 0) (𝓝 b) := hx
  have h₁ : b^(k+1) ∈ rootChart (k+1) g := hb.symm ▸ hg
  have h₂ : branchLabel k g b = branchLabel k g (scaledPosition k a γ τ) := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((continuousAt_branchLabel h₁).tendsto.comp hx') tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
    exact hγ.constant_branchLabel h ⟨hs.1,hs.2.le⟩
  rw [departureCoefficient,hx'.limUnder_eq,← h₂,branchLabel,hb,div_mul_cancel₀ _ hg.2.2]

theorem continuousAt_coefficient (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (h : ∀ z, IsShortestRay k Q z (G z)) (hq : Q.eval a ≠ 0) (hn : ¬ IsTie k Q a) :
    ContinuousAt (fun z => departureCoefficient k z (G z)) a := by
  have hc := continuousAt_unique_ray hk hd hQ hm h hn
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ hξ
  obtain ⟨g,s,hs,hg⟩ := common_departure_chart hk
    (show ∀ z, (rootPolynomial ξ).rootMultiplicity z < k from he.symm ▸ hm)
    (show (rootPolynomial ξ).eval a ≠ 0 from he.symm ▸ hq)
  have ht : Tendsto (fun z => (ξ,z)) (𝓝 a) (𝓝 (ξ,a)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  have hnear := ht.eventually hg
  simp only [he] at hnear
  have h₁ := hnear.self_of_nhds
  have hX : ContinuousAt (fun z => scaledPosition k z (G z) s) a :=
    (((continuous_apply s).continuousAt.comp hc).sub continuousAt_id).div_const _
  have hY : ContinuousAt (fun z => g ((coneExponent k:ℂ)^k * Q.eval z)) a :=
    h₁.1.1.continuousAt.comp' (f := fun z => (coneExponent k:ℂ)^k * Q.eval z)
      (continuousAt_const.mul Q.continuous.continuousAt)
  have hl := continuousAt_branchLabel (h₁.2 _ (h a) s (right_mem_Ioc.mpr hs))
  apply ((hl.comp' (f := fun z => scaledPosition k z (G z) s) hX).mul hY).congr_of_eventuallyEq
  filter_upwards [hnear,Q.continuous.continuousAt.eventually_ne hq] with z hz hq'
  exact (h z).coefficient_eq hk hd hQ hm hq' hs hz.1 (hz.2 _ (h z))

theorem unique_direction_continuousOn (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z, Q.rootMultiplicity z < k)
    {U : Set ℂ} (hu : ∀ a ∈ U, Q.eval a ≠ 0 ∧ ¬ IsTie k Q a) :
    ∃ d : ℂ → ℂ, ContinuousOn d U ∧
      ∀ a ∈ U, d a ^ (k+1) = Q.eval a / (‖Q.eval a‖:ℂ) := by
  choose G hG using fun z => (exists_shortestRay hk hd hQ hm z).imp (fun _ h => h.1)
  let c := fun z => departureCoefficient k z (G z)
  have hb (a) (ha : a ∈ U) :
      c a ≠ 0 ∧ Tendsto (scaledPosition k a (G a)) (𝓝[>] 0) (𝓝 (c a)) := by
    obtain ⟨b,hb,_,hlim⟩ := (hG a).departure_coefficient hk hd hQ hm (hu a ha).1
    have hlim' : Tendsto (scaledPosition k a (G a)) (𝓝[>] 0) (𝓝 b) := hlim
    unfold c departureCoefficient
    rw [hlim'.limUnder_eq]
    exact ⟨hb,hlim'⟩
  refine ⟨fun z => unitDirection (c z),?_,?_⟩
  · intro a ha
    have hc : ContinuousAt c a :=
      continuousAt_coefficient hk hd hQ hm hG (hu a ha).1 (hu a ha).2
    exact (hc.div (Complex.continuous_ofReal.continuousAt.comp hc.norm)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hb a ha).1))).continuousWithinAt
  · intro a ha
    have hh := (hG a).direction_limits hk hd hQ hm (hu a ha).1 (hb a ha).1 (hb a ha).2
    exact mem_departureDirections.mp ((hG a).departure hk hd hQ hm (hu a ha).1 hh.1 hh.2)

end HeunSpectralTrees.Geometry
