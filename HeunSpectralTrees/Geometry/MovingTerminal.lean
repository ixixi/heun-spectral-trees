module

public import HeunSpectralTrees.Geometry.RayValue
public import HeunSpectralTrees.Geometry.MovingEval

/-! # Stability of the endpoint in the cylindrical chart, including collisions -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ}
    {ι : Type*} {l : Filter ι} {X : ι → Marked k} {G : ι → ℝ → ℂ}

theorem moving_terminal (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 p)) (hg : Tendsto G l (𝓝 γ))
    (hr : ∀ᶠ i in l, RayAt (X i) (G i)) :
    Tendsto (fun i => terminalCoefficient (G i)) l (𝓝 (terminalCoefficient γ)) := by
  obtain ⟨P,W,r,ρ,h₁,_,_,hP,hE⟩ := end_patch p
  obtain ⟨R,hR,ho⟩ := uniform_escape hk hm h₁
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  obtain ⟨s,hs,ha,_⟩ := ((eventually_gt_atTop R).and
    ((tendsto_const_nhds.prodMk_nhds (hγ.inverse_limit hk hd hQ hm)).eventually hP)).exists
  have hn := (hγ.terminal_limit hk hd hQ hm).1
  have hz := (ho.self_of_nhds γ hγ s hs).1
  have hv := (tendsto_pi_nhds.mp hg s).inv₀ hz
  have ht := (hv.mul (ha.continuousAt.tendsto.comp (hX.prodMk_nhds hv)).cexp).const_mul
    (Real.exp s:ℂ)
  have he := hE.self_of_nhds.ray_terminal h₁ hk hd hQ hm hγ hR (ho.self_of_nhds _ hγ) hs
  unfold endMap at he
  rw [he] at ht
  rw [← inv_inv (terminalCoefficient γ)]
  refine (ht.inv₀ (inv_ne_zero hn)).congr' ?_
  filter_upwards [hr,hX.eventually hE,hX.eventually ho,
    ((continuous_fst.tendsto p).comp hX).eventually (eventually_multiplicity_lt hm)] with i h hh hu hm'
  have he' := hh.ray_terminal h₁ hk (natDegree_rootPolynomial _) (monic_rootPolynomial _)
    hm' h hR (hu _ h) hs
  exact (congrArg Inv.inv he').trans (inv_inv _)

theorem moving_terminalDirection (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hX : Tendsto X l (𝓝 p)) (hg : Tendsto G l (𝓝 γ))
    (hr : ∀ᶠ i in l, RayAt (X i) (G i)) :
    Tendsto (fun i => terminalDirection (G i)) l (𝓝 (terminalDirection γ)) := by
  have h := moving_terminal hγ hk hm hX hg hr
  have hn := (hγ.terminal_limit hk (natDegree_rootPolynomial _)
    (monic_rootPolynomial _) hm).1
  exact h.div (Complex.continuous_ofReal.continuousAt.tendsto.comp h.norm)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))

end HeunSpectralTrees.Geometry
