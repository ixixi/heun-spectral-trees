module

public import HeunSpectralTrees.Selection.GlueApexValue

/-!
# The branch tending to one at the apex
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a D : ℂ}
    {Γ : Bool → ℝ → ℂ} {B G P F K : ℂ → ℂ}

theorem ApexLines.normalized_unfolding (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K) :
    ∃ P, Unfolding k a (seamWidth Γ) (pairSector Γ) K P ∧
      Tendsto P (𝓝[pairSector Γ] t) (𝓝 1) ∧
      ∀ᶠ w in leftEnd, w.im ∈ Ioo 0 (flatGap k) →
        P (wedgeInverse k G D w) = modelMap k (seamWidth Γ) false (Complex.exp w) := by
  obtain ⟨P,hp⟩ := hγ.unfolding hd
  let M := modelMap k (seamWidth Γ) false
  let g := wedgeInverse k G D
  obtain ⟨R,hR⟩ := eventually_atBot.mp (eventually_comap.mp (h.unfold_power hγ ha hd hp))
  let V := leftBand R 0 (flatGap k)
  have hh (w) (hw : w ∈ V) := hR _ hw.1.le w rfl hw.2
  obtain ⟨u,hu⟩ := exists_between (flatGap_bounds hγ.order).1
  have hv : V.Nonempty := ⟨onLine u (R-1),by
    simpa [V,leftBand,onLine] using And.intro (show R-1 < R by linarith) hu⟩
  have hc : ContinuousOn (P ∘ g) V := fun w hw ↦
    ((hh w hw).2.1.comp (hh w hw).2.2.1).continuousAt.continuousWithinAt
  have hm : ContinuousOn (M ∘ Complex.exp) V := fun w hw ↦
    ((hh w hw).2.2.2.1.continuousAt.comp Complex.continuous_exp.continuousAt).continuousWithinAt

  have hk : 0 < k-1 := Nat.sub_pos_of_lt hγ.order
  obtain ⟨b,hb,he⟩ := constant_root_ratio hk (leftBand_connected _ _ _) hv hc hm
    (fun w hw ↦ (hh w hw).2.2.2.2) (fun w hw ↦ (hh w hw).1)
  have hn : b ≠ 0 := fun h ↦ zero_ne_one (by rwa [h,zero_pow hk.ne'] at hb)
  have hv' : ∀ᶠ w in leftEnd, w.im ∈ Ioo 0 (flatGap k) →
      P (g w) / b = M (Complex.exp w) := by
    filter_upwards [(show Tendsto Complex.re leftEnd atBot from tendsto_comap).eventually
      (eventually_lt_atBot R)] with w hw hi
    exact (div_eq_iff hn).mpr ((he w ⟨hw,hi⟩).trans (mul_comm _ _))
  refine ⟨_,hp.rotate hb hγ.order,?_,hv'⟩
  obtain ⟨ht,hi⟩ := h.apex_cover hγ ha hd
  have hm₀ : ContinuousAt M 0 := by
    simpa only [Complex.ofReal_zero] using
      (modelMap_on_line hγ.order hγ.width.1.1 false 0).1.continuousAt
  have hl := hm₀.tendsto.comp (exp_leftEnd.comp ht)
  rw [show M 0 = 1 from modelMap_zero _ _ _] at hl
  refine hl.congr' ?_
  filter_upwards [hi,ht.eventually hv'] with z hz hz'
  exact (hz' hz.2).symm.trans (congrArg (fun p ↦ P p / b) hz.1)

end HeunSpectralTrees.Selection
