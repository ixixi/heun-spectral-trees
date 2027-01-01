module

public import HeunSpectralTrees.Finite.HighChartRates

@[expose] public section

/-! # Logarithmic derivatives after Schwarz–Christoffel parametrization -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Filter Set Topology
open scoped Real ComplexConjugate

noncomputable section

variable {V : Set ℂ} {A : ℂ → ℂ} {k : ℕ} {r : ℝ}

def BothLimits (k : ℕ) (r : ℝ) (f : ℂ → ℂ) :=
  Tendsto f (endOf (slit k) atBot) (𝓝 (apexPower k)) ∧
  Tendsto f (endOf (slit k) atTop) (𝓝 (r:ℂ))

theorem Models.composition (hk : 0 < k) (ho : IsOpen V) (hv : V ⊆ slitPlane)
    (h : Models k V A) (u d : ℂ → ℂ) (hu : MapsTo u (slit k) V)
    (h₀ : Tendsto u (endOf (slit k) atBot) (𝓝 0))
    (h₁ : Tendsto (fun z => (u z).re) (endOf (slit k) atTop) atTop)
    (hd₀ : Tendsto (fun z => d z/u z) (endOf (slit k) atBot) (𝓝 1))
    (hd₁ : Tendsto d (endOf (slit k) atTop) (𝓝 (r:ℂ))) :
    BothLimits k r (fun z => d z * quotient A (u z)) := by
  have hu' (l : Filter ℝ) : ∀ᶠ z in endOf (slit k) l, u z ∈ V :=
    (along_mem (slit k) l).mono fun _ hz => hu hz
  constructor
  · have ht := hd₀.mul ((h.apex_limit hk ho hv).comp
      (tendsto_nhdsWithin_iff.mpr ⟨h₀,hu' atBot⟩))
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [hu' atBot] with z hz
    change d z/u z * orderAt A (u z) = _
    rw [orderAt,← mul_assoc,div_mul_cancel₀ _ (slitPlane_ne_zero (hv hz))]
  have hu₁ : Tendsto u (endOf (slit k) atTop) (endOf V atTop) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr h₁,tendsto_principal.mpr (hu' atTop)⟩
  have ht := hd₁.mul ((h.cylinder_limit ho).comp hu₁)
  rw [mul_one] at ht
  exact ht

theorem Models.left_limits (hk : 2 < k) (hr : 0 < r) (h : Models k (H k r) A) :
    BothLimits k r (fun z => D k r z * quotient A (U k r z)) :=
  h.composition (by omega) (open_H _ _) (fun _ hz => Or.inr hz.1.ne')
    _ _ (U_maps hk hr) (U_zero (by omega) hr) (U_outer (by omega) hr)
    (D_ratio (by omega) hr) (D_outer (by omega) r)

theorem Models.right_limits (hk : 2 < k) (hr : 0 < r)
    (h : Models k (conj '' H k r) A) :
    BothLimits k r (fun z => conj (D k r z) * quotient A (conj (U k r z))) := by
  have ho : IsOpen (conj '' H k r) := conjCLE.toHomeomorph.isOpenMap _ (open_H k r)
  have hv : conj '' H k r ⊆ slitPlane := by
    rintro _ ⟨z,hz,rfl⟩
    exact Or.inr (by rw [conj_im]; exact neg_ne_zero.mpr hz.1.ne')
  refine h.composition (by omega) ho hv (fun z => conj (U k r z)) (fun z => conj (D k r z))
    (fun _ hz => mem_image_of_mem _ (U_maps hk hr hz)) ?_ (U_outer (by omega) hr) ?_ ?_
  · simpa using! continuous_conj.continuousAt.tendsto.comp (U_zero (by omega : 1 < k) hr)
  · simpa [Function.comp_def] using!
      continuous_conj.continuousAt.tendsto.comp (D_ratio (by omega : 1 < k) hr)
  simpa using! continuous_conj.continuousAt.tendsto.comp (D_outer (by omega : 0 < k) r)

end
end HeunSpectralTrees.Finite.High.Strip
