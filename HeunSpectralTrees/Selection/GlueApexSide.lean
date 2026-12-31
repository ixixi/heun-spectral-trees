module

public import HeunSpectralTrees.Selection.GlueApexChoice
public import HeunSpectralTrees.Selection.GlueApexCover
import Mathlib.Tactic.Linarith

/-!
# The interior cone wedge at the apex
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t D a : ℂ} {Γ : Bool → ℝ → ℂ}
    {F G B K : ℂ → ℂ} {c : Bool → ℂ} {R : ℝ}

theorem AdjacentPair.mark_closure (h : AdjacentPair ξ t Γ) :
    t ∈ closure (pairSector Γ) := by
  rw [← closure_closure]
  apply mem_closure_of_tendsto
    (h.ray false).tendsto_start
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (h.edge false s hs).1

theorem AdjacentPair.punctured (h : AdjacentPair ξ t Γ) :
    𝓝[pairSector Γ] t ≤ 𝓝[≠] t := by
  apply nhdsWithin_mono
  intro z hz he
  exact hz.1 false ⟨0,((h.ray false).1 _ le_rfl).trans (show z = t from he).symm⟩

theorem ApexLines.edges (h : ApexLines k F G Γ D) (hk : 0 < k) :
    ∀ᶠ w in leftEnd, ∀ i, w.im = edgeHeight (flatGap k) i →
      wedgeInverse k G D w = Γ i (Real.exp w.re) := by
  rw [eventually_all]
  intro i
  have he : phase (stretch k * edgeHeight (flatGap k) i) =
      phase (edgeHeight (apexGap k) i) := by
    cases i <;> simp [edgeHeight,stretch_gap hk]
  filter_upwards [(tendsto_comap (f := Complex.re) (x := atBot)).eventually
    (h.trace i _ he)] with w hw hw'
  have hh : onLine (edgeHeight (flatGap k) i) w.re = w := by
    rw [← hw',onLine,Complex.re_add_im]
  rwa [hh] at hw

theorem ApexLines.apex_cover (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K) :
    let W := fun z ↦ wedgeUnroll k D (F z)
    Tendsto W (𝓝[pairSector Γ] t) leftEnd ∧
      ∀ᶠ z in 𝓝[pairSector Γ] t, wedgeInverse k G D (W z) = z ∧
        (W z).im ∈ Ioo 0 (flatGap k) := by
  let W := fun z ↦ wedgeUnroll k D (F z)
  obtain ⟨R,hf,_,hm⟩ := h.left_data hγ ha
  obtain ⟨ht,he⟩ := ha.unroll hγ.pos h.1
  have ht' := ht.mono_left hγ.punctured
  refine ⟨ht',?_⟩
  filter_upwards [he.filter_mono hγ.punctured,ht'.eventually (h.edges hγ.pos),
    (tendsto_comap_iff.mp ht').eventually (eventually_lt_atBot R),self_mem_nhdsWithin]
    with z hz h₁ h₂ h₃
  have hne (i : Bool) : (W z).im ≠ edgeHeight (flatGap k) i := fun hh ↦
    h₃.1 i ⟨_,(h₁ i hh).symm.trans hz.1⟩
  have hlt : (W z).im < flatGap k := by
    rcases lt_or_gt_of_ne (hne true) with hh|hh
    · exact hh
    exact False.elim (h.exclude_large hγ ha hd hf hm
      (show W z ∈ leftBand R (flatGap k) (flatGap k+2*π) from ⟨h₂,hh,hz.2.2⟩)
      (by rw [show wedgeInverse k G D (W z) = _ from hz.1]; exact h₃))
  exact ⟨hz.1,hz.2.1.lt_of_ne (hne false).symm,hlt⟩

theorem ApexLines.apex_band (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K) :
    ∃ R, (∀ w : ℂ, w.re < R →
      flatImage k (rootPolynomial ξ) t (wedgeInverse k G D) Complex.exp w) ∧
      MapsTo (wedgeInverse k G D) (leftBand R 0 (flatGap k)) (pairSector Γ) := by
  obtain ⟨R,hf,hm,_⟩ := h.left_data hγ ha
  obtain ⟨ht,he⟩ := h.apex_cover hγ ha hd
  have : (𝓝[pairSector Γ] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hγ.mark_closure
  obtain ⟨z,hz,h₁,h₂⟩ := (he.and (((tendsto_comap_iff.mp ht).eventually
    (eventually_lt_atBot R)).and (show ∀ᶠ z in 𝓝[pairSector Γ] t, z ∈ pairSector Γ from
    self_mem_nhdsWithin))).exists
  refine ⟨R,hf,maps_component_of_meeting hm
    (fun z hz ↦ (hf z hz.1).1.continuousAt.continuousWithinAt) (fun _ ↦ hγ.component)
    (show wedgeUnroll k D (F z) ∈ leftBand R 0 (flatGap k) from ⟨h₁,hz.2⟩) ?_⟩
  rwa [hz.1]

end HeunSpectralTrees.Selection
