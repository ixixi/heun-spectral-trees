module

public import HeunSpectralTrees.Selection.GlueMapPower
public import HeunSpectralTrees.Selection.GlueMapLine

/-!
# A common multiplicative branch on a one-sided neighbourhood
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t a z : ℂ} {s : ℝ} {i : Bool}
    {Γ : Bool → ℝ → ℂ} {B G P F : ℂ → ℂ} {U : Set ℂ}

theorem root_on_patch {n : ℕ} {V : ℂ → ℂ} (hn : 0 < n)
    (hx : z ∈ closure U) (hpatch : SidePatch U z)
    (hu : ContinuousOn P U) (hv : AnalyticAt ℂ V z) (hne : V z ≠ 0)
    (hpow : ∀ᶠ w in 𝓝[U] z, P w ^ n = V w ^ n) :
    ∃ b : ℂ, b ^ n = 1 ∧
      (∀ᶠ w in 𝓝[U] z, P w = b * V w) ∧
      Tendsto P (𝓝[U] z) (𝓝 (b * V z)) := by
  have : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨S,hs,_,hc,hsub⟩ := hpatch _
    ((eventually_nhdsWithin_iff.mp hpow).and
      (hv.eventually_analyticAt.and (hv.continuousAt.eventually_ne hne)))
  have hs' : S ⊆ U := hsub.trans inter_subset_left
  obtain ⟨b,hb,he⟩ := constant_root_ratio hn hc (nonempty_of_mem hs) (hu.mono hs')
    (show ContinuousOn V S from fun w hw ↦
      (hsub hw).2.2.1.continuousAt.continuousWithinAt)
    (fun w hw ↦ (hsub hw).2.2.2) (fun w hw ↦ (hsub hw).2.1 (hs' hw))
  have hh : ∀ᶠ w in 𝓝[U] z, P w = b * V w := (show ∀ᶠ w in 𝓝[U] z, w ∈ S from hs).mono he
  exact ⟨b,hb,hh,(tendsto_const_nhds.mul hv.continuousAt.continuousWithinAt.tendsto).congr'
    (hh.mono fun _ h ↦ h.symm)⟩

theorem Unfolding.seam_branch (hp : Unfolding k a (seamWidth Γ) (pairSector Γ) G P)
    (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B G)
    (i : Bool) (hs : 0 < s) :
    ∃ F b, lineChart (Γ i) s F ∧ b ^ (k-1) = 1 ∧
      (∀ᶠ y in 𝓝 (Γ i s), flatBranch k (rootPolynomial ξ) t F y) ∧
      (∀ᶠ y in 𝓝[pairSector Γ] (Γ i s),
        P y = b * modelMap k (seamWidth Γ) i (F y)) ∧
      Tendsto P (𝓝[pairSector Γ] (Γ i s)) (𝓝 (b * modelMap k (seamWidth Γ) i (s:ℂ))) := by
  obtain ⟨F,hf,he,hc⟩ := h.seam_chart hd i hs
  let M := modelMap k (seamWidth Γ) i
  have hm : AnalyticAt ℂ M (F (Γ i s)) ∧ M (F (Γ i s)) ≠ 0 := by
    rw [hf.2.2.self_of_nhds]
    exact modelMap_on_line h.order h.width.1.1 i s
  have hh : ∀ᶠ y in 𝓝[pairSector Γ] (Γ i s), P y ^ (k-1) = (M ∘ F) y ^ (k-1) := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hc,self_mem_nhdsWithin] with y hy hy' hu
    apply hp.model_power h.order h.width.1.1 hu i
    rw [← hy',hd.field_power h.pos hu hy.1 hy.2.1 hy.2.2.2]
  obtain ⟨b,hb,h₁,h₂⟩ := root_on_patch (Nat.sub_pos_of_lt h.order)
    (h.edge i s hs).1 (h.edge i s hs).2 hp.analytic.continuousOn (hm.1.comp hf.1) hm.2 hh
  rw [Function.comp_apply,hf.2.2.self_of_nhds] at h₂
  exact ⟨F,b,hf,hb,he,h₁,h₂⟩

end HeunSpectralTrees.Selection
