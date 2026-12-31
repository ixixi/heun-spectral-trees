module

public import HeunSpectralTrees.Selection.ChartRootFactor
import Mathlib.Tactic.Ring

/-!
# Flat coordinates upstairs and their projection to the physical plane
-/

@[expose] public noncomputable section

open Filter Topology Metric Polynomial

namespace HeunSpectralTrees.Selection

variable {k n : ℕ} {Q : ℂ[X]} {c t : ℂ}

def projection (k : ℕ) (c : ℂ) (ψ : ℂ → ℂ) (u : ℂ) : ℂ := c + (ψ u)^k

theorem marked_cover (hk : 0 < k) (hQ : Q ≠ 0)
    (hm : Q.rootMultiplicity c < k)
    (hn : n = coverOrder k Q t c) :
    ∃ (ψ : ℂ → ℂ) (R : ℝ), 0 < R ∧ ψ 0 = 0 ∧ Set.InjOn ψ (ball 0 R) ∧
      AnalyticOnNhd ℂ (projection k c ψ) (ball 0 R) ∧
      ∀ u ∈ ball 0 R, u ≠ 0 → Q.eval (projection k c ψ u) ≠ 0 ∧
        deriv (projection k c ψ) u ^ k * (projection k c ψ u - t) =
          Q.eval (projection k c ψ u) * ((n:ℂ)*u^(n-1)) ^ k := by
  have hn' : 0 < n := hn.symm ▸ coverOrder_pos hm
  obtain ⟨g,hg,hg₀,hϕ⟩ := marked_factor (t := t) hk hQ hm
  obtain ⟨ψ,hψ,hψ₀,⟨r,hr,hi⟩,he⟩ := inverse_monomial_primitive hn' hg hg₀
  have hψ' : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ₀] using hψ.continuousAt.tendsto
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hψ'.eventually hϕ).and (he.and (hψ.eventually_analyticAt.and (ball_mem_nhds _ hr))))
  have hsub : ball (0:ℂ) R ⊆ ball 0 r := fun u hu ↦ mem_ball.mpr (h u hu).2.2.2
  refine ⟨ψ,R,hR,hψ₀,hi.mono hsub,fun u hu ↦ ?_,fun u hu hu' ↦ ?_⟩
  · exact analyticAt_const.add ((h u hu).2.2.1.pow _)
  obtain ⟨⟨hq,hf⟩,hh,ha,_⟩ := h u hu
  have hv : ψ u ≠ 0 := fun hzero ↦ hu' (hi (hsub hu) (mem_ball_self hr)
    (hzero.trans hψ₀.symm))
  refine ⟨hq hv,?_⟩
  have hd : deriv (projection k c ψ) u = ((k:ℂ)*ψ u^(k-1)) * deriv ψ u :=
    ((ha.differentiableAt.hasDerivAt.fun_pow k).const_add c).deriv
  rw [hd,mul_pow,mul_right_comm]
  unfold projection
  rw [hf,← hn,← hh,mul_pow (ψ u ^ (n-1)*g (ψ u)),mul_assoc]

theorem projection_flat {ψ f : ℂ → ℂ} {s : ℂ}
    (hψ : AnalyticAt ℂ (projection k c ψ) (f s))
    (hf : AnalyticAt ℂ f s) (he : ∀ᶠ u in 𝓝 s, f u ^ n = u)
    (hflat : deriv (projection k c ψ) (f s) ^ k * (projection k c ψ (f s) - t) =
      Q.eval (projection k c ψ (f s)) * ((n:ℂ)*f s^(n-1)) ^ k) :
    deriv (projection k c ψ ∘ f) s ^ k * (projection k c ψ (f s) - t) =
      Q.eval (projection k c ψ (f s)) := by
  have hd := hf.differentiableAt.hasDerivAt.fun_pow n
  have hh : (n:ℂ) * f s ^ (n-1) * deriv f s = 1 :=
    (hd.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)).unique (hasDerivAt_id' s)
  rw [(hψ.differentiableAt.hasDerivAt.comp s hf.differentiableAt.hasDerivAt).deriv,
    mul_pow,mul_right_comm,hflat,mul_assoc,← mul_pow,hh,one_pow,mul_one]

end HeunSpectralTrees.Selection
