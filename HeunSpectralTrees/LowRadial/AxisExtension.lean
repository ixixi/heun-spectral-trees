module

public import HeunSpectralTrees.LowRadial.RegularAxis
public import HeunSpectralTrees.LowRadial.EdgeExtension

@[expose] public section

/-! # Continuing the equation for the inverse chart onto its sloping edge -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology Geometry LowContact.Hull LowContact.Motion
noncomputable section

variable {k : ℕ} {T : ℂ} {A : ℂ → ℂ} {Ω : Set ℂ} {X : Fin (k+1) → ℂ}

theorem regular_edge (h : T.im ≠ 0) (he : W T = Ω)
    (hz : A 0 = 0) (hi : InjOn A (closure Ω)) (hu : EdgeExtension Ω T A)
    (hf : ∀ z ∈ Ω, A z * deriv A z ^ k = (rootPolynomial X).eval (A z)) :
    RegularAxis X (fun s : ℝ => A ((s:ℂ)*T)) T := by
  let γ : ℝ → ℂ := fun s => A ((s:ℂ)*T)
  have ht : T ≠ 0 := fun e => h (by rw [e];rfl)
  have hγ (s : ℝ) (hs : s ∈ core) : AnalyticAt ℝ γ s ∧ deriv γ s ≠ 0 ∧
      γ s * deriv γ s ^ k = T^k * (rootPolynomial X).eval (γ s) := by
    let z := (s:ℂ)*T
    obtain ⟨U,hd,hn,hen⟩ := hu s hs
    have hN : NeBot (𝓝[Ω] z) := mem_closure_iff_nhdsWithin_neBot.mp
      (edge_closed h he (mem_Icc_of_Ioo hs))
    have hv : WedgeTrace T 0 (fun _ => 0) γ s U := by
      refine ⟨h,hd,hn,?_,by simp⟩
      have hc : ContinuousAt (fun r : ℝ => (r:ℂ)*T) s := by fun_prop
      filter_upwards [hc.eventually hen,Icc_mem_nhds hs.1 hs.2] with r hr hr'
      exact hr (edge_closed h he hr')
    obtain ⟨ha,hder,hz'⟩ := hv.smooth
    refine ⟨ha,hz',?_⟩
    have hi' : U z * deriv U z ^ k = (rootPolynomial X).eval (U z) := by
      have hq : ContinuousAt (fun z => (rootPolynomial X).eval (U z)) z :=
        (rootPolynomial X).continuous.continuousAt.comp hd.continuousAt
      refine tendsto_nhds_unique_of_eventuallyEq
        ((hd.continuousAt.mul (hd.deriv.continuousAt.pow k)).continuousWithinAt (s := Ω))
        (hq.continuousWithinAt (s := Ω)) ?_
      filter_upwards [self_mem_nhdsWithin,
        (eventually_eventually_nhds.mpr hen).filter_mono nhdsWithin_le_nhds] with w hw hw'
      have hh : U =ᶠ[𝓝 w] A := by
        have ho : IsOpen Ω := he ▸ open_W T
        filter_upwards [hw',ho.mem_nhds hw] with v hv' hv''
        exact hv' (subset_closure hv'')
      change U w * deriv U w ^ k = (rootPolynomial X).eval (U w)
      rw [hh.self_of_nhds,hh.deriv_eq,hf w hw]
    have hev : U z = γ s := hv.edge.self_of_nhds
    rw [hder,← hev,mul_pow,← mul_assoc,hi',mul_comm]
  refine ⟨by simp [hz],?_,fun s hs => (hγ s hs).1,fun s hs => (hγ s hs).2.1,
    fun s hs => (hγ s hs).2.2⟩
  intro a ha b hb hab
  exact Complex.ofReal_injective (mul_right_cancel₀ ht
    (hi (edge_closed h he ha) (edge_closed h he hb) hab))

end
end HeunSpectralTrees.LowRadial
