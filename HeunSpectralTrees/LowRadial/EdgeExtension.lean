module

public import HeunSpectralTrees.LowRadial.WedgeTrace
public import HeunSpectralTrees.LowContact.StripFormula

@[expose] public section

/-! # Reading a trace on an analytic extension of the open edge -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology HeunSpectralTrees.LowContact.Hull
noncomputable section

variable {t C : ℝ} {T : ℂ} {F A : ℂ → ℂ} {γ : ℝ → ℂ} {Ω : Set ℂ}

def EdgeExtension (Ω : Set ℂ) (T : ℂ) (A : ℂ → ℂ) :=
  ∀ t ∈ Ioo (0:ℝ) 1, ∃ U : ℂ → ℂ,
    AnalyticAt ℂ U ((t:ℂ)*T) ∧ deriv U ((t:ℂ)*T) ≠ 0 ∧
      ∀ᶠ z in 𝓝 ((t:ℂ)*T), z ∈ closure Ω → U z = A z

theorem edge_closed (h : T.im ≠ 0) (he : W T = Ω) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : (s:ℂ)*T ∈ closure Ω := by
  rw [← he]
  simpa [grid] using grid_closed h (le_refl 0) hs

theorem edge_continuous (h : T.im ≠ 0) (he : W T = Ω)
    (hc : ContinuousOn A (closure Ω)) (ha : ∀ s ∈ Icc (0:ℝ) 1, A ((s:ℂ)*T) = γ s) :
    ContinuousOn γ (Icc 0 1) := by
  exact (hc.comp (f := fun s : ℝ => (s:ℂ)*T) (by fun_prop)
    (fun _ hs => edge_closed h he hs)).congr fun s hs => (ha s hs).symm

theorem trace_of_edge (h : T.im ≠ 0) (he : W T = Ω)
    (ha : ∀ s ∈ Icc (0:ℝ) 1, A ((s:ℂ)*T) = γ s)
    (hu : EdgeExtension Ω T A) (hf : ∀ w ∈ Ω, F (A w) = C / deriv A w)
    (ht : t ∈ Ioo (0:ℝ) 1) : ∃ U, WedgeTrace T C F γ t U := by
  obtain ⟨U,hd,h₁,h₂⟩ := hu t ht
  refine ⟨U,h,hd,h₁,?_,?_⟩
  · have hc : ContinuousAt (fun s : ℝ => (s:ℂ)*T) t := by fun_prop
    filter_upwards [hc.eventually h₂,Icc_mem_nhds ht.1 ht.2] with s hs hs'
    exact (hs (edge_closed h he hs')).trans (ha s hs')
  · filter_upwards [eventually_eventually_nhds.mpr h₂] with w hw hw'
    have hh : U =ᶠ[𝓝 w] A := by
      filter_upwards [hw,(open_W T).mem_nhds hw'] with z hz hz'
      exact hz (subset_closure (he ▸ hz'))
    rw [hh.self_of_nhds,hh.deriv_eq]
    exact hf w (he ▸ hw')

end
end HeunSpectralTrees.LowRadial
