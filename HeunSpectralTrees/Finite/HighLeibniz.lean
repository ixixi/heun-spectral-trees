module

public import HeunSpectralTrees.Finite.HighSubarc

@[expose] public section

/-! # Variation of a sector integral with a moving endpoint -/

namespace HeunSpectralTrees.Finite.High.Transported

open Real MeasureTheory Set Filter Topology

noncomputable section

variable {k : ℕ} {x : Sectors k} {j l : Fin (k+1)} {v : Trace x j l} (u : Transported v)

theorem edge_term (t : ℝ) {B : ℝ → ℝ} {b : ℝ} (hc : Continuous B)
    (hd : HasDerivAt B b t) :
    HasDerivAt (fun s => ∫ w in B t..B s, u.turnValue s w)
      (b • u.turnValue t (B t)) t := by
  let F := fun s y => u.turnValue s ((B s-B t)*y+B t)
  have hF : Continuous (Function.uncurry F) := by
    exact u.continuous.comp (show Continuous (fun p : ℝ × ℝ =>
      (p.1,2*π*((B p.1-B t)*p.2+B t))) by fun_prop)
  have hl : Tendsto (fun s => ∫ y in (0:ℝ)..1, F s y) (𝓝 t)
      (𝓝 (u.turnValue t (B t))) := by
    have hn := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF 0 1).continuousAt (x := t)
    simpa [ContinuousAt,F] using hn
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).smul
    (hl.mono_left nhdsWithin_le_nhds)).congr' (Eventually.of_forall fun s => ?_)
  unfold F
  rw [slope_def_module,slope_def_module,smul_eq_mul,mul_smul,
    intervalIntegral.smul_integral_comp_mul_add]
  simp

theorem leibniz (t : ℝ) {B : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : B t ∈ Icc (0:ℝ) 1)
    (hc : Continuous B) (hd : HasDerivAt B b t) :
    HasDerivAt (fun s => ∫ w in a..B s, u.turnValue s w)
      ((∫ w in a..B t, u.turnRate t w)+b • u.turnValue t (B t)) t := by
  have h := (u.subarc t ha hb).fun_add (u.edge_term t hc hd)
  convert h using 1
  funext s
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((u.turn_cont s).intervalIntegrable ..) ((u.turn_cont s).intervalIntegrable ..)).symm

end
end HeunSpectralTrees.Finite.High.Transported
