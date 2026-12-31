module

public import HeunSpectralTrees.Periods.SliceChart
public import HeunSpectralTrees.Periods.EndExp
public import HeunSpectralTrees.Selection.RankEndChart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A terminal chart and its exponential on a whole neighbourhood -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric Bornology
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {P : Marked k × ℂ → ℂ}

def endSlice (p : Marked k) (P : Marked k × ℂ → ℂ) (z : ℂ) :=
  rankEndChart P z ∘ planeSlice p

theorem endSlice_lift (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hp : ∀ᶠ q in 𝓝 (p,(0:ℂ)), AnalyticAt ℂ P q ∧
      HasDerivAt (fun w ↦ P (q.1,w)) (dslope
        (Geometry.endFactor k (rootPolynomial q.1.1) q.1.2) 0 q.2) q.2) :
    ∀ᶠ R in atTop, γ R ≠ 0 ∧ LiftChart k (rootPolynomial p.1) p.2 (γ R) (deriv γ R)⁻¹
      (endSlice p P (γ R)) := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have hw : Tendsto (fun R => (γ R)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (tendsto_norm_atTop_iff_cobounded.mp (hγ.escape hk hd hQ hm))
  have ha : Tendsto (fun R => (p,(γ R)⁻¹)) atTop (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds (hw.mono_right nhdsWithin_le_nhds)
  filter_upwards [hw.eventually self_mem_nhdsWithin,ha.eventually hp.eventually_nhds,
    hγ.end_velocity hk hd hQ hm] with R hn h hv
  have hn' : γ R ≠ 0 := by simpa using (show (γ R)⁻¹ ≠ 0 from hn)
  have he := rank_end_window hn' h
  have hf := (planeSlice_at p _).eventually he
  refine ⟨hn',he.self_of_nhds.2.1.comp (f := planeSlice p) (x := (p.2,γ R)) (planeSlice_analytic p _),?_,?_⟩
  · rw [hv.1.deriv,inv_inv]
    exact hf.self_of_nhds.2.2.1
  filter_upwards [hf] with a hh
  exact (congrArg (· ^ k) hh.2.2.1).trans (endDifferential_pow hk hd a.1 hh.1)

theorem endSlice_exp (p : Marked k) (P : Marked k × ℂ → ℂ) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (s : ℂ) :
    exp (endSlice p P z (s,w)-endSlice p P z (s,z)) =
      (endMap (fun u => P (markSlice p s,u)) w⁻¹)⁻¹ *
        endMap (fun u => P (markSlice p s,u)) z⁻¹ := by
  simp only [endSlice,Function.comp_apply,planeSlice,rankEndChart,exp_sub,
    exp_log (div_ne_zero hw hz),div_self hz,log_one,exp_zero,endMap]
  field_simp

end HeunSpectralTrees.Periods
