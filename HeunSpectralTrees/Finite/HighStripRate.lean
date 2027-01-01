module

public import HeunSpectralTrees.Finite.HighHalfQuotient
public import HeunSpectralTrees.Finite.HighHalfLimit

@[expose] public section

/-! # End limits for logarithmic derivatives in actual sectors -/

namespace HeunSpectralTrees.Finite.High.Developing

open Complex Filter Set Topology Strip
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {r : Radii k} {Γ : Fin (k+1) → ℝ → ℂ} (d : Developing r Γ 0)

def LocalModels : Prop :=
  ∀ i, Models k (H k (r.r i)) (d.A i) ∧ Models k (conj '' H k (r.r i)) (d.B i)

theorem rate_continuous (i : Fin (k+1)) (z : ℂ) (hz : z ∈ both k) :
    ContinuousAt (fun w => -quotient (d.F i) w) z := by
  have hk : 2 < k := by have := r.hk; omega
  have ha : AnalyticAt ℂ (d.F i) z :=
    (d.halves i).analytic_inside hk (r.hr i) _ hz
  have hn : d.F i z ≠ 0 := (d.halves i).joined_ne hk (r.hr i) (Ioo_subset_Icc_self hz)
  exact (ha.deriv.continuousAt.div ha.continuousAt hn).neg

theorem rates (h : d.LocalModels) (i : Fin (k+1)) :
    Tendsto (fun z => -quotient (d.F i) z) (endOf (both k) atBot) (𝓝 (apexPower k)) ∧
    Tendsto (fun z => -quotient (d.F i) z) (endOf (both k) atTop) (𝓝 (r.r i:ℂ)) := by
  have hk : 2 < k := by have := r.hk; omega
  have ha := (h i).1.left_limits hk (r.hr i)
  have hb := (h i).2.right_limits hk (r.hr i)
  exact ⟨full_limit r.hk0 (d.rate_continuous i) (fun _ => d.left_rate i)
    (fun _ => d.right_rate i) ha.1 hb.1,
    full_limit r.hk0 (d.rate_continuous i) (fun _ => d.left_rate i)
    (fun _ => d.right_rate i) ha.2 hb.2⟩

end
end HeunSpectralTrees.Finite.High.Developing
