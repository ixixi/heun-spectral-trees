module

public import HeunSpectralTrees.Periods.ConeRadius
public import HeunSpectralTrees.Periods.ConeSample
public import HeunSpectralTrees.Periods.HistoryShift
import Mathlib.Tactic.Ring

/-! # Transport to a continued sample, including the complete initial cone chart -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial MeasureTheory Filter Set Geometry Selection Complex Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {x : ℝ}
    {U : Marked k × ℂ → ℂ} {g : Marked k → ℂ}

theorem initial_sampleAction (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0)
    (hx : 0 < x) (hg : AnalyticAt ℂ g p) (hbase : g p = γ x)
    (hzero : ∀ q, U (q,q.2) = 0)
    (hu : ∀ t ∈ Icc 0 x, ∀ᶠ z in 𝓝 (p,γ t), AnalyticAt ℂ U z ∧
      (coneExponent k:ℂ)^k * U z * deriv (fun w => U (z.1,w)) z.2 ^ k =
        (z.2-z.1.2) / (rootPolynomial z.1.1).eval z.2)
    (he : ∀ᶠ q in 𝓝 p, U (q,g q) = U (p,γ x)) : sampleAction p γ x g := by
  let W := U ∘ planeSlice p
  have hk' : 0 < k := by omega
  have h₀ (s : ℂ) : W (s,s) = 0 := hzero (markSlice p s)
  have h (r) (hr : r ∈ Icc 0 x) : ∀ᶠ a in 𝓝 (p.2,γ r),
      AnalyticAt ℂ W a ∧ coneIdentity k (rootPolynomial p.1) W a := by
    filter_upwards [(planeSlice_at p _).eventually (hu r hr)] with a ha
    exact ⟨ha.1.comp (planeSlice_analytic p _),ha.2⟩
  have hs := h 0 (left_mem_Icc.mpr hx.le)
  rw [hγ.1 0 le_rfl] at hs
  intro ρ hρ
  filter_upwards [Ioo_mem_nhdsGT hx,coneRadius hγ hk' hm ht hρ hs (h₀ _),
    departure_action hγ hk' (natDegree_rootPolynomial p.1)
      (monic_rootPolynomial p.1) hm hρ] with r hr hf hd
  intro G F hF hG he' V hv
  have hr' := coneRay_integral hγ hk hm hr.1 hr.2.le
    (fun t ht => h t (Icc_subset_Icc_left hr.1.le ht)) h₀
  have ht' := hf G F hF hG he'
  have hb : tipAction k (γ r) G F p.2 = (r:ℂ) :=
    hd G F hF (by rw [he'.self_of_nhds]; simp [liftSpeed,shiftSpeed,shiftFactor])
  have hc : coneRay k W p.2 γ p.2 x = (x:ℂ) := by
    have h₁ := hr'.self_of_nhds
    rw [← ht'.self_of_nhds,hb] at h₁
    simpa [shiftSpeed,shiftFactor,real_smul,sub_left_inj] using h₁.symm
  have hw := coneRay_sample hγ hk hm hx hg hbase (h _ (right_mem_Icc.mpr hx.le))
    h₀ ((markSlice_at p).eventually he) hc hv
  filter_upwards [ht',hr',hw] with s hs' hh hw'
  rw [hs',hh]
  linear_combination hw'

theorem sampleAction_of_history (hγ : RayAt p γ) (hk : 2 ≤ k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0)
    (hh : SampleHistory p γ x g) : sampleAction p γ x g := by
  induction hh with
  | initial hs hg hbase hzero hu he =>
    exact initial_sampleAction hγ hk hm ht hs hg hbase hzero hu he
  | step _ hx hxy _ _ hg hnext hu he ih =>
    exact sampleAction_step hγ hk hm ht hx hxy hg hnext hu he ih

end HeunSpectralTrees.Periods
