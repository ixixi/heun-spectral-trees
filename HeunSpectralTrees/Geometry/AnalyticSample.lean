module

public import HeunSpectralTrees.Geometry.InitialSample
public import HeunSpectralTrees.Geometry.SampleStep
import Mathlib.Topology.UnitInterval

/-! # Simultaneous holomorphic continuation at every fixed positive ray time -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Set Filter Metric
open scoped Topology

variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {s : ℝ}

theorem propagate_samples {P : ℝ → Prop}
    (h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), P t)
    (h : ∀ t > (0:ℝ), ∃ r > (0:ℝ), ∀ x ∈ ball t r, ∀ y ∈ ball t r, x ≤ y → P x → P y)
    (hs : 0 < s) : P s := by
  obtain ⟨a,ha,hA⟩ := (h₀.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 s from Ioo_mem_nhdsGT hs)).exists
  choose r hr hstep using fun t : Icc a s => h t (hA.1.trans_le t.2.1)
  let c : Icc a s → Set (Icc a s) := fun t => Subtype.val ⁻¹' ball (t:ℝ) (r t)
  have hc : ∀ t, IsOpen (c t) := fun _ => isOpen_ball.preimage continuous_subtype_val
  have hu : univ ⊆ ⋃ t, c t := by
    intro t _
    exact mem_iUnion.mpr ⟨t,mem_ball_self (hr t)⟩
  obtain ⟨u,hu₀,hm,⟨m,hu'⟩,hc'⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hA.2.le hc hu
  have hP (n : ℕ) : P (u n) := by
    induction n with
    | zero => rwa [hu₀]
    | succ n ih =>
      have hn := hm (Nat.le_succ n)
      obtain ⟨t,ht⟩ := hc' n
      exact hstep t _ (ht (left_mem_Icc.mpr hn)) _ (ht (right_mem_Icc.mpr hn)) hn ih
  simpa only [hu' m le_rfl] using hP m

theorem analytic_sample (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0) (hs : 0 < s) :
    AnalyticSample p γ s :=
  propagate_samples ((initial_sample hk hm hq).mono (fun _ h => h γ hγ))
    (fun _ ht => sample_step hγ hk hm ht) hs

end HeunSpectralTrees.Geometry
