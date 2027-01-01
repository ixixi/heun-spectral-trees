module

public import HeunSpectralTrees.Main.Convergence
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section

/-! # Local uniformity and pluriharmonicity on the joint domain -/

noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Polynomial MeasureTheory Filter Topology Metric InnerProductSpace Set

variable {k : ℕ} (A : Operator k)

theorem uniform_determinant (hk : 1 < k) (hm : ∀ z, (A.Q k).rootMultiplicity z < k) :
    TendstoLocallyUniformlyOn (normalizedDet A) centeredHeight atTop (oneRayDomain k) :=
  determinant_limit A hk (oneRay_open A.pos) (joint_connected hk) (simple_open k)
    (fun _ hx => centeredHeight_continuous A.pos hx) ((local_ray_formula A.pos).analytic A.pos)
    (fun _ h => h.2.1) (oneRay_exclusion A.pos) (patch_of_outer A hk hm)

theorem joint_lines (n : ℕ) (a b : JointPoint k) (z : ℂ)
    (h : jointDet A n (a+z • b) ≠ 0) :
    HarmonicAt (fun w : ℂ => normalizedDet A n (a+w • b)) z := by
  obtain ⟨p,_,he⟩ := line_polynomial A n a b
  have ha : AnalyticAt ℂ (fun w : ℂ => jointDet A n (a+w • b)) z := by
    simp_rw [he]
    exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (.of_forall (fun w => p.differentiableAt))
  have hh := (ha.harmonicAt_log_norm h).const_smul (c := ((n:ℝ)+1)⁻¹)
  simpa only [normalizedDet,Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using hh

theorem eventual_joint_lines (hk : 1 < k) (K : Set (JointPoint k))
    (hK : IsCompact K) (hs : K ⊆ oneRayDomain k) :
    ∀ᶠ n in atTop, ∀ a b : JointPoint k, ∀ z : ℂ, a+z • b ∈ K →
      HarmonicAt (fun w : ℂ => normalizedDet A n (a+w • b)) z := by
  let U := {p : ℕ × JointPoint k | jointDet A p.1 p.2 ≠ 0}
  have h : U ∈ (atTop : Filter ℕ) ×ˢ 𝓝ˢ K := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x hx
    obtain ⟨r,hr,he⟩ := joint_exclusion A hk (hs hx).2.1 (oneRay_exclusion A.pos x (hs hx))
    exact mem_prod_iff.mpr ⟨{n | ∀ y ∈ ball x r, jointDet A n y ≠ 0},he,
      _,ball_mem_nhds x hr, fun p hp => hp.1 _ hp.2⟩
  filter_upwards [(show ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝ˢ K,
    jointDet A p.1 p.2 ≠ 0 from h).curry] with n hn a b z hz
  exact joint_lines A n a b z (hn.self_of_nhdsSet _ hz)

end HeunSpectralTrees
