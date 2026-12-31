module

public import HeunSpectralTrees.Main.Envelope
public import HeunSpectralTrees.Geometry.LocalEnvelope

/-! # Consequences of the local ray formula used for spectral selection -/
@[expose] public noncomputable section
namespace HeunSpectralTrees

open Selection Geometry Filter Topology Polynomial Set
variable {k : ℕ}

/-- A local formula on labelled root space. The branches are indexed by the
actual shortest rays of the metric at the central configuration. -/
def LocalRayFormula (k : ℕ) : Prop :=
  ∀ p : JointPoint k, (∀ z, (rootPolynomial p.1).rootMultiplicity z < k) →
    (rootPolynomial p.1).eval p.2 ≠ 0 →
    ∃ f : {γ // IsShortestRay k (rootPolynomial p.1) p.2 γ} → JointPoint k → ℂ,
      (∀ γ, ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ (f γ) q) ∧
      ∀ᶠ q in 𝓝 p, IsGreatest (range fun γ => (f γ q).re)
        (metricHeight k (rootPolynomial q.1) q.2)

theorem local_ray_formula (hk : 0 < k) : LocalRayFormula k :=
  fun p hm hq => labelled_envelope (p := p) hk hm hq

theorem LocalRayFormula.analytic (h : LocalRayFormula k) (hk : 0 < k)
    (x : JointPoint k) (hx : x ∈ oneRayDomain k) (hs : (monicPolynomial x.1).Separable)
    (a b : JointPoint k) (z : ℂ) (hz : x = a + z • b) :
    AnalyticAt ℝ (fun s : ℂ => centeredHeight (a+s • b)) z := by
  obtain ⟨p,rfl⟩ := joint_surjective k x
  obtain ⟨hm,hq,_⟩ := (labelled_membership p).mp hx
  exact analytic_along_line (label_to_coefficient ((labelled_simple p).mp hs)
    (labelled_single_branch hk hx (h p hm hq))) a b z hz

theorem LocalRayFormula.envelope (h : LocalRayFormula k) (hk : 0 < k)
    {Q : ℂ[X]} (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) {t : ℂ} (hq : Q.eval t ≠ 0) :
    FiniteEnvelopeAt (fun w => metricHeight k Q w - heightConstant k) t := by
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have he := rootPolynomial_of_monic hQ hξ
  rw [← he] at hm hq ⊢
  exact fixed_envelope (p:=(ξ,t)) hk hm hq (h (ξ,t) hm hq)

end HeunSpectralTrees
