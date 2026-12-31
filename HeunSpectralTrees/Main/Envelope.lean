module

public import HeunSpectralTrees.Main.LabelInverse

/-! # Descent of a local maximum of ray heights -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Selection Geometry Filter Topology Polynomial Set

variable {k : ℕ} {p : JointPoint k}

theorem labelled_single_branch (hk : 0 < k) (hx : jointOfRoots p ∈ oneRayDomain k)
    (h : ∃ f : {γ // IsShortestRay k (rootPolynomial p.1) p.2 γ} → JointPoint k → ℂ,
      (∀ γ, ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ (f γ) q) ∧
      ∀ᶠ q in 𝓝 p, IsGreatest (range fun γ => (f γ q).re)
        (metricHeight k (rootPolynomial q.1) q.2)) :
    ∃ f : JointPoint k → ℂ, ∀ᶠ q in 𝓝 p,
      DifferentiableAt ℂ f q ∧ centeredHeight (jointOfRoots q) = (f q).re := by
  obtain ⟨hm,hq,hn⟩ := (labelled_membership p).mp hx
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm p.2
  let i := (⟨γ,hγ⟩ : {γ // IsShortestRay k (rootPolynomial p.1) p.2 γ})
  refine ⟨fun q => f i q - (heightConstant k:ℂ),?_⟩
  filter_upwards [hf i,he] with q hq hmax
  obtain ⟨j,hj⟩ := hmax.1
  have hij : i = j := Subtype.ext (by_contra fun hne => hn ⟨_,_,i.property,j.property,hne⟩)
  refine ⟨hq.sub_const _,?_⟩
  rw [centeredHeight_label,Complex.sub_re,Complex.ofReal_re,hij]
  exact congrArg (· - heightConstant k) hj.symm

theorem fixed_envelope (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0)
    (h : ∃ f : {γ // IsShortestRay k (rootPolynomial p.1) p.2 γ} → JointPoint k → ℂ,
      (∀ γ, ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ (f γ) q) ∧
      ∀ᶠ q in 𝓝 p, IsGreatest (range fun γ => (f γ q).re)
        (metricHeight k (rootPolynomial q.1) q.2)) :
    FiniteEnvelopeAt (fun t => metricHeight k (rootPolynomial p.1) t - heightConstant k) p.2 := by
  classical
  obtain ⟨f,hf,he⟩ := h
  let I := {γ // IsShortestRay k (rootPolynomial p.1) p.2 γ}
  let : Finite I := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm hq).2.1
  let e : Fin (Nat.card I) ≃ I := (Finite.equivFin I).symm
  let l : ℂ → JointPoint k := fun t => (p.1,t)
  have hl : Differentiable ℂ l := by unfold l; fun_prop
  have ht : Tendsto l (𝓝 p.2) (𝓝 p) := hl.continuous.tendsto p.2
  refine ⟨Nat.card I,fun i t => (f (e i) (l t)).re - heightConstant k,?_,?_⟩
  · intro i
    have ha : AnalyticAt ℂ (f (e i) ∘ l) p.2 :=
      Complex.analyticAt_iff_eventually_differentiableAt.mpr
        ((ht.eventually (hf (e i))).mono fun t h => h.comp t (hl t))
    exact ((Complex.reCLM.analyticAt _).comp
      (ha.restrictScalars (𝕜:=ℝ))).sub analyticAt_const
  filter_upwards [ht.eventually he] with t hh
  constructor
  · obtain ⟨j,hj⟩ := hh.1
    refine ⟨e.symm j,?_⟩
    simp only [e.apply_symm_apply]
    exact congrArg (· - heightConstant k) hj
  · rintro _ ⟨i,rfl⟩
    exact sub_le_sub (hh.2 (mem_range_self (e i))) le_rfl

end HeunSpectralTrees
