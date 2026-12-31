module

public import HeunSpectralTrees.Selection.RankDifference
public import HeunSpectralTrees.Selection.RankScale

/-!
# Independent action differences modulo simultaneous scaling
-/

@[expose] public section

open Polynomial Filter Topology Set
open scoped Classical
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {κ : Type*} [Fintype κ]
    {e : Fin (k+1) → κ} {X : κ → ℂ}

theorem centre_scaling {γ : ℝ → ℂ} {f : Marked k → ℂ}
    (hγ : RayAt p γ) (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hX : p.1 = X ∘ e) (hf : AnalyticAt ℂ f p)
    (hnear : ∀ᶠ q in 𝓝 (p,γ), RayAt q.1 q.2 →
      (f q.1).re = metricHeight k (rootPolynomial q.1.1) q.1.2) :
    fderiv ℂ (onCentres e p.2 f) X (fun j ↦ X j - p.2) = 1 := by
  rw [(centres_chain hX hf).2]
  have h := action_scaling hγ hk hm hf hnear
  unfold scaleTangent at h
  rw [hX] at h
  exact h

theorem projective_rank (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0)
    (he : Function.Surjective e) (hX : p.1 = X ∘ e) :
    ∃ F : {γ // RayAt p γ} → Marked k → ℂ,
      (∀ γ, AnalyticAt ℂ (F γ) p) ∧
      (∀ γ, (F γ p).re = metricHeight k (rootPolynomial p.1) p.2) ∧
      (∀ᶠ q in 𝓝 p, IsGreatest (range fun γ ↦ (F γ q).re)
        (metricHeight k (rootPolynomial q.1) q.2)) ∧
      (∀ γ, ∀ᶠ q in 𝓝 (p,γ.val), RayAt q.1 q.2 →
        (F γ q.1).re = metricHeight k (rootPolynomial q.1.1) q.1.2) ∧
      let A := fun γ ↦ onCentres e p.2 (F γ)
      (∀ γ, AnalyticAt ℂ (A γ) X) ∧
      (∀ γ, fderiv ℂ (A γ) X (fun j ↦ X j - p.2) = 1) ∧
      (Function.Surjective (fun v : κ → ℂ ↦ fun γ ↦ fderiv ℂ (A γ) X v)) ∧
      ∀ i, fderiv ℂ (actionDifferences A i) X (fun j ↦ X j - p.2) = 0 ∧
        ∀ l : κ, ∀ y : {j // j ≠ i} → ℂ, ∃ v : κ → ℂ, v l = 0 ∧
          fderiv ℂ (actionDifferences A i) X v = y := by
  have : Finite {γ // RayAt p γ} := (shortestRay_count hk (natDegree_rootPolynomial p.1)
    (monic_rootPolynomial p.1) hm ht).2.1
  obtain ⟨F,ha,h₀,hd,hmax,hnear⟩ := variation_envelope hk hm ht
  have hc (γ) := (centres_chain hX (ha γ)).1
  have hscale (γ : {γ // RayAt p γ}) := centre_scaling γ.property hk hm hX (ha γ) (hnear γ)
  have hs := centres_surjective (fun γ : {γ // RayAt p γ} ↦ γ.property)
    Subtype.val_injective hk hm ht he hX ha hd
  refine ⟨F,ha,h₀,hmax,hnear,hc,hscale,hs,?_⟩
  have hn (l : κ) : X l - p.2 ≠ 0 := by
    obtain ⟨j,hj⟩ := he l
    rw [hX,eval_rootPolynomial,Finset.prod_ne_zero_iff] at ht
    rw [← hj]
    exact sub_ne_zero.mpr (sub_ne_zero.mp (ht j (Finset.mem_univ j))).symm
  intro i
  exact ⟨(differences_section hc hs hscale i (e 0) (hn _)).1,
    fun l ↦ (differences_section hc hs hscale i l (hn l)).2⟩

end HeunSpectralTrees.Selection
