module

public import HeunSpectralTrees.Selection.RankCentres

/-!
# Restriction to a stratum on which chosen root labels coincide
-/

@[expose] public noncomputable section

open Polynomial Filter Topology Set
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {p : Marked k} {ι κ : Type*} [Finite ι] [Fintype κ]
    {Γ : ι → ℝ → ℂ} {e : Fin (k+1) → κ} {X : κ → ℂ} {F : ι → Marked k → ℂ}

def repeatCentres (e : Fin (k+1) → κ) : (κ → ℂ) →L[ℂ] (Fin (k+1) → ℂ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (e j)

def onCentres (e : Fin (k+1) → κ) (t : ℂ) (F : Marked k → ℂ) (X : κ → ℂ) :=
  F (X ∘ e,t)

theorem centres_chain (hX : p.1 = X ∘ e) {f : Marked k → ℂ} (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (onCentres e p.2 f) X ∧
      ∀ v, fderiv ℂ (onCentres e p.2 f) X v = fderiv ℂ f p (v ∘ e,0) := by
  let g := fun Y ↦ (repeatCentres e Y,p.2)
  have h : g X = p := Prod.ext hX.symm rfl
  have ha : AnalyticAt ℂ g X := ((repeatCentres e).analyticAt X).prod analyticAt_const
  have hg := ((repeatCentres e).hasFDerivAt (x := X)).prodMk (hasFDerivAt_const p.2 X)
  have hdf : HasFDerivAt f (fderiv ℂ f p) (g X) := by rw [h]; exact hf.differentiableAt.hasFDerivAt
  have hh := hdf.comp (f := g) X hg
  exact ⟨(show AnalyticAt ℂ f (g X) by rwa [h]).comp ha,
    fun v ↦ congrArg (fun L : (κ → ℂ) →L[ℂ] ℂ ↦ L v) hh.fderiv⟩

theorem centres_surjective (hγ : ∀ i, RayAt p (Γ i))
    (hinj : Function.Injective Γ)
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (ht : (rootPolynomial p.1).eval p.2 ≠ 0)
    (he : Function.Surjective e) (hX : p.1 = X ∘ e)
    (ha : ∀ i, AnalyticAt ℂ (F i) p)
    (hd : ∀ i, ∀ v : Marked k, fderiv ℂ (F i) p v = (k:ℂ)⁻¹ *
      (v.2 * rayMoment (Γ i) p.2 - ∑ j, v.1 j * rayMoment (Γ i) (p.1 j))) :
    Function.Surjective (fun v : κ → ℂ ↦ fun i ↦ fderiv ℂ (onCentres e p.2 (F i)) X v) := by
  simp_rw [fun i ↦ (centres_chain hX (ha i)).2]
  exact centre_variation_surjective hγ hinj hk hm ht he hX hd

end HeunSpectralTrees.Selection
