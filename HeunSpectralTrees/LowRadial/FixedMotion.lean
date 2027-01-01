module

public import HeunSpectralTrees.LowRadial.Monomial
public import HeunSpectralTrees.LowRadial.Vandermonde
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! # Relating variations of high degree to those of the interpolation basis -/

namespace HeunSpectralTrees.LowRadial
open Complex Set Filter Topology
noncomputable section

variable {k d : ℕ} {X : ℝ → Fin (k+1) → ℂ} {A : ℝ → Fin (k+1) → Arm}

def periodMap (x : Fin (k+1) → ℂ) (a : Fin (k+1) → Arm) (d : ℕ)
    (c : Fin (d+1) → ℂ) : Fin (k+1) → ℂ :=
  fun j => transported x (a j) c 0

theorem period_c1 (x : Fin (k+1) → ℂ) (a : Fin (k+1) → Arm) (d : ℕ) :
    ContDiffAt ℂ 1 (periodMap x a d) 0 :=
  contDiffAt_pi.mpr fun j => (moment_response x (a j) d 0).1

theorem period_mode (x : Fin (k+1) → ℂ) (a : Fin (k+1) → Arm) (i : Fin (d+1)) :
    fderiv ℂ (periodMap x a d) 0 (unitMode i) =
      fun j => (a j).eval (modeDensity x i.val) := by
  ext j
  have h := hasFDerivAt_pi'.mp (period_c1 x a d).differentiableAt_one.hasFDerivAt j
  have h' := congrArg (fun F : (Fin (d+1) → ℂ) →L[ℂ] ℂ => F (unitMode i)) h.fderiv
  exact h'.symm.trans (moment_mode x (a j) i)

def shift (x : Fin (k+1) → ℂ) (d : ℕ) :
    (Fin (d+1) → ℂ) →ₗ[ℂ] (Fin (k+1) → ℂ) where
  toFun c j := ∑ i, c i * x j ^ (i.val+1)
  map_add' a b := by ext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]

theorem shift_mode (x : Fin (k+1) → ℂ) (i : Fin (d+1)) :
    shift x d (unitMode i) = fun j => x j ^ (i.val+1) := by
  ext j
  simp [shift,unitMode,Pi.single_apply]

theorem shift_fixed (hs : StarTransport X A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (v : Fin (d+1) → ℂ) (hv : shift (X t) d v = 0) :
    fderiv ℂ (periodMap (X t) (A t) d) 0 v = 0 := by
  let F := periodMap (X t) (A t) d
  have hd : HasDerivAt (fun u : ℂ => u • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).smul_const v
  have hp : Tendsto (fun u : ℂ => (t,u • v)) (𝓝 0)
      ((𝓝[Icc (0:ℝ) 1] t) ×ˢ (𝓝 0)) := by
    have ht' : Tendsto (fun _ : ℂ => t) (𝓝 0) (𝓝[Icc (0:ℝ) 1] t) :=
      tendsto_const_nhdsWithin ht
    exact ht'.prodMk (by simpa using hd.continuousAt.tendsto)
  have he : (fun u : ℂ => F (u • v)) =ᶠ[𝓝 0] (fun _ => fun j => (A t j).moment 0) := by
    filter_upwards [hp.eventually (hs t ht d)] with u hu
    have hm (j) : move (u • v) (X t j) = X t j := by
      rw [move_expansion]
      change X t j + shift (X t) d (u • v) j = _
      rw [map_smul,hv,smul_zero]
      simp
    exact funext fun j => (hu hm j 0).symm
  have hf := (period_c1 (X t) (A t) d).differentiableAt_one.hasFDerivAt
  exact (hf.comp_hasDerivAt_of_eq 0 hd (by simp)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq he)

end
end HeunSpectralTrees.LowRadial
