module

public import HeunSpectralTrees.Selection.GlueDevelop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transition functions of planar developments
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Classical

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {U V : Set ℂ} {a t z : ℂ} {G B R F P : ℂ → ℂ}

theorem affine_transition (hk : 0 < k) (ho : IsOpen V) (hc : IsPreconnected V)
    (hv : V.Nonempty) (hp : AnalyticOnNhd ℂ P V) (hf : AnalyticOnNhd ℂ F V)
    (hn : ∀ z ∈ V, deriv F z ≠ 0) (he : ∀ z ∈ V, deriv P z ^ k = deriv F z ^ k) :
    ∃ c d : ℂ, c^k = 1 ∧ ∀ z ∈ V, P z = c * F z + d := by
  let q := fun z ↦ deriv P z / deriv F z
  have hq : ContinuousOn q V := hp.deriv.continuousOn.div hf.deriv.continuousOn hn
  have h₁ (z) (hz : z ∈ V) : q z ^ k = 1 := by
    rw [show q z = deriv P z / deriv F z from rfl,div_pow,he z hz,div_self (pow_ne_zero _ (hn _ hz))]
  have hfin : (q '' V).Finite := by
    apply (nthRootsFinset k (1:ℂ)).finite_toSet.subset
    rintro _ ⟨u,hu,rfl⟩
    exact (mem_nthRootsFinset hk _).mpr (h₁ u hu)
  have hsub : (q '' V).Subsingleton := Set.not_nontrivial_iff.mp fun h ↦
    (hc.image q hq).infinite_of_nontrivial h hfin
  obtain ⟨x,hx⟩ := hv
  let L := fun z ↦ P z - q x * F z
  have hd (z) (hz : z ∈ V) : HasDerivAt L 0 z := by
    have h : deriv P z = q x * deriv F z := (div_eq_iff (hn _ hz)).mp
      (hsub (mem_image_of_mem q hz) (mem_image_of_mem q hx))
    have hl := (hp z hz).differentiableAt.hasDerivAt.sub
      ((hf z hz).differentiableAt.hasDerivAt.const_mul (q x))
    rwa [h,sub_self] at hl
  refine ⟨q x,L x,h₁ _ hx,fun z hz ↦ ?_⟩
  have h := ho.is_const_of_deriv_eq_zero hc
    (show DifferentiableOn ℂ L V from fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hd u hu).deriv) hz hx
  rw [← h,show L z = P z - q x * F z from rfl,add_sub_cancel]

def localDevelopment (a : ℂ) (R G : ℂ → ℂ) (z : ℂ) := (z-a)*G z / R z

theorem SectorDevelopment.local_deriv (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hz : z ∈ U) (hne : z ≠ a)
    (hr : AnalyticAt ℂ R z) (he : ∀ᶠ w in 𝓝 z, R w ^ k = w-a) :
    HasDerivAt (localDevelopment a R G) (B z / R z) z := by
  have hn : R z ≠ 0 := fun hh ↦ sub_ne_zero.mpr hne
    (by rw [← he.self_of_nhds,hh,zero_pow hk.ne'])
  have ht : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h₁ := (hasDerivAt_id' z).sub_const a
  have hd := hr.differentiableAt.hasDerivAt
  have h₂ := (hd.pow k).unique (h₁.congr_of_eventuallyEq he)
  have h₃ : (k:ℂ)*(z-a)*deriv R z = R z := by
    rw [← he.self_of_nhds]
    calc
      _ = R z * ((k:ℂ)*R z^(k-1)*deriv R z) := by
        rw [show R z ^ k = R z * R z ^ (k-1) by
          rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ k by omega)]]
        ring
      _ = _ := by rw [h₂,mul_one]
  have h₄ := h.euler _ hz
  rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at h₄
  convert! (h₁.mul (h.analytic_G z hz).differentiableAt.hasDerivAt).div hd hn using 1
  field_simp
  apply mul_left_cancel₀ ht
  simp only [Pi.mul_apply]
  linear_combination G z * h₃ - R z * h₄

end HeunSpectralTrees.Selection
