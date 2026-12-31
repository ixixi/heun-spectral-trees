module

public import HeunSpectralTrees.Selection.GluePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pullback to a parametrized flat region
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {U V : Set ℂ} {a t z : ℂ} {B G R g H : ℂ → ℂ}

theorem SectorDevelopment.map_deriv (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hz : g z ∈ U) (hne : g z ≠ a) (hg : AnalyticAt ℂ g z)
    (hr : AnalyticAt ℂ R z) (he : ∀ᶠ w in 𝓝 z, R w ^ k = g w-a) :
    HasDerivAt (fun w ↦ (g w-a)*G (g w) / R w) (B (g z) * deriv g z / R z) z := by
  have hn : R z ≠ 0 := fun hh ↦ sub_ne_zero.mpr hne
    (by rw [← he.self_of_nhds,hh,zero_pow hk.ne'])
  have ht : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hdg := hg.differentiableAt.hasDerivAt
  have h₁ := hdg.sub_const a
  have hd := hr.differentiableAt.hasDerivAt
  have h₂ := (hd.pow k).unique (h₁.congr_of_eventuallyEq he)
  have h₃ : (k:ℂ)*(g z-a)*deriv R z = R z * deriv g z := by
    rw [← he.self_of_nhds]
    calc
      _ = R z * ((k:ℂ)*R z^(k-1)*deriv R z) := by
        rw [show R z ^ k = R z * R z ^ (k-1) by
          rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ k by omega)]]
        ring
      _ = _ := by rw [h₂]
  have h₄ := h.euler _ hz
  rw [Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at h₄
  convert! (h₁.mul ((h.analytic_G _ hz).differentiableAt.hasDerivAt.comp z hdg)).div hd hn using 1
  field_simp
  apply mul_left_cancel₀ ht
  simp only [Pi.mul_apply,Function.comp_apply]
  linear_combination G (g z) * h₃ - R z * deriv g z * h₄

def flatImage (k : ℕ) (Q : ℂ[X]) (t : ℂ) (g H : ℂ → ℂ) (z : ℂ) : Prop :=
  AnalyticAt ℂ g z ∧ AnalyticAt ℂ H z ∧ g z ≠ t ∧ Q.eval (g z) ≠ 0 ∧
    deriv H z ≠ 0 ∧ (g z-t) * deriv g z ^ k = Q.eval (g z) * deriv H z ^ k

theorem flatImage.nonzero (h : flatImage k Q t g H z) (hk : 0 < k) :
    deriv g z ≠ 0 := by
  obtain ⟨_,_,_,hq,hn,he⟩ := h
  intro hz
  exact mul_ne_zero hq (pow_ne_zero _ hn) (by rw [← he,hz,zero_pow hk.ne',mul_zero])

theorem SectorDevelopment.map_constant (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (ho : IsOpen V) (hc : IsPreconnected V) (hv : V.Nonempty)
    (hs : MapsTo g V U) (hf : ∀ z ∈ V, flatImage k Q t g H z) :
    ∃ c : ℂ, ∀ z ∈ V,
      tipField a B G (g z) * deriv H z / deriv g z = H z + c := by
  let R := fun z ↦ B (g z) * deriv g z / deriv H z
  have hr (z) (hz : z ∈ V) : R z ^ k = g z-a := by
    obtain ⟨_,_,hn,_,hd,he⟩ := hf _ hz
    unfold R
    rw [div_pow,mul_pow,div_eq_iff (pow_ne_zero _ hd)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination B (g z) ^ k * he + deriv H z ^ k * h.power _ (hs hz)
  let P := fun z ↦ (g z-a)*G (g z) / R z
  have hp (z) (hz : z ∈ V) : HasDerivAt P (deriv H z) z := by
    have hg := (hf _ hz).1
    have hh := (hf _ hz).2.1
    have hn := (hf _ hz).nonzero hk
    have h₀ := (hf _ hz).2.2.2.2.1
    have hB := h.nonzero _ (hs hz)
    have he : g z ≠ a := fun he ↦ pow_ne_zero k (div_ne_zero (mul_ne_zero hB hn) h₀)
      ((hr z hz).trans (sub_eq_zero.mpr he))
    have hm := h.map_deriv (R := R) hk (hs hz) he hg
      ((((h.analytic_B _ (hs hz)).comp hg).mul hg.deriv).div hh.deriv h₀)
      (show ∀ᶠ w in 𝓝 z, R w ^ k = g w-a from (ho.eventually_mem hz).mono hr)
    have he' : B (g z) * deriv g z / R z = deriv H z := by unfold R; field_simp
    rwa [he'] at hm
  let L := fun z ↦ P z - H z
  have hd (z) (hz : z ∈ V) : HasDerivAt L 0 z := by
    have hh := (hp z hz).sub (hf z hz).2.1.differentiableAt.hasDerivAt
    rwa [sub_self] at hh
  obtain ⟨x,hx⟩ := hv
  refine ⟨L x,fun z hz ↦ ?_⟩
  have he := ho.is_const_of_deriv_eq_zero hc
    (show DifferentiableOn ℂ L V from fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv) hz hx
  rw [← he,show L z = P z - H z from rfl,add_sub_cancel]
  unfold tipField P R
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_div]

end HeunSpectralTrees.Selection

