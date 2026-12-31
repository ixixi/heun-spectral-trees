module

public import HeunSpectralTrees.Selection.GlueTransition
public import HeunSpectralTrees.Selection.GlueSide
import Mathlib.Tactic.FieldSimp

/-!
# The single-valued vector field of dilation about the tip
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {Q : ℂ[X]} {U V : Set ℂ} {a t z : ℂ} {G B F : ℂ → ℂ}

def tipField (a : ℂ) (B G : ℂ → ℂ) (z : ℂ) := (z-a)*G z / B z

def flatBranch (k : ℕ) (Q : ℂ[X]) (t : ℂ) (F : ℂ → ℂ) (z : ℂ) : Prop :=
  z ≠ t ∧ Q.eval z ≠ 0 ∧ AnalyticAt ℂ F z ∧ deriv F z ^ k = (z-t) / Q.eval z

theorem flatBranch.nonzero (h : flatBranch k Q t F z) (hk : 0 < k) :
    deriv F z ≠ 0 := by
  intro he
  exact div_ne_zero (sub_ne_zero.mpr h.1) h.2.1
    (by rw [← h.2.2.2,he,zero_pow hk.ne'])

theorem SectorDevelopment.field_analytic (h : SectorDevelopment k Q t a U B G) :
    AnalyticOnNhd ℂ (tipField a B G) U :=
  fun _ hz ↦ ((analyticAt_id.sub analyticAt_const).mul (h.analytic_G _ hz)).div
    (h.analytic_B _ hz) (h.nonzero _ hz)

theorem SectorDevelopment.field_constant (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (ho : IsOpen V) (hc : IsPreconnected V) (hv : V.Nonempty)
    (hs : V ⊆ U) (hf : ∀ z ∈ V, flatBranch k Q t F z) :
    ∃ c : ℂ, ∀ z ∈ V, tipField a B G z * deriv F z = F z + c := by
  let R := fun z ↦ B z / deriv F z
  have hr (z) (hz : z ∈ V) : R z ^ k = z-a := by
    have hh := hf _ hz
    have hn := sub_ne_zero.mpr hh.1
    rw [show R z = B z / deriv F z from rfl,div_pow,hh.2.2.2,div_div_eq_mul_div,
      h.power z (hs hz),mul_div_cancel_left₀ _ hn]
  have hp (z) (hz : z ∈ V) : HasDerivAt (localDevelopment a R G) (deriv F z) z := by
    have hn := (hf _ hz).nonzero hk
    have hB := h.nonzero z (hs hz)
    have he : z ≠ a := fun he ↦ pow_ne_zero k (div_ne_zero hB hn)
      ((hr z hz).trans (sub_eq_zero.mpr he))
    have hh := h.local_deriv (R := R) hk (hs hz) he
      ((h.analytic_B _ (hs hz)).div (hf z hz).2.2.1.deriv hn)
      (show ∀ᶠ w in 𝓝 z, R w ^ k = w-a from (ho.eventually_mem hz).mono hr)
    have he' : B z / R z = deriv F z := by unfold R; field_simp
    rwa [he'] at hh
  let L := fun z ↦ localDevelopment a R G z - F z
  have hd (z) (hz : z ∈ V) : HasDerivAt L 0 z := by
    have hh := (hp z hz).sub (hf z hz).2.2.1.differentiableAt.hasDerivAt
    rwa [sub_self] at hh
  obtain ⟨x,hx⟩ := hv
  refine ⟨L x,fun z hz ↦ ?_⟩
  have he := ho.is_const_of_deriv_eq_zero hc
    (show DifferentiableOn ℂ L V from fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w hw).deriv) hz hx
  rw [← he,show L z = localDevelopment a R G z - F z from rfl,add_sub_cancel]
  unfold tipField localDevelopment R
  rw [div_div_eq_mul_div,div_mul_eq_mul_div]

theorem SectorDevelopment.field_extension (h : SectorDevelopment k Q t a U B G)
    (hk : 0 < k) (hx : z ∈ closure U) (hp : SidePatch U z)
    (hf : ∀ᶠ w in 𝓝 z, flatBranch k Q t F w) :
    ∃ c : ℂ, ∀ᶠ w in 𝓝[U] z, tipField a B G w = (F w + c) / deriv F w := by
  obtain ⟨V,hV,ho,hc,hs⟩ := hp _ hf
  have : (𝓝[U] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨c,hc'⟩ := h.field_constant hk ho hc (nonempty_of_mem hV)
    (hs.trans inter_subset_left) (fun w hw ↦ (hs hw).2)
  refine ⟨c,?_⟩
  filter_upwards [hV,hf.filter_mono nhdsWithin_le_nhds] with w hw hw'
  exact (eq_div_iff (hw'.nonzero hk)).mpr (hc' _ hw)

end HeunSpectralTrees.Selection
