module

public import HeunSpectralTrees.Geometry.UniformPower
public import HeunSpectralTrees.Geometry.Count

/-! # A locally continuous choice of discrete labels -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set
open scoped Topology

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {Q : Polynomial ℂ} {a : ℂ} {γ δ : ℝ → ℂ}
variable {g : ℂ → ℂ} {τ s : ℝ}

/-- A local inverse of the power map defined near the common
leading power, used to label directions by roots of unity. -/
def rootChart (n : ℕ) (g : ℂ → ℂ) : Set ℂ :=
  {w | AnalyticAt ℂ g w ∧ g w ^ n = w ∧ g w ≠ 0}

def branchLabel (k : ℕ) (g : ℂ → ℂ) (x : ℂ) : ℂ := x / g (x^(k+1))

theorem branchLabel_mem {x : ℂ} (hx : x^(k+1) ∈ rootChart (k+1) g) :
    branchLabel k g x ∈ nthRootsFinset (k+1) (1:ℂ) := by
  apply (mem_nthRootsFinset (Nat.succ_pos _) _).mpr
  rw [branchLabel,div_pow]
  exact (div_eq_iff (pow_ne_zero _ hx.2.2)).mpr (by rw [one_mul,hx.2.1])

theorem continuousAt_branchLabel {x : ℂ} (hx : x^(k+1) ∈ rootChart (k+1) g) :
    ContinuousAt (branchLabel k g) x :=
  continuousAt_id.div (hx.1.continuousAt.comp' (f := fun x : ℂ => x^(k+1)) (by fun_prop)) hx.2.2

theorem IsShortestRay.continuousOn_scaled (hγ : IsShortestRay k Q a γ) :
    ContinuousOn (scaledPosition k a γ) (Ioi 0) := by
  have hc : Continuous (departureScale k) :=
    continuous_id.rpow_const fun _ => Or.inr (by positivity)
  exact (hγ.2.1.sub continuous_const).continuousOn.div
    (Complex.continuous_ofReal.comp hc).continuousOn fun _ hs =>
      Complex.ofReal_ne_zero.mpr (departureScale_pos k hs).ne'

theorem IsShortestRay.constant_branchLabel (hγ : IsShortestRay k Q a γ)
    (h : ∀ r ∈ Ioc 0 τ, scaledPosition k a γ r ^ (k+1) ∈ rootChart (k+1) g)
    (hs : s ∈ Ioc 0 τ) :
    branchLabel k g (scaledPosition k a γ s) =
      branchLabel k g (scaledPosition k a γ τ) := by
  let q := fun r => branchLabel k g (scaledPosition k a γ r)
  have hc : ContinuousOn q (Ioc 0 τ) := fun r hr =>
    (continuousAt_branchLabel (h _ hr)).comp_continuousWithinAt
      (hγ.continuousOn_scaled.mono Ioc_subset_Ioi_self r hr)
  have hfin : (q '' Ioc 0 τ).Finite := by
    apply (nthRootsFinset (k+1) (1:ℂ)).finite_toSet.subset
    rintro _ ⟨r,hr,rfl⟩
    exact branchLabel_mem (h _ hr)
  have hsub : (q '' Ioc 0 τ).Subsingleton := Set.not_nontrivial_iff.mp fun hn =>
    (isPreconnected_Ioc.image q hc).infinite_of_nontrivial hn hfin
  exact hsub (mem_image_of_mem q hs)
    (mem_image_of_mem q (right_mem_Ioc.mpr (hs.1.trans_le hs.2)))

theorem IsShortestRay.eq_of_branchLabel (hγ : IsShortestRay k Q a γ)
    (hδ : IsShortestRay k Q a δ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval a ≠ 0) (hτ : 0 < τ)
    (hg : (coneExponent k:ℂ)^k * Q.eval a ∈ rootChart (k+1) g)
    (h : ∀ p, IsShortestRay k Q a p → ∀ r ∈ Ioc 0 τ,
      scaledPosition k a p r ^ (k+1) ∈ rootChart (k+1) g)
    (he : branchLabel k g (scaledPosition k a γ τ) =
      branchLabel k g (scaledPosition k a δ τ)) : γ = δ := by
  obtain ⟨b,hb,hb',hx⟩ := hγ.departure_coefficient hk hd hQ hm hq
  obtain ⟨c,_,hc',hy⟩ := hδ.departure_coefficient hk hd hQ hm hq
  have h₁ : b^(k+1) ∈ rootChart (k+1) g := hb'.symm ▸ hg
  have h₂ : c^(k+1) ∈ rootChart (k+1) g := hc'.symm ▸ hg
  have h₃ : branchLabel k g b = branchLabel k g c := by
    apply tendsto_nhds_unique_of_eventuallyEq
      ((continuousAt_branchLabel h₁).tendsto.comp hx) ((continuousAt_branchLabel h₂).tendsto.comp hy)
    filter_upwards [Ioo_mem_nhdsGT hτ] with s hs
    have hr : s ∈ Ioc 0 τ := ⟨hs.1,hs.2.le⟩
    exact (hγ.constant_branchLabel (h _ hγ) hr).trans
      (he.trans (hδ.constant_branchLabel (h _ hδ) hr).symm)
  rw [branchLabel,branchLabel,hb',hc'] at h₃
  have hbc := (div_left_inj' hg.2.2).mp h₃
  subst c
  exact hγ.eq_of_coefficient hδ hk hd hQ hm hq hb hx hy

/-- The same sampling time and root chart work for all nearby parameters
and for all their shortest rays. -/
theorem common_departure_chart (hk : 0 < k)
    (hm : ∀ z, (rootPolynomial ξ).rootMultiplicity z < k)
    (hq : (rootPolynomial ξ).eval a ≠ 0) :
    ∃ (g : ℂ → ℂ) (τ : ℝ), 0 < τ ∧ ∀ᶠ p in 𝓝 (ξ,a),
      (coneExponent k:ℂ)^k * (rootPolynomial p.1).eval p.2 ∈ rootChart (k+1) g ∧
      ∀ γ, IsShortestRay k (rootPolynomial p.1) p.2 γ → ∀ s ∈ Ioc 0 τ,
        scaledPosition k p.2 γ s ^ (k+1) ∈ rootChart (k+1) g := by
  let A := (coneExponent k:ℂ)^k * (rootPolynomial ξ).eval a
  have ha : A ≠ 0 := mul_ne_zero (pow_ne_zero _
    (Complex.ofReal_ne_zero.mpr (coneExponent_pos k).ne')) hq
  obtain ⟨g,hg⟩ := local_kth_root (Nat.succ_pos k)
    (show AnalyticAt ℂ (fun z : ℂ => z) A from analyticAt_id) ha
  have hV : rootChart (k+1) g ∈ 𝓝 A := by
    have hag : AnalyticAt ℂ g A := Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (hg.mono fun _ h => h.1)
    filter_upwards [hg,eventually_ne_nhds ha,hag.eventually_analyticAt] with w hw hw' hwg
    refine ⟨hwg,hw.2,fun h => hw' ?_⟩
    exact hw.2.symm.trans (by rw [h,zero_pow (Nat.succ_ne_zero _)])
  obtain ⟨τ,hτ,h⟩ := uniform_scaled_power hk hm hq hV
  exact ⟨g,τ,hτ,(((continuous_eval_labels k).tendsto (ξ,a)).const_mul
    ((coneExponent k:ℂ)^k)).eventually hV |>.and h⟩

end HeunSpectralTrees.Geometry
