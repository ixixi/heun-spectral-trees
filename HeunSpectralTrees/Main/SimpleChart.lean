module

public import HeunSpectralTrees.Main.SimpleOpen

/-! # The open set of simple configurations with unique departures -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open MeasureTheory Set Filter Metric Polynomial Geometry
open scoped Topology

variable {k : ℕ}

theorem simple_chart_injective {ξ : Fin (k+1) → ℂ}
    (hk : 1 < k) (hin : Function.Injective ξ) (i : Fin (k+1))
    (hu : ¬ IsTie k (rootPolynomial ξ) (ξ i)) :
    ∀ᶠ η in 𝓝 ξ, ¬ IsTie k (rootPolynomial η) (η i) := by
  cases k with
  | zero => omega
  | succ k =>
  obtain ⟨g,τ,hτ,h⟩ := common_simple_chart hk hin i
  have hm := injective_multiplicity hk hin
  have hk' := Nat.succ_pos k
  obtain ⟨γ,hγ,_⟩ := exists_shortestRay hk' (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) hm (ξ i)
  let s : Set ℂ := {z | z ∈ nthRootsFinset (k+1) (1:ℂ) ∧ z ≠ branchLabel k g (deriv γ τ)}
  have hs : IsClosed s := ((nthRootsFinset (k+1) (1:ℂ)).finite_toSet.subset
    (show s ⊆ _ from fun _ hz => hz.1)).isClosed
  have hv : deriv γ τ ^ (k+1) ∈ rootChart (k+1) g := by
    have hγ' := hγ
    rw [← moving_labels ξ i] at hγ'
    rw [(regular_at_label hk hin i).velocity_pow hk' hγ' hτ]
    exact h.self_of_nhds γ hγ _ (right_mem_Icc.mpr hτ.le)
  have hU := (continuousAt_branchLabel hv).preimage_mem_nhds
    (hs.isOpen_compl.mem_nhds (show branchLabel k g (deriv γ τ) ∉ s from fun h => h.2 rfl))
  have hp : Tendsto (fun η : Fin (k+1+1) → ℂ => (η,η i)) (𝓝 ξ) (𝓝 (ξ,ξ i)) :=
    tendsto_id.prodMk_nhds ((continuous_apply i).tendsto ξ)
  filter_upwards [h,hp.eventually (some_label_nearby hk' hm hγ hu hτ _ hU),
    eventually_refines_labels ξ] with η he hh hη
  have hr := regular_at_label hk (fun _ _ e => hin (hη _ _ e)) i
  have ha (δ : ℝ → ℂ) (hδ : IsShortestRay (k+1) (rootPolynomial η) (η i) δ) :
      branchLabel k g (deriv δ τ) = branchLabel k g (deriv γ τ) := by
    have hδ' := hδ
    rw [← moving_labels η i] at hδ'
    have hd : deriv δ τ ^ (k+1) ∈ rootChart (k+1) g := by
      rw [hr.velocity_pow hk' hδ' hτ]
      exact he _ hδ _ (right_mem_Icc.mpr hτ.le)
    exact by_contra fun hn => hh δ hδ ⟨branchLabel_mem hd,hn⟩
  rintro ⟨δ,ρ,hδ,hρ,hne⟩
  have eq := (ha δ hδ).trans (ha ρ hρ).symm
  rw [← moving_labels η i] at hδ hρ he
  exact hne (hr.eq_of_velocity_label hδ hρ hτ he eq)

def leafConfigurations (k : ℕ) : Set (Fin (k+1) → ℂ) :=
  {ξ | Function.Injective ξ ∧ ∀ i, ¬ IsTie k (rootPolynomial ξ) (ξ i)}

theorem leaf_configurations_open (hk : 1 < k) : IsOpen (leafConfigurations k) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ξ ⟨hin,hu⟩
  have h : ∀ᶠ η in 𝓝 ξ, ∀ i, ¬ IsTie k (rootPolynomial η) (η i) :=
    eventually_all.mpr fun i => simple_chart_injective hk hin i (hu i)
  filter_upwards [h,eventually_refines_labels ξ] with η he hη
  exact ⟨fun _ _ hh => hin (hη _ _ hh),he⟩

end HeunSpectralTrees.Planar
