module

public import HeunSpectralTrees.Main.RayTrace

/-! # An exact difference of terminal and initial bank values -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex
open scoped Real ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {c : ι → ℂ}

def initialTrace (F : ℂ → ℂ) (γ : ℝ → ℂ) :=
  limUnder (𝓝[>] 0) (bankTrace F γ 1)

def terminalTrace (F : ℂ → ℂ) (γ : ℝ → ℂ) :=
  limUnder atTop (bankTrace F γ 1)

theorem trace_ends (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ))
    (hc : ∑ i, c i = 0) (ht : weightedField Γ c t = 0) (i : ι) :
    let F := weightedField Γ c
    let D := rationalPart ξ t F
    Tendsto (bankTrace F (Γ i) 1) atTop (𝓝 (terminalTrace F (Γ i))) ∧
    Tendsto (bankTrace F (Γ i) 1) (𝓝[>] 0) (𝓝 (initialTrace F (Γ i))) ∧
    flux D (Γ i) = terminalTrace F (Γ i) - initialTrace F (Γ i) := by
  intro F D
  have hk' : 0 < k := by omega
  have hn := neutral_cancellation hγ hk' hd hQ hm hq hξ hc ht
  have hi := tangent_integrable (hγ i) hk hd hQ hm hq hξ ht hn.1 hn.2
  have h (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : HasDerivAt (bankTrace F (Γ i) 1)
      (deriv (Γ i) s ^ 2 * D (Γ i s)) s := by
    obtain ⟨_,_,_,_,_,hb⟩ := bank_chart hγ hk' hd hQ hm hq hξ c hs i
    exact hb.trace_derivative (hγ i).2.1 ((hγ i).differentiableAt hk' hd hm hs) one_ne_zero
  obtain ⟨hu,hv⟩ := trace_ftc h hi
  have he : initialTrace F (Γ i) = terminalTrace F (Γ i) - flux D (Γ i) := hv.limUnder_eq
  exact ⟨hu,by rw [he]; exact hv,by rw [he,sub_sub_cancel]⟩

theorem trace_energy (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 1 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hinj : Function.Injective Γ)
    (hc : ∑ i, c i = 0) (ht : weightedField Γ c t = 0) (hn : ∃ i, c i ≠ 0) :
    let F := weightedField Γ c
    0 < (∑ i, conj (c i) * (terminalTrace F (Γ i) - initialTrace F (Γ i))).re := by
  intro F
  obtain ⟨ξ,hξ⟩ := exists_root_labels hd
  have hp := energy_positive hγ hk hd hQ hm hq hξ hinj hc ht hn
  have he (i : ι) : flux (rationalPart ξ t F) (Γ i) =
      terminalTrace F (Γ i) - initialTrace F (Γ i) := (trace_ends hγ hk hd hQ hm hq hξ hc ht i).2.2
  simp_rw [← he]
  rw [← conj_re]
  simp only [map_sum,map_mul,conj_conj]
  exact hp

end HeunSpectralTrees.Energy
