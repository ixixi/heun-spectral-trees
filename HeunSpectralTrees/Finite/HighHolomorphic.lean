module

public import HeunSpectralTrees.Finite.HighStrips

@[expose] public section

/-! # The Cauchy–Riemann equations in the common arclength coordinate -/

namespace HeunSpectralTrees.Finite.High

open Real Set Filter Topology

noncomputable section

namespace Radii

variable {k : ℕ} (r : Radii k)

def coordinate (j : Fin (k+1)) (s : ℝ) :=
  Strip.chi r.hk0 (r.hr j) (log s)

theorem dcoordinate (j : Fin (k+1)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (r.coordinate j) (Strip.radial r.hk0 (r.hr j) (log s))⁻¹ s := by
  have hd := (Strip.dchi r.hk0 (r.hr j) (log s)).comp s (hasDerivAt_log hs.ne')
  rw [exp_log hs,div_mul_eq_mul_div,mul_inv_cancel₀ hs.ne',one_div] at hd
  exact hd

theorem dcoordinate_clock (j : Fin (k+1)) (t : ℝ) :
    HasDerivAt (r.coordinate j) (r.sectors.clock.ρ j t)⁻¹ (r.sectors.clock.s t) := by
  have hd := r.dcoordinate j (r.sectors.clock.hs t)
  change HasDerivAt _ (Strip.radial _ _ (log (exp _)))⁻¹ _ at hd
  rw [log_exp] at hd
  exact hd

def pullback (F : Fin (k+1) → ℂ → ℂ) : StripField k :=
  fun j s φ => F j (r.coordinate j s + Complex.I*φ)

theorem cauchy_pullback {F : Fin (k+1) → ℂ → ℂ}
    (h : ∀ j χ, ∀ φ ∈ Ioo (0:ℝ) (2*π/k),
      DifferentiableAt ℂ (F j) ((χ:ℝ) + Complex.I*φ)) :
    Cauchy r.sectors.clock (r.pullback F) := by
  intro j t φ hφ
  let x := r.sectors.clock
  let w : ℂ := r.coordinate j (x.s t)+Complex.I*φ
  have hh : HasDerivAt (F j) (deriv (F j) w) w := (h j _ _ hφ).hasDerivAt
  have hd := (r.dcoordinate_clock j t).ofReal_comp.add_const (Complex.I*φ)
  refine ⟨_,hh.comp_of_eq _ hd rfl,?_⟩
  have he := ((hasDerivAt_id' φ).ofReal_comp.const_mul Complex.I).const_add
    (r.coordinate j (x.s t):ℂ)
  have hc := hh.comp_of_eq _ he rfl
  have hn := Complex.ofReal_ne_zero.mpr (x.hρ j t).ne'
  have heq : Complex.I*↑(x.ρ j t)*(deriv (F j) w*↑((x.ρ j t)⁻¹)) =
      deriv (F j) w*(Complex.I*(↑(1:ℝ):ℂ)) := by
    rw [Complex.ofReal_inv,Complex.ofReal_one]
    field_simp
  rw [heq]
  exact hc

end Radii
end
end HeunSpectralTrees.Finite.High
