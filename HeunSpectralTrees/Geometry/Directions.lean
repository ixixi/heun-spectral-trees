module

public import HeunSpectralTrees.Geometry.Cone
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # The discrete departure labels -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.Geometry

open Filter Polynomial
open scoped Topology

variable {k : ℕ} {Q : Polynomial ℂ} {t d q : ℂ}

/-- Off the divisor there are exactly k+1 *candidate* directions. -/
theorem card_departureDirections (k : ℕ) (hq : q ≠ 0) :
    (departureDirections k q).card = k+1 := by
  have hr := Complex.isPrimitiveRoot_exp (k + 1) (Nat.succ_ne_zero k)
  have h : q / (‖q‖ : ℂ) ≠ 0 := div_ne_zero hq
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq))
  have he : departureDirections k q = nthRootsFinset (k+1) (q / (‖q‖ : ℂ)) := by
    ext x
    rw [mem_departureDirections, mem_nthRootsFinset (Nat.succ_pos _)]
  rw [he, nthRootsFinset_def, Multiset.toFinset_card_of_nodup
    (hr.nthRoots_nodup h), hr.card_nthRoots,
    ite_eq_left (IsAlgClosed.exists_pow_nat_eq _ (Nat.succ_pos k))]

theorem norm_departureDirection (hq : q ≠ 0) (hd : d ∈ departureDirections k q) :
    ‖d‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.succ_ne_zero k)).mp
  rw [← norm_pow, mem_departureDirections.mp hd, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hq), one_pow]

/-- Take the unit direction in the k-th power of the transported arclength
equation. The secant and outgoing tangent approach the same direction. -/
theorem departure_of_arclength {γ : ℝ → ℂ} (hq : Q.eval t ≠ 0)
    (hγ : Tendsto γ (𝓝[>] 0) (𝓝 t))
    (harc : ∀ᶠ s in 𝓝[>] (0 : ℝ), (γ s - t) * (deriv γ s) ^ k = Q.eval (γ s))
    (hsec : Tendsto (fun s => (γ s - t) / (‖γ s - t‖ : ℂ)) (𝓝[>] 0) (𝓝 d))
    (htan : Tendsto (fun s => deriv γ s / (‖deriv γ s‖ : ℂ)) (𝓝[>] 0) (𝓝 d)) :
    d ∈ departureDirections k (Q.eval t) := by
  have hQ : Tendsto (fun s => Q.eval (γ s)) (𝓝[>] 0) (𝓝 (Q.eval t)) :=
    Q.continuous.continuousAt.tendsto.comp hγ
  have hnorm : Tendsto (fun s => (‖Q.eval (γ s)‖ : ℂ)) (𝓝[>] 0) (𝓝 (‖Q.eval t‖ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hQ.norm
  have hl := hQ.div hnorm (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq))
  rw [mem_departureDirections, pow_succ']
  refine tendsto_nhds_unique (hsec.mul (htan.pow k)) (hl.congr' ?_)
  filter_upwards [harc] with s hs
  rw [Pi.div_apply, ← hs, div_pow, div_mul_div_comm, norm_mul, norm_pow, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Local uniqueness of the initial-value problem is the only extra
ingredient needed to count rays once their departure labels are known. -/
theorem count_by_departure {R : Type*} (D : R → ℂ)
    (hD : ∀ b, D b ∈ departureDirections k q) (hi : Function.Injective D) :
    Finite R ∧ Nat.card R ≤ k+1 := by
  let f : R → ↥(departureDirections k q) := fun b => ⟨D b, hD b⟩
  have hf : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  have hfin := Finite.of_injective f hf
  refine ⟨hfin, (Nat.card_le_card_of_injective f hf).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_departureDirections_le k q

end HeunSpectralTrees.Geometry
