module

public import HeunSpectralTrees.Periods.TurnBound
import Mathlib.Tactic.Linarith

/-! # Uniform angular estimates near the two ends of a shortest ray -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Periods
open Polynomial Filter Set Geometry
open scoped Topology Real ComplexConjugate

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ : ℝ → ℂ}

theorem uniform_end_turn (hγ : IsShortestRay k Q t γ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ r → R ≤ b → ∀ w, w ∉ range γ → ∀ A : ℝ → ℝ,
        ContinuousOn A (Ici 0) → (∀ u ∈ Ici 0, unitDirection (γ u-w) = phase (A u)) →
        |A b - A a| ≤ |A R - A r| + 4*π := by
  obtain ⟨P,hP,hpP⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ.ne_zero t
  have hp : P.eval t ≠ 0 := fun h => hpP (dvd_iff_isRoot.mpr h)
  have hmt := hm t
  have hh : Q.rootMultiplicity t + (k-Q.rootMultiplicity t+1) = k+1 := by omega
  obtain ⟨D,_,hl⟩ := cancelled_labels hk hd hQ hm hP hp hh
  have h := hl ⟨γ,hγ⟩
  have hD := conj_unit_pos (norm_departureDirection hp h.1)
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (positive_projection_limit h.2.2 hD)
  obtain ⟨hn,_,ht⟩ := hγ.terminal_directions hk hd hQ hm
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop r).and
    (eventually_ge_atTop (eventually_atTop.1
      (positive_projection_limit ht (conj_unit_pos hn))).choose)).exists
  have hlate := (eventually_atTop.1 (positive_projection_limit ht (conj_unit_pos hn))).choose_spec
  refine ⟨r,R,hr,hR,?_⟩
  intro a b ha ha' hb w hw A hc hf
  have hstart := hγ.project_mono hk hd hm ha (s := r) (a := conj (D ⟨γ,hγ⟩))
    (fun _ hx ↦ hr' ⟨ha.trans_lt hx.1,hx.2⟩)
  have hstop := hγ.project_mono hk hd hm (hr.le.trans hR) (s := b)
    (a := conj (terminalDirection γ)) (fun x hx ↦ hlate x (hR'.trans hx.1.le))
  have ht₁ := turn_bound hstart ha' hw
    (hc.mono (fun _ h ↦ ha.trans h.1)) (fun x hx ↦ hf x (ha.trans hx.1))
  have ht₂ := turn_bound hstop hb hw
    (hc.mono (fun _ h ↦ hr.le.trans (hR.trans h.1)))
    (fun x hx ↦ hf x (hr.le.trans (hR.trans hx.1)))
  rw [show A b - A a = (A b - A R) + (A R - A r) + (A r - A a) by ring]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add ht₂ (le_refl _))) ht₁).trans (by linarith [Real.pi_pos]))

end HeunSpectralTrees.Periods
