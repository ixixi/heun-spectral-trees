module

public import HeunSpectralTrees.Selection.GlueApexLine
public import HeunSpectralTrees.Selection.GlueEndEdge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two directions bounding a normalized cone wedge
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t D : ℂ} {Γ : Bool → ℝ → ℂ} {F G : ℂ → ℂ}

def apexGap (k : ℕ) : ℝ := 2*π/((k:ℝ)+1)
def flatGap (k : ℕ) : ℝ := 2*π/(k:ℝ)
def stretch (k : ℕ) : ℝ := (k:ℝ) / ((k:ℝ)+1)

theorem apexGap_mem (hk : 0 < k) : apexGap k ∈ Ioo 0 (2*π) := by
  refine ⟨by unfold apexGap; positivity,?_⟩
  exact div_lt_self Real.two_pi_pos (lt_add_of_pos_left _ (by exact_mod_cast hk))

theorem stretch_pos (hk : 0 < k) : 0 < stretch k := by unfold stretch; positivity

theorem stretch_gap (hk : 0 < k) : stretch k * flatGap k = apexGap k := by
  unfold stretch flatGap apexGap
  field_simp

theorem stretch_full (k : ℕ) : apexGap k + stretch k * (2*π) = 2*π := by
  unfold stretch apexGap
  field_simp
  ring

def ApexLines (k : ℕ) (F G : ℂ → ℂ) (Γ : Bool → ℝ → ℂ) (D : ℂ) : Prop :=
  D^(k+1) = 1 ∧ ∀ i, ∀ᶠ s in 𝓝[>] (0:ℝ),
    let u := phase (edgeHeight (apexGap k) i) * D * (departureScale k s:ℂ)
    F (Γ i s) = u ∧ G u = Γ i s

theorem AdjacentPair.apex_lines (h : AdjacentPair ξ t Γ) (hc : ApexChart ξ t F G) :
    ∃ D, ApexLines k F G Γ D := by
  obtain ⟨a,b,c,d,hA,hC,hg⟩ := sector_pair (h.ray true) (h.ray false)
    (h.injective.ne (by decide)) h.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) h.mult h.mark
  have hg' : a-c = apexGap k := by
    have hh := sector_pair_count h.ray h.injective h.pos h.mult h.mark hA hC hg
    have hm : ((crossedRoots ξ (Γ true) (Γ false)).card : ℝ) = 1 := by rw [h.gap,Nat.cast_one]
    unfold crossedRoots at hm
    rw [hm] at hh
    rw [apexGap,eq_div_iff (by positivity : (k:ℝ)+1 ≠ 0),mul_comm]
    exact (div_eq_one_iff_eq Real.two_pi_pos.ne').mp hh.symm
  let D := unitDirection (deriv F t) * phase c
  have he : phase (apexGap k) * D = unitDirection (deriv F t) * phase a := by
    unfold D
    rw [mul_left_comm,← phase_add,← hg',sub_add_cancel]
  refine ⟨D,(hc.line (h.ray false) h.pos h.mult hC).1,?_⟩
  intro i
  cases i
  · simpa [edgeHeight,phase,D] using (hc.line (h.ray false) h.pos h.mult hC).2
  · simp only [edgeHeight,ite_true,he]
    exact (hc.line (h.ray true) h.pos h.mult hA).2

end HeunSpectralTrees.Selection
