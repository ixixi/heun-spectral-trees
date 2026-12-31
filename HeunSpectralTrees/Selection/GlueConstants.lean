module

public import HeunSpectralTrees.Selection.GlueApexSide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Exact tips of the two folded strips
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real ComplexConjugate
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t D a : ℂ} {Γ : Bool → ℝ → ℂ}
    {F G B K : ℂ → ℂ} {c : Bool → ℂ} {L : ℝ}

def wedgeLength (k : ℕ) (L : ℝ) : ℝ := L/(2*Real.sin (π/k))
def wedgeTip (k : ℕ) (L : ℝ) : ℂ := (wedgeLength k L : ℂ) * phase (π/k)
def bothTips (k : ℕ) (L : ℝ) (i : Bool) : ℂ :=
  if i then conj (wedgeTip k L) else wedgeTip k L

theorem halfGap_bounds (hk : 2 ≤ k) : π/(k:ℝ) ∈ Ioo 0 π := by
  have hn : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  exact ⟨div_pos Real.pi_pos (zero_lt_one.trans hn),div_lt_self Real.pi_pos hn⟩

theorem flatGap_bounds (hk : 2 ≤ k) : flatGap k ∈ Ioo 0 (2*π) := by
  have hh := halfGap_bounds hk
  rw [flatGap,mul_div_assoc]
  constructor <;> linarith [hh.1,hh.2]

theorem wedgeLength_pos (hk : 2 ≤ k) (hl : 0 < L) : 0 < wedgeLength k L :=
  div_pos hl (mul_pos zero_lt_two
    (Real.sin_pos_of_pos_of_lt_pi (halfGap_bounds hk).1 (halfGap_bounds hk).2))

theorem wedgeTip_conj (k : ℕ) (L : ℝ) :
    conj (wedgeTip k L) = (wedgeLength k L:ℂ)*phase (-(π/(k:ℝ))) := by
  rw [wedgeTip,map_mul,Complex.conj_ofReal,phase,phase,← Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]

theorem wedgeTip_width (hk : 2 ≤ k) (L : ℝ) :
    wedgeTip k L - conj (wedgeTip k L) = (L:ℂ) * Complex.I := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (halfGap_bounds hk).1 (halfGap_bounds hk).2
  have hn := Complex.ofReal_ne_zero.mpr hs.ne'
  rw [wedgeTip_conj,wedgeTip,phase,phase,Complex.exp_mul_I,Complex.exp_mul_I,Complex.ofReal_neg,
    Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_sin,wedgeLength,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp
  ring

theorem wedgeTip_angle (k : ℕ) (L : ℝ) :
    phase (flatGap k) * conj (wedgeTip k L) = wedgeTip k L := by
  rw [wedgeTip_conj,mul_left_comm,← phase_add,flatGap,mul_div_assoc,
    show 2*(π/(k:ℝ)) + -(π/(k:ℝ)) = π/(k:ℝ) by ring]
  rfl

theorem seam_solution (hk : 2 ≤ k) (hc : c true = c false + (L:ℂ)*Complex.I)
    (ha : phase (flatGap k) * c true = c false) :
    ∀ i, c i = -bothTips k L i := by
  have hne : phase (flatGap k) ≠ 1 := by
    intro he
    exact phase_gap_ne (show flatGap k - 0 ∈ Ioo 0 (2*π) by simpa using flatGap_bounds hk)
      (he.trans (by simp [phase]))
  have hh : c true + conj (wedgeTip k L) = c false + wedgeTip k L := by
    rw [hc,← wedgeTip_width hk,add_assoc,sub_add_cancel]
  have he : c true + conj (wedgeTip k L) = 0 := by
    apply (mul_eq_zero.mp (show (phase (flatGap k)-1)*(c true + conj (wedgeTip k L)) = 0 from
      by rw [sub_mul,mul_add,ha,wedgeTip_angle,one_mul,hh,sub_self])).resolve_left
    exact sub_ne_zero.mpr hne
  intro i
  cases i
  · exact eq_neg_of_add_eq_zero_left (hh.symm.trans he)
  · exact eq_neg_of_add_eq_zero_left he

theorem ApexLines.apex_constant (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K)
    (hc : SeamFormula Γ a B K c) :
    let g := wedgeInverse k G D
    (∀ i, c i = -bothTips k (seamWidth Γ) i) ∧
      ∀ᶠ w in leftEnd, w.im ∈ Ioo 0 (flatGap k) →
        tipField a B K (g w) * Complex.exp w / deriv g w =
          Complex.exp w - wedgeTip k (seamWidth Γ) := by
  obtain ⟨R,hf,hm⟩ := h.apex_band hγ ha hd
  have hg := (flatGap_bounds hγ.order).1
  obtain ⟨d,h₁,h₂⟩ := h.constant hγ ha hd hc hm hf hg
  have h₀ : d = c false := by
    simpa [edgeHeight,phase] using h₂ false 0 (left_mem_Icc.mpr hg.le) (by simp [edgeHeight])
  have he := h₂ true _ (right_mem_Icc.mpr hg.le) (by rw [stretch_gap hγ.pos]; rfl)
  obtain ⟨P,U,hC⟩ := cylinder_chart hγ.pos (natDegree_rootPolynomial ξ)
    (monic_rootPolynomial ξ) hγ.mult t
  have hs := seam_solution hγ.order (hγ.outer_gap hd hc hC).1 (he.symm.trans h₀)
  refine ⟨hs,?_⟩
  filter_upwards [(tendsto_comap (f := Complex.re) (x := atBot)).eventually
    (eventually_lt_atBot R)] with w hw hi
  rw [h₁ w ⟨hw,hi⟩,h₀,hs,sub_eq_add_neg]
  rfl

theorem AdjacentPair.constants (h : AdjacentPair ξ t Γ)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K) :
    SeamFormula Γ a B K (fun i ↦ -bothTips k (seamWidth Γ) i) := by
  obtain ⟨F,G,ha⟩ := apex_chart h.pos h.mark
  obtain ⟨D,hD⟩ := h.apex_lines ha
  obtain ⟨c,hc⟩ := h.seam_constants hd
  have he := (hD.apex_constant h ha hd hc).1
  intro i s hs
  exact (hc i s hs).trans (congrArg ((s:ℂ) + ·) (he i))

end HeunSpectralTrees.Selection
