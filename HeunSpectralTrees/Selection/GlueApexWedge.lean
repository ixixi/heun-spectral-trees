module

public import HeunSpectralTrees.Selection.GlueWindow
public import HeunSpectralTrees.Selection.GlueApexAvoid
public import HeunSpectralTrees.Selection.GlueEndGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching the two traces of the exponential development
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial
open scoped Real
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {k : ℕ} {ξ : Fin (k+1) → ℂ} {t D a : ℂ} {Γ : Bool → ℝ → ℂ}
    {F G B K : ℂ → ℂ} {c : Bool → ℂ} {R u v y : ℝ}

theorem ApexLines.velocity (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G) (i : Bool)
    (hy : phase (stretch k*y) = phase (edgeHeight (apexGap k) i)) :
    let g := wedgeInverse k G D
    ∀ᶠ s in atBot, g (onLine y s) = Γ i (Real.exp s) ∧
      deriv g (onLine y s) = deriv (Γ i) (Real.exp s) * (Real.exp s:ℂ) := by
  let g := wedgeInverse k G D
  have hline : Tendsto (onLine y) atBot leftEnd := tendsto_comap_iff.mpr
    (tendsto_id.congr (fun s ↦ (onLine_parts y s).1.symm))
  have he := h.trace i y hy
  obtain ⟨S,hS⟩ := eventually_atBot.mp he
  filter_upwards [he,eventually_lt_atBot S,
    hline.eventually (ha.flat hγ.pos hγ.mark h.1)] with s hs hs' ha'
  have hder := (hγ.ray i).differentiableAt hγ.pos (natDegree_rootPolynomial ξ)
    hγ.mult (Real.exp_pos s)
  have hg := ha'.1.differentiableAt.hasDerivAt.comp s (onLine_derivative y s)
  rw [mul_one] at hg
  refine ⟨hs,hg.unique ?_⟩
  have hh := hder.hasDerivAt.scomp s (Real.hasDerivAt_exp s)
  rw [Complex.real_smul,mul_comm] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hs'] with r hr
  exact hS r hr.le

theorem ApexLines.constant (h : ApexLines k F G Γ D) (hγ : AdjacentPair ξ t Γ)
    (ha : ApexChart ξ t F G)
    (hd : SectorDevelopment k (rootPolynomial ξ) t a (pairSector Γ) B K)
    (hc : SeamFormula Γ a B K c)
    (hm : MapsTo (wedgeInverse k G D) (leftBand R u v) (pairSector Γ))
    (hf : ∀ w : ℂ, w.re < R →
      flatImage k (rootPolynomial ξ) t (wedgeInverse k G D) Complex.exp w) (huv : u < v) :
    let g := wedgeInverse k G D
    ∃ d : ℂ, (∀ z ∈ leftBand R u v,
      tipField a B K (g z) * Complex.exp z / deriv g z = Complex.exp z + d) ∧
      ∀ i y, y ∈ Icc u v → phase (stretch k*y) = phase (edgeHeight (apexGap k) i) →
        d = phase y * c i := by
  let g := wedgeInverse k G D
  obtain ⟨w,hw⟩ := exists_between huv
  have hn : (leftBand R u v).Nonempty := by
    refine ⟨onLine w (R-1),?_⟩
    simpa only [leftBand,mem_ofPred_eq,mem_Ioo,(onLine_parts _ _).1,(onLine_parts _ _).2] using
      And.intro (show R-1 < R by linarith) hw
  obtain ⟨d,hc'⟩ := hd.map_constant hγ.pos (leftBand_open _ _ _) (leftBand_connected _ _ _)
    hn hm (fun w hw ↦ hf w hw.1)
  refine ⟨d,fun z hz ↦ ?_,?_⟩
  · simpa only [(Complex.hasDerivAt_exp z).deriv] using hc' _ hz
  intro i y hy he
  obtain ⟨s,hs,h₁,h₂⟩ := ((eventually_lt_atBot R).and (h.velocity hγ ha i he)).exists
  have hw' := leftBand_closure hs huv hy
  have hp : SidePatch (pairSector Γ) (g (onLine y s)) := by
    rw [show g (onLine y s) = _ from h₁]
    exact (hγ.edge _ _ (Real.exp_pos s)).2
  have hb := hd.map_boundary hγ.pos hm hw' hp
    (hf _ (by rw [(onLine_parts _ _).1]; exact hs)) hc'
  have he' : Complex.exp (onLine y s) = (Real.exp s:ℂ) * phase y := by
    rw [onLine,Complex.exp_add,phase,Complex.ofReal_exp]
  rw [h₁,h₂,(Complex.hasDerivAt_exp _).deriv,he'] at hb
  have hne := Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
  rw [mul_comm (Real.exp s:ℂ) (phase y),← mul_assoc,mul_div_mul_right _ _ hne,
    ← div_mul_eq_mul_div,hc _ _ (Real.exp_pos s),add_mul,mul_comm (Real.exp s:ℂ),
    mul_comm (c i)] at hb
  exact (add_left_cancel hb).symm

end HeunSpectralTrees.Selection
