module

public import HeunSpectralTrees.Main.RayIsolation
public import HeunSpectralTrees.Main.RayParallel
public import HeunSpectralTrees.Main.RayBanks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact local traces of the field in the velocity frame -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Energy
open MeasureTheory Polynomial Geometry Set Filter Topology Complex

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {ξ : Fin (k+1) → ℂ}
variable {ι : Type*} [Fintype ι] {Γ : ι → ℝ → ℂ} {a : ℝ}

structure BankChart (F D : ℂ → ℂ) (γ : ℝ → ℂ) (a : ℝ)
    (W V G : ℂ → ℂ) (L R : ℂ) : Prop where
  regular : ∀ᶠ z in 𝓝 (γ a),
    DifferentiableAt ℂ W z ∧ ContinuousAt V z ∧ HasDerivAt G (V z * D z) z
  line : ∀ᶠ s in 𝓝 a, W (γ s) = (s-a:ℝ) ∧
    deriv W (γ s) * deriv γ s = 1 ∧ V (γ s) = deriv γ s
  values : ∀ᶠ z in 𝓝 (γ a),
    (0 < (W z).im → V z * F z = G z + L) ∧ ((W z).im < 0 → V z * F z = G z + R)

theorem bank_chart (hγ : ∀ i, IsShortestRay k Q t (Γ i))
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) (hq : Q.eval t ≠ 0)
    (hξ : Q.roots = ↑(List.ofFn ξ)) (c : ι → ℂ) (ha : 0 < a) (i : ι) :
    let F := weightedField Γ c
    ∃ W V G L R, BankChart F (rationalPart ξ t F) (Γ i) a W V G L R := by
  intro F
  let D := rationalPart ξ t F
  obtain ⟨W,_,haW,hline,hpow⟩ := ray_coordinate (hγ i) hk hd hQ hm ha
  obtain ⟨ht,hz⟩ := (hγ i).regular hk hd hm ha
  have hn := left_ne_zero_of_mul (hline.self_of_nhds.2.trans_ne one_ne_zero)
  let V := fun z => (deriv W z)⁻¹
  have haV : AnalyticAt ℂ V (Γ i a) := haW.deriv.inv hn
  have hv : ∀ᶠ w in 𝓝 (Γ i a), V w ^ k * (w-t) = Q.eval w := by
    filter_upwards [hpow,continuousAt_id.eventually_ne ht] with w hw hw'
    unfold V
    change w ≠ t at hw'
    rw [inv_pow,hw,inv_div,div_mul_cancel₀ _ (sub_ne_zero.mpr hw')]
  obtain ⟨G,hG⟩ := parallel_primitive hγ hk hd hQ hm hq hξ c ht hz haV hv
  have hi := isolated_piece hγ hk hd hQ hm ha i (P := fun z => (W z).im = 0)
    (hline.mono fun _ hs => by rw [hs.1,ofReal_im])
  obtain ⟨L,R,hb⟩ := local_banks (A := fun y => V y * F y - G y) haW hn
    ((hi.and hG).mono fun _ h he => h.2.2 (h.1 he))
  refine ⟨W,V,G,L,R,?_,?_,?_⟩
  · filter_upwards [haW.eventually_analyticAt,haV.eventually_analyticAt,hG] with w h₁ h₂ h₃
    exact ⟨h₁.differentiableAt,h₂.continuousAt,h₃.1⟩
  · filter_upwards [hline] with s hs
    refine ⟨hs.1,hs.2,?_⟩
    exact inv_eq_of_mul_eq_one_right hs.2
  filter_upwards [hb] with w hw
  exact ⟨fun h => (sub_eq_iff_eq_add'.mp (hw.1 h)),fun h => sub_eq_iff_eq_add'.mp (hw.2 h)⟩

end HeunSpectralTrees.Energy
