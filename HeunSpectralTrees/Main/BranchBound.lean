module

public import HeunSpectralTrees.Main.Outgoing
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform control of the outgoing branch for bounded roots -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Filter Topology Metric Bornology
variable {k : ℕ}

def markedProduct (k : ℕ) (s : Multiset ℂ) (z : ℂ) :=
  (s.map (fun ξ => (1-z*ξ)^(-(k:ℂ)⁻¹))).prod

theorem single_root_bound (k : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ < r →
      AnalyticAt ℂ (fun u : ℂ => (1-u)^(-(k:ℂ)⁻¹)) z ∧
      ‖(1-z)^(-(k:ℂ)⁻¹)‖ ≤ 2 ∧ ‖(1-z)^(-(k:ℂ)⁻¹)-1‖ ≤ C*‖z‖ := by
  let f := fun u : ℂ => (1-u)^(-(k:ℂ)⁻¹)
  have ha : AnalyticAt ℂ f 0 :=
    (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (by simp)
  have hc := (continuousAt_dslope_same.mpr ha.differentiableAt).norm
  let C := ‖dslope f 0 0‖+1
  have hC : 0 < C := by unfold C; positivity
  have h₀ : f 0 = 1 := by simp [f]
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ f z ∧ ‖f z‖ ≤ 2 ∧ ‖dslope f 0 z‖ ≤ C :=
    ha.eventually_analyticAt.and
      ((ha.continuousAt.norm.eventually (ge_mem_nhds (by change ‖f 0‖ < 2; rw [h₀,norm_one]; norm_num))).and
        (hc.eventually (ge_mem_nhds (lt_add_one _))))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨r,C,hr,hC,fun z hz => ?_⟩
  obtain ⟨hz₁,hz₂,hz₃⟩ := h (y:=z) (by rwa [dist_zero_right])
  refine ⟨hz₁,hz₂,?_⟩
  by_cases he : z = 0
  · simp [he]
  rw [dslope_of_ne _ he,slope_def_field,h₀,sub_zero,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr he)] at hz₃
  exact hz₃

theorem marked_bound (k m : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ s : Multiset ℂ, s.card = m →
      (∀ ξ ∈ s, ‖ξ‖ ≤ B) → ∀ z : ℂ, ‖z‖ < r →
        AnalyticAt ℂ (markedProduct k s) z ∧ ‖markedProduct k s z - 1‖ ≤ C*‖z‖ := by
  induction m with
  | zero =>
    refine ⟨1,1,one_pos,one_pos,fun s hs _ z _ => ?_⟩
    rw [Multiset.card_eq_zero.mp hs]
    simp only [markedProduct,Multiset.map_zero,Multiset.prod_zero]
    exact ⟨analyticAt_const,by simp⟩
  | succ m ih =>
    obtain ⟨r,C,hr,hC,h⟩ := ih
    obtain ⟨δ,D,hδ,hD,hf⟩ := single_root_bound k
    refine ⟨min r (δ/B),2*C+D*B,lt_min hr (by positivity),by positivity,?_⟩
    intro s hs hb z hz
    obtain ⟨ξ,hξ⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
    obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hξ
    rw [Multiset.card_cons,Nat.succ.injEq] at hs
    obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz
    obtain ⟨ha,he⟩ := h s hs (fun y hy => hb y (Multiset.mem_cons_of_mem hy)) z hz₁
    have hξ := hb ξ (Multiset.mem_cons_self _ _)
    have hle : ‖z*ξ‖ ≤ ‖z‖*B := by rw [norm_mul]; gcongr
    obtain ⟨ha',hu,hv⟩ := hf _ (hle.trans_lt ((lt_div_iff₀ hB).mp hz₂))
    have hh : markedProduct k (ξ ::ₘ s) = fun u =>
        (1-u*ξ)^(-(k:ℂ)⁻¹) * markedProduct k s u := by
      funext u; simp [markedProduct]
    rw [hh]
    refine ⟨(ha'.comp (f:=fun u => u*ξ) (x:=z) (analyticAt_id.mul analyticAt_const)).mul ha,?_⟩
    let v := (1-z*ξ)^(-(k:ℂ)⁻¹)
    rw [show v*markedProduct k s z-1 = v*(markedProduct k s z-1)+(v-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact (add_le_add (mul_le_mul hu he (norm_nonneg _) (by norm_num))
      (hv.trans (mul_le_mul_of_nonneg_left hle hD.le))).trans (by apply le_of_eq; ring)

end HeunSpectralTrees.Operator
