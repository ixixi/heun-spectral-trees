module

public import HeunSpectralTrees.Main.MarkChart
public import HeunSpectralTrees.Main.RaySector
public import HeunSpectralTrees.Geometry.UniqueDirection
public import HeunSpectralTrees.Geometry.StableLabels
import Mathlib.Tactic.FieldSimp

/-! # All surviving initial directions differ by one common rotation -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Transfer
open Selection Geometry Energy Set Filter Topology Complex Polynomial
open scoped Classical
variable {k : ℕ} {p : Marked k} {γ : ℝ → ℂ} {g : ℂ → ℂ} {τ : ℝ}

def rootPhase (p : Marked k) : ℂ :=
  (coneExponent k:ℂ)^k * (rootPolynomial p.1).eval p.2

structure RotationChart (p : Marked k) (g : ℂ → ℂ) (τ : ℝ) : Prop where
  regular : RegularMark p
  root : rootPhase p ∈ rootChart (k+1) g
  path : ∀ γ, RayAt p γ → ∀ s ∈ Ioc 0 τ,
    scaledPosition k p.2 γ s ^ (k+1) ∈ rootChart (k+1) g

theorem RegularMark.eventually (hr : RegularMark p) : ∀ᶠ q in 𝓝 p, RegularMark q := by
  exact ((continuous_fst.tendsto p).eventually (eventually_multiplicity_lt hr.1)).and
    (((continuous_eval_labels k).continuousAt (x := p)).eventually_ne hr.2)

theorem rotation_chart (hk : 0 < k) (hr : RegularMark p) :
    ∃ (g : ℂ → ℂ) (τ : ℝ), 0 < τ ∧ ∀ᶠ q in 𝓝 p, RotationChart q g τ := by
  obtain ⟨g,τ,hτ,h⟩ := common_departure_chart hk hr.1 hr.2
  refine ⟨g,τ,hτ,?_⟩
  filter_upwards [h,hr.eventually] with q hq hq'
  exact ⟨hq',hq.1,hq.2⟩

theorem RotationChart.locally_constant (h : RotationChart p g τ) (hτ : 0 < τ)
    (hγ : RayAt p γ) :
    ∀ᶠ r in 𝓝 (p,γ), RotationChart r.1 g τ → RayAt r.1 r.2 →
      sampleLabel k g τ r = sampleLabel k g τ (p,γ) := by
  have hc : Continuous (fun q : Marked k × (ℝ → ℂ) => scaledPosition k q.1.2 q.2 τ) := by
    unfold scaledPosition
    fun_prop
  have hf : ContinuousAt (sampleLabel k g τ) (p,γ) :=
    (continuousAt_branchLabel (h.path γ hγ τ (right_mem_Ioc.mpr hτ))).comp'
      (f := fun q : Marked k × (ℝ → ℂ) => scaledPosition k q.1.2 q.2 τ) hc.continuousAt
  filter_upwards [eventually_one_power (Nat.succ_pos k) (w := 1) hf.tendsto] with r he hr hδ
  exact he ((mem_nthRootsFinset (Nat.succ_pos k) (1:ℂ)).mp
    (branchLabel_mem (hr.path _ hδ _ (right_mem_Ioc.mpr hτ))))

theorem RotationChart.start (h : RotationChart p g τ) (hk : 0 < k) (hτ : 0 < τ)
    (hγ : RayAt p γ) (a : ℝ) :
    Starts γ p.2 a ↔
      phase a = unitDirection (sampleLabel k g τ (p,γ) * g (rootPhase p)) := by
  have hd := natDegree_rootPolynomial p.1
  have hQ := monic_rootPolynomial p.1
  have hm := h.regular.1
  have hq := h.regular.2
  obtain ⟨b,hb,_,hx⟩ := hγ.departure_coefficient hk hd hQ hm hq
  have hv : Tendsto (scaledPosition k p.2 γ) (𝓝[>] 0) (𝓝 b) := hx
  have he : b = sampleLabel k g τ (p,γ) * g (rootPhase p) := by
    have h₁ := hγ.coefficient_eq hk hd hQ hm hq hτ h.root (h.path _ hγ)
    rwa [departureCoefficient,hv.limUnder_eq] at h₁
  have hu := (hγ.direction_limits hk hd hQ hm hq hb hv).1
  rw [← he]
  exact ⟨fun ha => tendsto_nhds_unique ha hu,fun ha => by unfold Starts;rw [ha];exact hu⟩

theorem RotationChart.rotate {q : Marked k} (h : RotationChart p g τ)
    (h' : RotationChart q g τ) (hk : 0 < k) (hτ : 0 < τ) :
    ∃ θ : ℝ, ∀ γ δ, RayAt p γ → RayAt q δ →
      sampleLabel k g τ (q,δ) = sampleLabel k g τ (p,γ) →
      ∀ a : ℝ, Starts γ p.2 a ↔ Starts δ q.2 (a+θ) := by
  let z := g (rootPhase q) / g (rootPhase p)
  have hz : z ≠ 0 := div_ne_zero h'.root.2.2 h.root.2.2
  refine ⟨z.arg,?_⟩
  intro γ δ hγ hδ he a
  have hn : unitDirection z ≠ 0 := (phase_arg hz) ▸ phase_ne z.arg
  rw [h.start hk hτ hγ,h'.start hk hτ hδ,he,phase_add,phase_arg hz,
    show sampleLabel k g τ (p,γ) * g (rootPhase q) =
      sampleLabel k g τ (p,γ) * g (rootPhase p) * z by unfold z;field_simp [h.root.2.2],
    unitDirection_mul _ z,mul_left_inj' hn]

end HeunSpectralTrees.Transfer
