module

public import HeunSpectralTrees.Selection.CountsContinue
public import HeunSpectralTrees.Selection.CountsCompact
public import HeunSpectralTrees.Geometry.MotionAll

/-!
# Continuation of two selected rays without a minimizing hypothesis on nearby parameters
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

open MeasureTheory HeunSpectralTrees.Periods
open scoped Real Classical

variable {k : ℕ} {Q : ℂ[X]} {t : ℂ} {γ δ : ℝ → ℂ} {μ : ProbabilityMeasure ℂ}

variable {p : Marked k} {P G : Marked k × ℂ → ℂ} {A : Marked k → ℝ → ℂ}
    {s r ρ : ℝ}

/-- A ray obtained from a common starting chart, finite-time flat continuation
and a horizontal half-line at the cylindrical end. -/
def ContinuedRay (p : Marked k) (γ : ℝ → ℂ) (A : Marked k → ℝ → ℂ) : Prop :=
  ∃ P G r ρ s V U H, MotionEnd p P G r ρ ∧ MotionReady p γ s r ∧
    MotionTo p γ s V ∧ StartsIn U H p γ V ∧ A = extendMotion P G V s

def MovingPair (p : Marked k) (γ δ : ℝ → ℂ) (A B : Marked k → ℝ → ℂ) : Prop :=
  ContinuedRay p γ A ∧ ContinuedRay p δ B ∧
  (∃ a, RayMotion A p γ a) ∧ (∃ b, RayMotion B p δ b) ∧
  ∀ᶠ q in 𝓝 p, A q 0 = q.2 ∧ B q 0 = q.2 ∧
    InjOn (A q) (Ici 0) ∧ InjOn (B q) (Ici 0) ∧ Disjoint (A q '' Ioi 0) (B q '' Ioi 0)

theorem continue_in_chart {U H : Marked k × ℂ → ℂ}
    (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hγ : RayAt p γ)
    (ha : ∀ s > 0, ∃ A, MotionTo p γ s A ∧ StartsIn U H p γ A) :
    ∃ A a, ContinuedRay p γ A ∧ StartsIn U H p γ A ∧
      RayMotion A p γ a ∧ WidthClosure.EmbeddedBranch p γ A ∧
      ∀ᶠ q in 𝓝 p, A q 0 = q.2 := by
  obtain ⟨P,G,r,ρ,he⟩ := motion_end p
  obtain ⟨s,⟨hs,hr⟩,hc⟩ := (((eventually_gt_atTop (0:ℝ)).and
    (motion_ready hγ hk hm he.1)).and (he.complete hk hm hγ)).exists
  obtain ⟨A,hA,hstart⟩ := ha s hs
  refine ⟨extendMotion P G A s,_,⟨P,G,r,ρ,s,A,U,H,he,hr,hA,hstart,rfl⟩,?_,hc A hA⟩
  filter_upwards [hstart,(continuous_snd.tendsto (p,(0:ℝ))).eventually (gt_mem_nhds hs)]
    with u hu hx
  simpa only [extendMotion,continued,ite_eq_left (le_of_lt hx)] using hu

theorem moving_pair (hk : 0 < k) (hm : ∀ z, (rootPolynomial p.1).rootMultiplicity z < k)
    (hq : (rootPolynomial p.1).eval p.2 ≠ 0)
    (hγ : RayAt p γ) (hδ : RayAt p δ) (hne : γ ≠ δ) :
    ∃ A B, MovingPair p γ δ A B := by
  obtain ⟨U,H,h⟩ := motion_to hk hm hq
  obtain ⟨A,a,hA,h₁,ha,he,h₀⟩ := continue_in_chart hk hm hγ (h γ hγ)
  obtain ⟨B,b,hB,h₂,hb,hf,h₀'⟩ := continue_in_chart hk hm hδ (h δ hδ)
  exact ⟨A,B,hA,hB,⟨a,ha⟩,⟨b,hb⟩,h₀.and (h₀'.and (WidthClosure.embedded_pair hk hm
    hγ hδ hne he hf (StartsIn.disjoint hγ hδ hne hk hm h₁ h₂)))⟩

end HeunSpectralTrees.Selection
