module

public import HeunSpectralTrees.Main.FluxExtend
import Mathlib.Tactic.Linarith

/-! # Endpoint turns and mass, including at a coalescing direction -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Selection Polynomial Set Filter MeasureTheory Metric
open scoped Topology
variable {k d : ℕ} {Q : ℂ[X]} {ξ : ℂ} {z : Fin d → ℝ → ℂ}
    {θ : ℕ → ℝ} {r : ℝ} {μ : ProbabilityMeasure ℂ}
    [NullSingletonClass (μ : Measure ℂ)] {c : ℝ}

def isGap (k : ℕ) (Q : ℂ[X]) (t : ℂ) (b : ℝ) : Prop :=
  ∃ γ δ v, OrientedPair k Q t v γ δ ∧ b = rayGap γ δ

theorem isGap.mem {t : ℂ} {b : ℝ} (h : isGap k Q t b) :
    t ∈ spectralTree k Q := by
  obtain ⟨_,_,_,hp,_⟩ := h
  exact hp.mem

theorem isGap.bounds {t : ℂ} {b : ℝ} (h : isGap k Q t b)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) : b ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨_,_,_,hp,rfl⟩ := h
  exact (hp.gap hk hd hQ hm).1

theorem isGap.rev {t : ℂ} {b : ℝ} (h : isGap k Q t b)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) : isGap k Q t (1-b) := by
  obtain ⟨γ,δ,v,hp,rfl⟩ := h
  exact ⟨δ,γ,-v,hp.reversed,(hp.gap_reverse hk hd hQ hm).symm⟩

theorem isGap.compare {t : ℂ} {a b : ℝ} (h : isGap k Q t a) (h' : isGap k Q t b)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k) :
    a = b ∨ a = 1 - b := by
  obtain ⟨α,β,_,hα,rfl⟩ := h
  obtain ⟨γ,δ,_,hγ,rfl⟩ := h'
  rcases hγ.exhaust _ hα.left with rfl|rfl <;> rcases hγ.exhaust _ hα.right with rfl|rfl
  · exact (hα.ne rfl).elim
  · exact Or.inl rfl
  · exact Or.inr (hγ.gap_reverse hk hd hQ hm)
  · exact (hα.ne rfl).elim

theorem ArmChart.law (h : ArmChart k Q ξ d r z θ)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ w, logKernel μ w = metricHeight k Q w - c)
    (i : Fin d) (x : ℝ) (hx : x ∈ Ioo 0 r) :
    isGap k Q (z i x)
      (turnLift d θ (i.val+1) - turnLift d θ i.val - cumulative μ (z i) x) := by
  obtain ⟨γ,δ,hp,hg⟩ := h.pairs i
  obtain ⟨v,hv⟩ := flux_extended h.radius_pos (h.continuous i) (h.injective i) (h.analytic i)
    hk hd hQ hm hp hs he
  have hv₀ : 0 < v := by
    rw [← hv x hx]
    exact add_pos_of_pos_of_nonneg ((hp _ hx).gap hk hd hQ hm).1.1 measureReal_nonneg
  have ht : Tendsto (fun x ↦ rayGap (γ x) (δ x)) (𝓝[>] 0) (𝓝 v) := by
    have ha := (tendsto_const_nhds (x := v)).sub
      (cumulative_zero (μ := (μ : Measure ℂ)) (h.continuous i) h.radius_pos)
    rw [sub_zero] at ha
    apply ha.congr'
    filter_upwards [Ioo_mem_nhdsGT h.radius_pos] with x hx
    exact sub_eq_of_eq_add (hv x hx).symm

  have hl := hg (fun x ↦ rayGap (γ x) (δ x)) (fun x hx ↦ (hp _ hx).gap hk hd hQ hm)
  have heq := tendsto_nhds_unique ht (hl.resolve_right (fun e ↦ hv₀.ne' (tendsto_nhds_unique ht e)))
  refine ⟨γ x,δ x,_,hp x hx,?_⟩
  rw [← heq]
  exact sub_eq_of_eq_add (hv x hx).symm

end HeunSpectralTrees.Planar
