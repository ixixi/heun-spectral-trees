module

public import HeunSpectralTrees.Main.ArmWindow

/-! # Finite windows with prescribed endpoint turns -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Planar
open Geometry Selection Polynomial Set Filter MeasureTheory
open scoped Topology Function
variable {k : ℕ} {Q : ℂ[X]} {ξ : ℂ} {μ : ProbabilityMeasure ℂ}

structure Chart (k : ℕ) (Q : ℂ[X]) (μ : Measure ℂ) (ξ : ℂ) where
  d : ℕ
  r : ℝ
  R : ℝ
  z : Fin d → ℝ → ℂ
  θ : ℕ → ℝ
  star : ArmChart k Q ξ d r z θ
  cut : R ∈ Ioo 0 r
  window : ∀ i a b, 0 ≤ a → a < b → b ≤ R →
    relWindow (z i '' Ioo a b) (spectralTree k Q)
  gap : ∀ i x, x ∈ Ioo 0 r →
    isGap k Q (z i x)
      (turnLift d θ (i.val+1) - turnLift d θ i.val - cumulative μ (z i) x)

theorem chart_of_arm [NullSingletonClass (μ : Measure ℂ)]
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hQ : Q.Monic)
    (hm : ∀ z, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    {c : ℝ} (he : ∀ w, logKernel μ w = metricHeight k Q w - c)
    {d : ℕ} {r : ℝ} {z : Fin d → ℝ → ℂ} {θ : ℕ → ℝ}
    (h : ArmChart k Q ξ d r z θ) :
    ∃ g : Chart k Q μ ξ, g.d = d := by
  obtain ⟨R,hR,ho⟩ := h.open_small
  exact ⟨⟨d,r,R,z,θ,h,hR,ho,h.law hk hd hQ hm hs he⟩,rfl⟩

variable {ν : Measure ℂ} {V : Set ℂ}

def Chart.turn (g : Chart k Q ν ξ) (i : Fin g.d) : ℝ :=
  turnLift g.d g.θ (i.val+1) - turnLift g.d g.θ i.val

def Chart.ends (g : Chart k Q ν ξ) : Set ℂ := insert ξ (range (fun i ↦ g.z i g.R))

theorem Chart.ends_finite (g : Chart k Q ν ξ) : g.ends.Finite := (finite_range _).insert ξ

theorem Chart.ends_subset (g : Chart k Q ν ξ) (h : ξ ∈ spectralTree k Q) :
    g.ends ⊆ spectralTree k Q := by
  rintro x (rfl|⟨i,rfl⟩)
  · exact h
  · exact g.star.mem _ g.cut

def Chart.cover (g : Chart k Q ν ξ) : Set ℂ :=
  interior {w | w ∈ spectralTree k Q → w ≠ ξ → ∃ i, w ∈ g.z i '' Ioo 0 g.R}

theorem Chart.mem_cover (g : Chart k Q ν ξ) : ξ ∈ g.cover :=
  mem_interior_iff_mem_nhds.mpr (g.star.covers g.R g.cut)

theorem Chart.clean (g : Chart k Q ν ξ) (hv : V.Finite) :
    ∃ s ∈ Ioc 0 g.R, ∀ i, Disjoint (g.z i '' Ioo 0 s) V := by
  have h : (V \ {ξ})ᶜ ∈ 𝓝 ξ := (hv.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨b,hb,ha⟩ := g.star.avoid h
  refine ⟨min b g.R,⟨lt_min hb.1 g.cut.1,min_le_right _ _⟩,fun i ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ hv

  have hxb := (lt_min_iff.mp hx.2).1
  exact ha i x ⟨hx.1.le,hxb.le⟩ ⟨hv,g.star.ne i ⟨hx.1,hxb.trans hb.2⟩⟩

theorem finite_marks (G : ∀ ξ ∈ spectralTree k Q, Chart k Q ν ξ)
    (hc : IsCompact (spectralTree k Q)) :
    ∃ W : Finset (spectralTree k Q), spectralTree k Q ⊆ ⋃ p ∈ W, (G p p.property).cover := by
  exact hc.elim_finite_subcover (fun p : spectralTree k Q ↦ (G p p.property).cover)
    (fun _ ↦ isOpen_interior) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,(G x hx).mem_cover⟩)

end HeunSpectralTrees.Planar
