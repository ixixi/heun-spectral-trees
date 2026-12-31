module

public import HeunSpectralTrees.WidthClosure.ChangingEnds
public import Mathlib.Topology.Connected.Clopen

/-! # Openness and continuation of normalized full ties over prescribed end positions -/

@[expose] public noncomputable section

namespace HeunSpectralTrees.WidthClosure
open Set Filter Topology Geometry Selection

variable {k : ℕ} {D : Type*} [TopologicalSpace D]
    {A : D → Fin (k+1) → ℂ} {d : D} {X : Fin (k+1) → ℂ}

omit [TopologicalSpace D] in
theorem realizes_of_ends (hk : 2 ≤ k) (hi : Function.Injective (A d)) (h₀ : A d 0 = 1)
    (hd : divisorProduct X ≠ 0) (he : ∀ i, A d i ∈ rayEnds X) : Realizes A d X := by
  have hh (i) : ∃ γ, RayAt (X,(0:ℂ)) γ ∧ terminalCoefficient γ = A d i := he i
  choose γ hr ht using hh
  have hγ : Function.Injective γ := by
    intro i j h
    apply hi
    rw [← ht,← ht,h]
  have hc := full_seams hk (regular_multiplicity hk (divisor_ne_zero.mp hd).2) hr hγ
  exact ⟨⟨hd,hc.2,h₀ ▸ he 0⟩,he⟩

theorem local_realization (hk : 2 ≤ k) (ha : Continuous A)
    (hi : ∀ y, Function.Injective (A y)) (h₀ : ∀ y, A y 0 = 1)
    (hn : ∀ y i, ‖A y i‖ = 1) (h : Realizes A d X) :
    ∃ F : D → Fin (k+1) → ℂ, F d = X ∧
      ∀ᶠ y in 𝓝 d, ContinuousAt F y ∧ Realizes A y (F y) := by
  obtain ⟨σ,hσ⟩ := label_ends h (hi d)
  let := Fintype.ofEquiv (Fin (k+1)) σ
  obtain ⟨B,hB,hs,ht,he,hw⟩ := marked_actions hk h.1.1
  obtain ⟨f,hf,hf',hf''⟩ := face_section hk h.1.1 hB hs
    (hw.mono fun _ hy => hy.2)
  obtain ⟨q,hq,hq',hchange⟩ := log_motion (d := d) (p := B X) ha hn σ
    (fun i => (he (σ i)).trans (hσ i)) ht
  have hu : Tendsto q (𝓝 d) (𝓝 (B X)) := hq ▸ hq'.self_of_nhds.tendsto
  refine ⟨f ∘ q,by rw [Function.comp_apply,hq,hf],?_⟩
  filter_upwards [hq',hu.eventually hf'.eventually_analyticAt,hu.eventually hf''] with y hc hg hy
  refine ⟨hg.continuousAt.comp hc,realizes_of_ends hk (hi y) (h₀ y) hy.1 ?_⟩
  intro i
  rw [← (hchange y).2 i]
  exact hy.2 (hchange y).1 (σ i)

theorem open_ends (hk : 2 ≤ k) (ha : Continuous A)
    (hi : ∀ y, Function.Injective (A y)) (h₀ : ∀ y, A y 0 = 1)
    (hn : ∀ y i, ‖A y i‖ = 1) :
    IsOpen {y | ∃ X, Realizes A y X} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨X,h⟩
  obtain ⟨F,_,hf⟩ := local_realization hk ha hi h₀ hn h
  exact hf.mono (fun z hz => ⟨F z,hz.2⟩)

theorem all_ends [PreconnectedSpace D] [SequentialSpace D]
    (hk : 2 ≤ k) (ha : Continuous A)
    (hi : ∀ y, Function.Injective (A y)) (h₀ : ∀ y, A y 0 = 1)
    (hn : ∀ y i, ‖A y i‖ = 1) (h : Realizes A d X) (y : D) :
    ∃ Y, Realizes A y Y := by
  have hc : IsClopen {z | ∃ Y, Realizes A z Y} :=
    ⟨closed_ends hk ha hi,open_ends hk ha hi h₀ hn⟩
  have he := hc.eq_univ ⟨d,X,h⟩
  exact (show y ∈ {z | ∃ Y, Realizes A z Y} from he.symm ▸ mem_univ y)

end HeunSpectralTrees.WidthClosure
