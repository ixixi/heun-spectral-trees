module

public import HeunSpectralTrees.Selection.GlueBorder

/-!
# Compact control of fibres of an unramified map
-/

@[expose] public noncomputable section

open Filter Topology Set Polynomial Metric
open HeunSpectralTrees.Geometry

namespace HeunSpectralTrees.Selection

variable {U V : Set ℂ} {P : ℂ → ℂ} {y z : ℂ}

def SingleFibre (U : Set ℂ) (P : ℂ → ℂ) (y : ℂ) : Prop :=
  ∃! z, z ∈ U ∧ P z = y

structure ProperChart (U : Set ℂ) (P : ℂ → ℂ) : Prop where
  domain : IsOpen U
  regular : ∀ z ∈ U, AnalyticAt ℂ P z ∧ deriv P z ≠ 0
  continuous : ContinuousOn P (closure U)
  compact : ∀ r : ℝ, IsCompact {z ∈ closure U | ‖P z‖ ≤ r}

theorem ProperChart.control (h : ProperChart U P) (ho : IsOpen V)
    (hy : ∀ z ∈ closure U, P z = y → z ∈ V) :
    ∀ᶠ q in 𝓝 y, ∀ z ∈ closure U, P z = q → z ∈ V := by
  let K := {z ∈ closure U | ‖P z‖ ≤ ‖y‖+1} ∩ Vᶜ
  have hc : IsCompact K := (h.compact (‖y‖+1)).inter_right ho.isClosed_compl
  have hi : IsCompact (P '' K) :=
    hc.image_of_continuousOn (h.continuous.mono (fun _ hz ↦ hz.1.1))
  have hn : y ∉ P '' K := by
    rintro ⟨z,hz,he⟩
    exact hz.2 (hy z hz.1.1 he)
  filter_upwards [hi.isClosed.isOpen_compl.mem_nhds hn,
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖y‖))]
    with q hq hq' z hz he
  by_contra hs
  exact hq ⟨z,⟨⟨hz,by rw [he]; exact (show ‖q‖ < ‖y‖+1 from hq').le⟩,hs⟩,he⟩

theorem ProperChart.inverse (h : ProperChart U P) (hz : z ∈ U) (he : P z = y) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G y ∧ G y = z ∧
      (∀ᶠ w in 𝓝 z, G (P w) = w) ∧ ∀ᶠ q in 𝓝 y, G q ∈ U ∧ P (G q) = q := by
  subst y
  obtain ⟨ha,hn⟩ := h.regular z hz
  let G := ha.hasStrictDerivAt.localInverse P _ z hn
  have hg : AnalyticAt ℂ G (P z) := ha.analyticAt_localInverse hn
  have hl : ∀ᶠ y in 𝓝 z, G (P y) = y := ha.hasStrictDerivAt.eventually_left_inverse hn
  have ht := hg.continuousAt.tendsto
  rw [hl.self_of_nhds] at ht
  exact ⟨G,hg,hl.self_of_nhds,hl,(ht.eventually (h.domain.mem_nhds hz)).and
    (ha.hasStrictDerivAt.eventually_right_inverse hn)⟩

theorem ProperChart.surround (h : ProperChart U P)
    (hi : ∀ z ∈ closure U, P z = y → z ∈ U)
    (hs : SingleFibre U P y) : ∀ᶠ q in 𝓝 y, SingleFibre U P q := by
  obtain ⟨z,⟨hz,he⟩,hu⟩ := hs
  obtain ⟨G,_,_,hl,hr⟩ := h.inverse hz he
  let V := interior {w | G (P w) = w}
  have hv : z ∈ V := mem_interior_iff_mem_nhds.mpr hl
  have hc := h.control (V := V) isOpen_interior (fun w hw he' ↦
    (hu w ⟨hi w hw he',he'⟩).symm ▸ hv)
  filter_upwards [hc,hr] with q hq hq'
  refine ⟨G q,hq',?_⟩
  rintro w ⟨hw,hw'⟩
  have heq : G (P w) = w := show w ∈ {u | G (P u) = u} from
    interior_subset (hq w (subset_closure hw) hw')
  rwa [hw',eq_comm] at heq

end HeunSpectralTrees.Selection
