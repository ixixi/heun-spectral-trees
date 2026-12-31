module

public import HeunSpectralTrees.Geometry.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A finite collection of regions with small diameter -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Filter Set
open scoped Topology

variable {D e y : ℝ} {G : ℝ → ℝ}

/-- The last time at which a continuous function is below a given
level is an equality point with a strict increase to its right. -/
theorem last_sublevel (hD : 0 ≤ D) (hc : Continuous G)
    (h₀ : G 0 ≤ y) (h₁ : y < G D) :
    ∃ s ∈ Ico 0 D, G s = y ∧ ∀ r ∈ Ioc s D, y < G r := by
  have hs := (isCompact_Icc (a := 0) (b := D)).inter_right
    (isClosed_le hc (continuous_const (y := y)))
  obtain ⟨s,⟨hs',hs''⟩,hmax⟩ := hs.exists_isGreatest ⟨0,⟨le_rfl,hD⟩,h₀⟩
  have hlt : s < D := lt_of_le_of_ne hs'.2 (by
    intro h
    subst s
    exact h₁.not_ge hs'')
  have hr : ∀ r ∈ Ioc s D, y < G r := fun r hr => lt_of_not_ge
    (fun h => hr.1.not_ge (hmax ⟨⟨hs'.1.trans hr.1.le,hr.2⟩,h⟩))
  refine ⟨s,⟨hs'.1,hlt⟩,le_antisymm hs'' ?_,hr⟩
  apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi s) (x := s)).tendsto
  filter_upwards [Ioo_mem_nhdsGT hlt] with r h
  exact (hr r ⟨h.1,h.2.le⟩).le

/-- If every strict increase occurs in one of finitely many regions
and a single region cannot witness a rise of size e, the total rise
is bounded by the number of regions times e. No hypothesis on the
number of entries into each region is needed. -/
theorem bounded_rise {ι : Type*} [Fintype ι] (B : ι → Set ℝ)
    (hD : 0 ≤ D) (he : 0 < e) (hc : Continuous G) (h₀ : G 0 ≤ 0)
    (hgood : ∀ s ∈ Ico 0 D, (∃ i, s ∈ B i) ∨ (∀ᶠ r in 𝓝[>] s, G r ≤ G s))
    (hbad : ∀ i, ∀ s ∈ B i, ∀ r ∈ B i, s ≤ r → G r - G s < e) :
    G D ≤ (Fintype.card ι : ℝ)*e := by
  by_contra! h
  let N := Fintype.card ι
  have aux (j : Fin (N+1)) : ∃ s ∈ Ico 0 D,
      G s = (j.val:ℝ)*e ∧ (∀ r ∈ Ioc s D, (j.val:ℝ)*e < G r) ∧ ∃ i, s ∈ B i := by
    have hle : (j.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    obtain ⟨s,hs,hg,hu⟩ := last_sublevel hD hc (h₀.trans (by positivity : 0 ≤ (j.val:ℝ)*e))
      ((mul_le_mul_of_nonneg_right hle he.le).trans_lt h)
    refine ⟨s,hs,hg,hu,?_⟩
    rcases hgood s hs with hb|hr
    · exact hb
    · obtain ⟨r,hr₁,hr₂⟩ := (hr.and (Ioo_mem_nhdsGT hs.2)).exists
      exact False.elim ((hu r ⟨hr₂.1,hr₂.2.le⟩).not_ge (hr₁.trans_eq hg))
  choose s hs hg hu i hi using aux
  have hinj : Function.Injective i := by
    have ne (j l : Fin (N+1)) (hjl : j < l) : i j ≠ i l := by
      intro hij
      have hval : (j.val:ℝ)+1 ≤ (l.val:ℝ) := by exact_mod_cast hjl
      have hh := mul_le_mul_of_nonneg_right hval he.le
      have hsl : s j ≤ s l := by
        by_contra! hlt
        linarith [hu l (s j) ⟨hlt,(hs j).2.le⟩,hg j]
      have h₁ := hbad (i l) (s j) (hij ▸ hi j) (s l) (hi l) hsl
      linarith [hg j,hg l]
    intro j l hjl
    exact le_antisymm (le_of_not_gt fun h => ne l j h hjl.symm)
      (le_of_not_gt fun h => ne j l h hjl)
  have hcard := Fintype.card_le_of_injective i hinj
  rw [Fintype.card_fin] at hcard
  exact (Nat.not_succ_le_self N) hcard

end HeunSpectralTrees.Geometry
