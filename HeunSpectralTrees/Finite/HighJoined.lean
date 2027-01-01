module

public import HeunSpectralTrees.Finite.HighHalfClosure
public import HeunSpectralTrees.Finite.HighMirror
public import HeunSpectralTrees.Finite.HighSchwarzReflection

@[expose] public section

/-! # A holomorphic strip from its two half-sector charts -/

namespace HeunSpectralTrees.Finite.High.Strip

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

variable {k : ℕ} {r : ℝ} {A B : ℂ → ℂ} {z : ℂ}

def full (k : ℕ) := {w : ℂ | w.im ∈ Icc 0 (2*π/k)}

def reflected (k : ℕ) (r : ℝ) (z : ℂ) := conj (extended k r (mirror k z))

def joined (k : ℕ) (r : ℝ) (A B : ℂ → ℂ) :=
  splice (π/k) (A ∘ extended k r) (B ∘ reflected k r)

theorem extended_on (hk : 1 < k) (hr : 0 < r) : ContinuousOn (extended k r) (enclosed k) :=
  (U_continuous hk hr).congr fun _ h => extended_eq _ _ h.1

theorem extended_inner (hk : 1 < k) (hr : 0 < r) (hz : z ∈ slit k) :
    DifferentiableAt ℂ (extended k r) z :=
  (extended_analytic hk hr _ ⟨by linarith [hz.1,hz.2],hz.2⟩).differentiableAt

theorem joined_left (hz : z ∈ enclosed k) :
    joined k r A B z = A (U k r z) := by
  rw [joined,splice_lower hz.2,Function.comp_apply,extended_eq k r hz.1]

theorem reflected_eq (hz : z.im ≤ 2*π/k) :
    reflected k r z = conj (U k r (mirror k z)) := by
  rw [reflected,extended_eq k r (by rw [mirror_im]; exact sub_nonneg.mpr hz)]

theorem Pair.compatible (hk : 2 < k) (hr : 0 < r) (h : Pair k r A B)
    (hz : z.im = π/k) : A (extended k r z) = B (reflected k r z) := by
  have hp : 0 < π/k := by positivity
  have ha : z.im ≤ 2*π/k := by linarith [show 2*π/k = 2*(π/k) by ring]
  rw [extended_eq k r (hp.le.trans hz.ge),reflected_eq ha,mirror_axis hz]
  exact h.agree _ (U_boundary hk hr hz)

theorem Pair.joined_right (hk : 2 < k) (hr : 0 < r) (h : Pair k r A B)
    (hz : z.im ∈ Icc (π/k) (2*π/k)) :
    joined k r A B z = B (conj (U k r (mirror k z))) := by
  rw [joined,splice_upper (fun e => h.compatible hk hr e) hz.1,Function.comp_apply,reflected_eq hz.2]

theorem mirror_full (hz : z.im ∈ Icc (π/k) (2*π/k)) :
    mirror k z ∈ enclosed k := by
  change (mirror k z).im ∈ Icc _ _
  rw [mirror_im]
  exact ⟨sub_nonneg.mpr hz.2,by linarith [hz.1,show 2*π/k = 2*(π/k) by ring]⟩

theorem Halves.joined_ne (hk : 2 < k) (hr : 0 < r) (h : Halves k r A B)
    (hz : z ∈ full k) : joined k r A B z ≠ 0 := by
  rcases le_total z.im (π/k) with he|he
  · have hh : z ∈ enclosed k := ⟨hz.1,he⟩
    rw [joined_left hh]
    exact (h.nonzero _ (U_land hk hr hh)).1
  have hh := show z.im ∈ Icc (π/k) (2*π/k) from ⟨he,hz.2⟩
  rw [h.joined_right hk hr hh]
  exact (h.nonzero _ (U_land hk hr (mirror_full hh))).2

theorem Pair.analytic_inside (hk : 2 < k) (hr : 0 < r) (h : Pair k r A B) :
    AnalyticOnNhd ℂ (joined k r A B) (both k) := by
  have hk' : 1 < k := by omega
  refine splice_analytic (both_open k) (fun _ _ => h.compatible hk hr) ?_ ?_ ?_ ?_
  · have hc : both k ∩ {z : ℂ | z.im ≤ π/k} ⊆ enclosed k :=
      fun _ hz => ⟨hz.1.1.le,hz.2⟩
    refine h.left.comp ((extended_on hk' hr).mono hc) ?_
    intro w hw
    rw [extended_eq k r (hc hw).1]
    exact U_land hk hr (hc hw)
  · have hm : MapsTo (mirror k) (both k ∩ {z : ℂ | π/k ≤ z.im}) (enclosed k) :=
      fun _ hz => mirror_closed hz.1 hz.2
    refine h.right.comp (continuous_conj.comp_continuousOn
      ((extended_on hk' hr).comp (mirror_cont k).continuousOn hm)) ?_
    intro w hw
    rw [reflected,extended_eq _ _ (hm hw).1]
    exact mem_image_of_mem _ (U_land hk hr (hm hw))
  · intro w hw hy
    have hz : w ∈ slit k := ⟨hw.1,hy⟩
    have he : extended k r w ∈ H k r := by
      rw [extended_eq _ _ hw.1.le]
      exact U_maps hk hr hz
    exact (h.left_inner.differentiableAt ((open_H _ _).mem_nhds he)).comp _ (extended_inner hk' hr hz)
  intro w hw hy
  have hm := mirror_upper hw hy
  have he : reflected k r w ∈ conj '' H k r := by
    rw [reflected_eq hw.2.le]
    exact mem_image_of_mem _ (U_maps hk hr hm)
  have ho : IsOpen (conj '' H k r) := conjCLE.toHomeomorph.isOpenMap _ (open_H k r)
  exact (h.right_inner.differentiableAt (ho.mem_nhds he)).comp _ (mirror_analytic
    (extended_inner hk' hr hm))

end
end HeunSpectralTrees.Finite.High.Strip
