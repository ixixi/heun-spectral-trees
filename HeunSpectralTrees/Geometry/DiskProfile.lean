module

public import HeunSpectralTrees.Geometry.Switch
public import HeunSpectralTrees.Geometry.Rise
public import HeunSpectralTrees.Geometry.Geodesic
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! # Controlling exceptional regions along a minimizing segment -/

@[expose] public section

namespace HeunSpectralTrees.Geometry

open Polynomial Filter Set Metric
open scoped Topology

variable {k : ℕ} {Q P : Polynomial ℂ} {t u z : ℂ}

theorem disk_profile (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hQ : Q.Monic) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hd' : P.natDegree = k+1) (hm' : ∀ z : ℂ, P.rootMultiplicity z < k)
    {ι : Type*} [Fintype ι] (B : ι → Set ℂ)
    {e : ℝ} (he : 0 < e)
    (hsmall : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, distanceTo k P u x {y} < e)
    {F : ℝ → ℝ} (hF : Continuous F) (h₀ : 0 ≤ F 0) (hmono : MonotoneOn F (Ici 0))
    (h : ∀ x : ℂ, let d := distanceTo k Q t z {x}
      (∃ i, x ∈ B i) ∨
      ∃ C : ℝ, 1 ≤ C ∧ (∀ᶠ y in 𝓝 x, density k P u y ≤ C * density k Q t y) ∧
        ∀ᶠ r in 𝓝[>] d, F d + C*(r-d) ≤ F r)
    (w : ℂ) : distanceTo k P u z {w} ≤
      (Fintype.card ι : ℝ)*e + F (distanceTo k Q t z {w}) := by
  let D := distanceTo k Q t z {w}
  have hD : 0 ≤ D := distanceTo_nonneg _ _ _ _ _
  obtain ⟨γ,hc,hz,hw,hγ⟩ := geodesic_between hk hd hQ hm t z w (show D = _ from rfl) hD
  let p := γ ∘ projIcc 0 D hD
  have hp : Continuous p := hc.comp continuous_projIcc
  have hstart : p 0 = z := by
    change γ (projIcc 0 D hD 0) = z
    rw [projIcc_of_mem _ (left_mem_Icc.mpr hD)]
    exact hz
  have hend : p D = w := by
    change γ (projIcc 0 D hD D) = w
    rw [projIcc_of_mem _ (right_mem_Icc.mpr hD)]
    exact hw
  have hdist (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) :
      distanceTo k Q t (p a) {p b} = b-a := by
    change distanceTo k Q t (γ (projIcc 0 D hD a)) {γ (projIcc 0 D hD b)} = b-a
    rw [hγ,projIcc_of_mem _ (show a ∈ Icc 0 D from ⟨ha,hab.trans hb⟩),
      projIcc_of_mem _ (show b ∈ Icc 0 D from ⟨ha.trans hab,hb⟩)]
    exact abs_of_nonneg (sub_nonneg.mpr hab)
  let G := fun s => distanceTo k P u z {p s} - F s
  let A := fun i => {s : ℝ | 0 ≤ s ∧ p s ∈ B i}
  have hG : Continuous G :=
    ((continuous_distanceTo hk hd' hm' u).comp (continuous_const.prodMk hp)).sub hF
  have hinit : G 0 ≤ 0 := by
    simpa only [G,hstart,distanceTo_self,zero_sub,neg_nonpos] using h₀
  have hbad : ∀ i, ∀ s ∈ A i, ∀ r ∈ A i, s ≤ r → G r - G s < e := by
    rintro i s ⟨hs,hbs⟩ r ⟨hr,hbr⟩ hsr
    unfold G
    linarith [hmono hs hr hsr,hsmall i _ hbs _ hbr,distanceTo_triangle hk hd' hm' u z (p s) (p r)]
  have hgood : ∀ s ∈ Ico 0 D, (∃ i, s ∈ A i) ∨ ∀ᶠ r in 𝓝[>] s, G r ≤ G s := by
    rintro s ⟨hs,hD'⟩
    have hh := h (p s)
    have hbase := hdist 0 s le_rfl hs hD'.le
    rw [hstart,sub_zero] at hbase
    dsimp only at hh
    rw [hbase] at hh
    rcases hh with ⟨i,hi⟩ | ⟨C,hC,hreg,hr⟩
    · exact Or.inl ⟨i,hs,hi⟩
    right
    have hcomp := switch_metric_near hk hd hm hC hreg
    have hnear := (hp.continuousAt.eventually hcomp).filter_mono
      (nhdsWithin_le_nhds (s := Ioi s))
    filter_upwards [hnear,hr,Ioo_mem_nhdsGT hD'] with r hle hu hr'
    rw [hdist _ _ hs hr'.1.le hr'.2.le] at hle
    unfold G
    linarith [distanceTo_triangle hk hd' hm' u z (p s) (p r)]
  have hh := bounded_rise A hD he hG hinit hgood hbad
  unfold G at hh
  rw [hend] at hh
  exact sub_le_iff_le_add.mp hh

end HeunSpectralTrees.Geometry
