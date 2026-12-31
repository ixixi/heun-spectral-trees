module

public import HeunSpectralTrees.Main.Admission
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.Linarith

/-! # A continuous root over a punctured disk forces divisibility -/
@[expose] public noncomputable section
namespace HeunSpectralTrees
open Set Metric Polynomial Filter Topology

variable {m n : ℕ} {a : ℂ} {r : ℝ}

theorem divides_of_continuous_power (hn : 0 < n) (hr : 0 < r) {f : ℂ → ℂ}
    (hc : ContinuousOn f (sphere a r))
    (hp : ∀ z ∈ sphere a r, f z ^ n = (z-a)^m) : n ∣ m := by
  let S := sphere (0:ℂ) 1
  let p := fun w : ℂ => a + r*w^n
  let g := fun w : ℂ => f (p w)/w^m
  have hnorm (w : ℂ) (hw : w ∈ S) : ‖w‖ = 1 := by
    simpa only [S,mem_sphere,dist_zero_right] using hw
  have hnz (w : ℂ) (hw : w ∈ S) : w ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hnorm w hw]; exact one_ne_zero)
  have hmap : MapsTo p S (sphere a r) := by
    intro w hw
    simp only [p,mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow,
      hnorm w hw,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have hgc : ContinuousOn g S := (hc.comp (show Continuous p by unfold p; fun_prop).continuousOn
    hmap).div (continuous_id.pow m).continuousOn fun w hw => pow_ne_zero m (hnz w hw)
  have hg (w : ℂ) (hw : w ∈ S) : g w ^ n = (r:ℂ)^m := by
    rw [show g w = f (p w)/w^m from rfl,div_pow,hp _ (hmap hw)]
    simp only [p,add_sub_cancel_left,mul_pow,← pow_mul,mul_comm n m]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (hnz _ hw))
  have hfin : (g '' S).Finite := by
    apply (nthRootsFinset n ((r:ℂ)^m)).finite_toSet.subset
    rintro _ ⟨w,hw,rfl⟩
    exact (mem_nthRootsFinset hn _).mpr (hg w hw)
  have hconn : IsPreconnected S := isPreconnected_sphere
    (by rw [Complex.rank_real_complex]; norm_num) _ _
  have hsub : (g '' S).Subsingleton := Set.not_nontrivial_iff.mp fun h =>
    (hconn.image g hgc).infinite_of_nontrivial h hfin
  let ω := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn.ne'
  have h₁ : (1:ℂ) ∈ S := by simp [S]
  have h₂ : ω ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using hω.norm'_eq_one hn.ne'
  have he := hsub (mem_image_of_mem g h₁) (mem_image_of_mem g h₂)
  have hne : f (p 1) ≠ 0 := by
    have h := hg 1 h₁
    simp only [g,one_pow,div_one] at h
    intro hf
    rw [hf,zero_pow hn.ne'] at h
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne') h.symm
  have hs : p ω = p 1 := by simp only [p,hω.pow_eq_one,one_pow]
  simp only [g,hs,one_pow,div_one] at he
  exact (hω.pow_eq_one_iff_dvd m).mp
    (mul_left_cancel₀ hne ((eq_div_iff (pow_ne_zero _ (hnz _ h₂))).mp he
      |>.trans (mul_one _).symm))

end HeunSpectralTrees
