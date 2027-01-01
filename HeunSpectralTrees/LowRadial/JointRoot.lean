module

public import HeunSpectralTrees.LowContact.ArmLift
public import HeunSpectralTrees.Geometry.Phase
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! # Choosing a root on the rectangle of parameters and open axis positions -/

namespace HeunSpectralTrees.LowRadial
open Set Polynomial Filter Topology MeasureTheory LowContact.Motion
open scoped Interval
noncomputable section

variable {k : ℕ}

theorem strip_root (hk : 0 < k) {Z : ℝ × ℝ → ℂ}
    (hc : ContinuousOn Z (unit ×ˢ core)) (hn : ∀ p ∈ unit ×ˢ core, Z p ≠ 0) :
    ∃ R : ℝ × ℝ → ℂ, ContinuousOn R (unit ×ˢ core) ∧
      ∀ p ∈ unit ×ˢ core, R p ^ k = Z p ∧ R p ≠ 0 := by
  let H : Set (ℝ × ℝ) := univ ×ˢ core
  let r : ℝ × ℝ → ℝ × ℝ := fun p => (max 0 (min 1 p.1),p.2)
  have hr : MapsTo r H (unit ×ˢ core) := fun p hp =>
    ⟨⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,hp.2⟩
  have h : H.Nonempty := ⟨(0,1/2),⟨trivial,by norm_num [core]⟩⟩
  have hs : Convex ℝ H := (convex_univ).prod (convex_Ioo 0 1)
  have := hs.contractibleSpace h
  have hsc : IsSimplyConnected H := by unfold IsSimplyConnected;infer_instance
  obtain ⟨R,hR,he⟩ := Complex.exists_continuousOn_pow_eq hsc
    (isOpen_univ.prod isOpen_Ioo) (hc.comp (f := r) (by unfold r;fun_prop) hr)
    (by rintro ⟨p,hp,e⟩;exact hn _ (hr hp) e) hk.ne'
  refine ⟨R,hR.mono (fun p hp => ⟨trivial,hp.2⟩),fun p hp => ?_⟩
  have hh : R p ^ k = Z p := by
    simpa [r,hp.1.1,hp.1.2,min_eq_right hp.1.2,max_eq_right hp.1.1] using he p
  exact ⟨hh,fun e => hn p hp (by rw [← hh,e,zero_pow hk.ne'])⟩

theorem equal_roots_on_core (hk : 0 < k) {f g : ℝ → ℂ}
    (hf : ContinuousOn f core) (hg : ContinuousOn g core)
    (hn : ∀ s ∈ core, g s ≠ 0) (he : ∀ s ∈ core, f s ^ k = g s ^ k) :
    ∃ c : ℂ, ∀ s ∈ core, f s = c * g s := by
  let q (s : ℝ) := f s/g s
  have hq : ContinuousOn q core := hf.div hg hn
  have hfin : (q '' core).Finite := by
    apply (nthRootsFinset k (1:ℂ)).finite_toSet.subset
    rintro _ ⟨u,hu,rfl⟩
    apply (mem_nthRootsFinset hk _).mpr
    rw [show q u = f u/g u from rfl,div_pow,he u hu,div_self (pow_ne_zero _ (hn u hu))]
  have hsub : (q '' core).Subsingleton := Set.not_nontrivial_iff.mp fun h =>
    (isPreconnected_Ioo.image q hq).infinite_of_nontrivial h hfin
  refine ⟨q (1/2),fun s hs => (div_eq_iff (hn s hs)).mp ?_⟩
  exact hsub (mem_image_of_mem q hs)
    (mem_image_of_mem q (show (1/2:ℝ) ∈ core by norm_num [core]))

theorem strip_integral {R : ℝ × ℝ → ℂ} (h : ContinuousOn R (unit ×ˢ core))
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    ContinuousOn (fun t => ∫ s in a..b, R (t,s)) unit := by
  let f (t s : ℝ) := R (max 0 (min 1 t),max a (min b s))
  have hc : Continuous (Function.uncurry f) := by
    refine h.comp_continuous (f := fun p : ℝ × ℝ =>
      (max 0 (min 1 p.1),max a (min b p.2))) (by fun_prop) ?_
    intro p
    exact ⟨⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,
      ha.trans_le (le_max_left _ _),(max_le hab (min_le_left _ _)).trans_lt hb⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc a b).continuousOn.congr fun t ht => ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro s hs
  simp [f,min_eq_right ht.2,max_eq_right ht.1,min_eq_right hs.2,max_eq_right hs.1]

end
end HeunSpectralTrees.LowRadial
