module

public import HeunSpectralTrees.Selection.ChartSheetBound

/-!
# Multiple calibrated departures at the moving tip
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Metric Polynomial Complex
open HeunSpectralTrees.Geometry
open scoped ComplexConjugate

namespace HeunSpectralTrees.Selection

variable {k n : ℕ} {Q : ℂ[X]} {c t p x : ℂ} {μ : ProbabilityMeasure ℂ}

theorem rootLift_separation {x y a b : ℂ} {r : ℝ} (hn : 0 < n) (hp : p ≠ 0)
    (hx : x^n = p) (hy : y^n = p) (ha : a ≠ 0) (hr : 0 < r)
    (he : rootLift n p x ((r:ℂ)*a) = rootLift n p y ((r:ℂ)*b)) : x = y := by
  have h := congrArg (· ^ n) he
  simp only [rootLift_pow hn hp hx,rootLift_pow hn hp hy] at h
  rw [← h] at he
  have hne : rootLift n p x ((r:ℂ)*a) ≠ 0 := by
    intro h₀
    have h' := rootLift_pow hn hp hx ((r:ℂ)*a)
    rw [h₀,zero_pow hn.ne'] at h'
    exact (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') ha) h'.symm
  exact mul_right_cancel₀ (right_ne_zero_of_mul hne) he

theorem MarkedDisk.calibrated_lifts (D : MarkedDisk k n Q t c)
    (hk : 0 < k) (hd : Q.natDegree = k+1) (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z)
    (hn : 0 < n) {r : ℝ} (hr : 0 < r) (hrR : r < D.R^n) :
    ∃ u : Fin n → ℂ, Function.Injective u ∧
      ∀ i, distanceTo k Q t c {c + (u i)^k} = r ∧
        auxiliaryPotential μ (c + (u i)^k) = auxiliaryPotential μ c + r := by
  classical
  obtain ⟨p,hp,hpa⟩ := generic_axis hk
  have hp₀ := norm_pos_iff.mp (zero_lt_one.trans_eq hp.symm)
  have hcard : (nthRootsFinset n p).card = n := by
    have h := Complex.isPrimitiveRoot_exp n hn.ne'
    rw [nthRootsFinset_def,Multiset.toFinset_card_of_nodup (h.nthRoots_nodup hp₀),
      h.card_nthRoots,ite_eq_left (IsAlgClosed.exists_pow_nat_eq _ hn)]
  let e := (nthRootsFinset n p).equivFinOfCardEq hcard
  let X := fun i : Fin n ↦ (e.symm i).val
  have hX (i) : X i ^ n = p := (mem_nthRootsFinset hn p).mp (e.symm i).property
  choose a ha hd' he' using fun i ↦ D.sheet_ascent hk hd hm hs he hn hp (hX i) hpa hr hrR
  let v := fun i ↦ rootLift n p (X i) ((r:ℂ)*conj (a i))
  have hv (i) : v i ∈ ball 0 D.R := by
    have hu := norm_eq_one_of_pow_eq_one (ha i) hk.ne'
    have hseg := slitDisk_segment hp hu (hpa _ (ha i)) hr hrR hr hrR
    exact (rootLift_mem hn hp₀ (hX i) D.pos (hseg (right_mem_segment _ _ _))).1
  refine ⟨D.ψ ∘ v,?_,fun i ↦ ⟨hd' i,he' i⟩⟩
  intro i j hij
  have hnz : conj (a i) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_conj,norm_eq_one_of_pow_eq_one (ha i) hk.ne']
    exact zero_lt_one
  have heq := rootLift_separation hn hp₀ (hX i) (hX j) hnz hr (D.inj (hv i) (hv j) hij)
  exact e.symm.injective (Subtype.ext heq)

theorem local_auxiliary_ascent (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) (c : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ y, distanceTo k Q t c {y} = r ∧
      auxiliaryPotential μ y = auxiliaryPotential μ c + r := by
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  obtain ⟨D⟩ := exists_markedDisk (t := t) hk hQ (hm c) rfl
  have hn : 0 < coverOrder k Q t c := coverOrder_pos (hm c)
  filter_upwards [Ioo_mem_nhdsGT (pow_pos D.pos (coverOrder k Q t c))] with r hr
  obtain ⟨u,_,hu⟩ := D.calibrated_lifts hk hd hm hs he hn hr.1 hr.2
  exact ⟨_,hu ⟨0,hn⟩⟩

theorem moving_ascent_pair (hk : 0 < k) (hd : Q.natDegree = k+1)
    (hm : ∀ z : ℂ, Q.rootMultiplicity z < k) (ht : Q.eval t ≠ 0)
    (hs : IsCompact (μ : Measure ℂ).support)
    (he : ∀ᵐ z ∂volume, cauchy μ z ^ k = (z-t)/Q.eval z) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ x y, x ≠ y ∧
      (distanceTo k Q t t {x} = r ∧ auxiliaryPotential μ x = auxiliaryPotential μ t+r) ∧
      (distanceTo k Q t t {y} = r ∧ auxiliaryPotential μ y = auxiliaryPotential μ t+r) := by
  classical
  have hQ : Q ≠ 0 := by intro h; simp [h] at hd
  have hm₀ : Q.rootMultiplicity t = 0 := rootMultiplicity_eq_zero ht
  obtain ⟨D⟩ := exists_markedDisk (t := t) hk hQ (hm t)
    (show k+1 = coverOrder k Q t t by simp [coverOrder,hm₀])
  filter_upwards [Ioo_mem_nhdsGT (pow_pos D.pos (k+1))] with r hr
  obtain ⟨u,hi,hu⟩ := D.calibrated_lifts hk hd hm hs he (Nat.succ_pos k) hr.1 hr.2
  by_contra hbad
  have hh (i : Fin (k+1)) : (u i)^k = (u 0)^k := by
    by_contra h
    exact hbad ⟨_,_,fun heq ↦ h (add_left_cancel heq),hu i,hu 0⟩
  let U := nthRootsFinset k (u 0 ^ k)
  let f : Fin (k+1) → U := fun i ↦ ⟨u i,(mem_nthRootsFinset hk _).mpr (hh i)⟩
  have hf : Function.Injective f := fun i j e ↦ hi (congrArg Subtype.val e)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin,Fintype.card_coe] at hc
  have hle : U.card ≤ k := (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  omega

end HeunSpectralTrees.Selection
