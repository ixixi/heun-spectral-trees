module

public import HeunSpectralTrees.Main.Translation
public import HeunSpectralTrees.Main.Averaged

/-! # Exact spectra in order one -/
@[expose] public noncomputable section
namespace HeunSpectralTrees.Operator

open Polynomial MeasureTheory Filter Topology Matrix

variable (A : Operator 1) {a b : ℂ} {n : ℕ}

theorem lambda_one (n : ℕ) : A.lambda n = n := by
  simp [lambda,A.top_coeff]

theorem triangular_one (h : A.Q 1 = X * (X - C b)) (n : ℕ) :
    (A.matrix n)ᵀ.IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  rw [transpose_apply,matrix_entry]
  by_cases hd : (j.val:ℤ) - i.val = -1
  · rw [hd]
    simp [entry,h,coeffZ]
  exact A.entry_off_band _ _ (by simp only [shifts,Finset.mem_Icc]; omega)

theorem diagonal_one (h : A.Q 1 = X * (X - C b)) (n : ℕ) (i : Fin (n+1)) :
    A.matrix n i i = (i.val:ℂ)/n*b := by
  rw [matrix_entry, sub_self]
  simp [entry,lambda_one,h,coeffZ,coeff_X_mul,div_eq_mul_inv]
  ring

theorem spectralRoots_one_origin (h : A.Q 1 = X * (X - C b)) (n : ℕ) :
    A.spectralRoots n =
      (Finset.univ : Finset (Fin (n+1))).val.map (fun i => (i.val:ℂ)/n*b) := by
  rw [spectralRoots, ← Matrix.charpoly_transpose,
    Matrix.charpoly_of_isUpperTriangular _ (A.triangular_one h n)]
  simp only [transpose_apply, A.diagonal_one h]
  refine Eq.trans ?_ (roots_multiset_prod_X_sub_C _)
  rw [Multiset.map_map]
  rfl

def segmentPoint (a b : ℂ) (x : ℝ) := a + (x:ℂ)*(b-a)

theorem spectralRoots_one (h : A.Q 1 = (X - C a) * (X - C b)) (hn : n ≠ 0) :
    A.spectralRoots n =
      (Finset.univ : Finset (Fin (n+1))).val.map (fun i => segmentPoint a b (i.val/(n:ℝ))) := by
  have hq : (A.translate a).Q 1 = X * (X - C (b-a)) := by
    change taylor a (A.Q 1) = _
    rw [h,taylor_mul,map_sub,map_sub,taylor_X,taylor_C,taylor_C,map_sub]
    ring
  have he := (A.translate a).spectralRoots_one_origin hq n
  rw [A.translate_spectralRoots _ (by rw [lambda_one]; exact Nat.cast_ne_zero.mpr hn)] at he
  have hm := congrArg (Multiset.map (fun x => x + a)) he
  simpa only [Multiset.map_map,Function.comp_def,sub_add_cancel,Multiset.map_id',
    segmentPoint,Complex.ofReal_div,Complex.ofReal_natCast,add_comm a] using hm

theorem integral_one (h : A.Q 1 = (X - C a) * (X - C b)) (hn : n ≠ 0) (f : ℂ → ℂ) :
    (∫ z, f z ∂(A.spectralMeasure n : Measure ℂ)) =
    (∑ i : Fin (n+1), f (segmentPoint a b (i.val/(n:ℝ)))) / ((n:ℂ)+1) := by
  rw [integral_spectralMeasure,A.spectralRoots_one h hn,Multiset.map_map]
  rfl

theorem integral_limit_one (h : A.Q 1 = (X - C a) * (X - C b))
    {f : ℂ → ℂ} (hf : Continuous f) :
    Tendsto (fun n => ∫ z, f z ∂(A.spectralMeasure n : Measure ℂ)) atTop
      (𝓝 (∫ x in (0:ℝ)..1, f (segmentPoint a b x))) := by
  have hc : Continuous (fun x => f (segmentPoint a b x)) :=
    hf.comp (by unfold segmentPoint; fun_prop)
  have ht := moving_average tendsto_id
    (fun n (i : Fin (n+1)) => f (segmentPoint a b (i.val/(n:ℝ)))) hc
    (fun _ _ _ τ _ hi => (hc.tendsto τ).comp hi)
  exact ht.congr' ((eventually_ne_atTop 0).mono fun n hn => (A.integral_one h hn f).symm)

end HeunSpectralTrees.Operator
