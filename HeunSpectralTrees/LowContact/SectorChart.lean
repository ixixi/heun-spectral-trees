module

public import HeunSpectralTrees.LowContact.Wedge
public import HeunSpectralTrees.Finite.HighHalf

@[expose] public section

/-! # The half-sector is a wedge in the two affine coordinates -/

noncomputable section
namespace HeunSpectralTrees.LowContact.Hull
open Real Set Filter
open scoped Topology


open HeunSpectralTrees.Finite.High.Strip
open scoped ComplexConjugate

def apexTip (k : ℕ) (l : ℝ) := (l:ℂ)*Complex.exp ((↑(π/k:ℝ):ℂ)*Complex.I)

theorem apexTip_re (k : ℕ) (l : ℝ) : (apexTip k l).re = l * cos (π/k) := by
  simp only [apexTip,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]

theorem apexTip_im (k : ℕ) (l : ℝ) : (apexTip k l).im = l * sin (π/k) := by
  simp only [apexTip,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_ofReal_mul_I_im]

theorem apexTip_gap (k : ℕ) (l : ℝ) :
    apexTip k l - conj (apexTip k l)=2*Complex.I*(↑(sin (π/k)):ℂ)*l := by
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,apexTip_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat] <;> ring

theorem W_lower (T : ℂ) : W (conj T) = conj '' W T := by
  ext z
  have e : z ∈ W (conj T) ↔ conj z ∈ W T := by
    simp only [W,mem_ofPred,ht,pos,Complex.conj_im,Complex.conj_re,div_neg,neg_div]
  exact e.trans ⟨fun h => ⟨conj z,h,by simp⟩,by rintro ⟨x,h,rfl⟩;simpa⟩

variable {k : ℕ} {l r : ℝ}

theorem tip_sine (hk : 1 < k) : 0 < sin (π/k) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self pi_pos (by exact_mod_cast hk))

theorem tip_chart (hk : 1 < k) (hl : 0 < l) (hr : r*π/k=l*sin (π/k)) :
    W (apexTip k l) = H k r := by
  have hs := tip_sine hk
  have hu := mul_pos hl hs
  ext z
  simp only [W,H,mem_ofPred,ht,pos,apexTip_im,apexTip_re,hr,div_pos_iff_of_pos_right hu,
    div_lt_iff₀ hu,one_mul,sub_pos]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hu]
  have he : z.im*(l*cos (π/k)) < z.re*(l*sin (π/k)) ↔ z.im*cos (π/k)<z.re*sin (π/k) := by
    conv => rhs;rw [← mul_lt_mul_iff_right₀ hl]
    ring_nf
  exact and_congr_right fun _ => and_congr_right fun _ => he

end HeunSpectralTrees.LowContact.Hull
