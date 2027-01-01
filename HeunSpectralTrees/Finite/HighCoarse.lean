module

public import HeunSpectralTrees.Finite.HighMixture
public import HeunSpectralTrees.Finite.HighVirial

@[expose] public section

/-! # Elementary bounds for local integrability before the virial comparison -/

namespace HeunSpectralTrees.Finite.High

theorem Datum.U_cap (x : Datum) : x.U ≤ 2 := by
  have h (r : Fin 6) : ((constants r).U:ℝ)/1000 ≤ 2 := by
    obtain ⟨r,hr⟩ := r
    interval_cases r <;> norm_num [constants]
  unfold U
  split
  · norm_num
  · exact h _

theorem Datum.W_cap (x : Datum) : x.W ≤ 2 := by
  have hp := x.dom.hp'.trans (range_order x.dom.hk).2.2.1
  have h := mul_le_of_le_one_right x.dom.hp.le x.dom.hD'
  unfold W
  linarith only [h,hp]

theorem Datum.Lstar_cap (x : Datum) : x.Lstar ≤ 20 := by
  have hb := mul_le_mul x.bounds.hb' x.U_cap x.U_pos.le (by norm_num)
  have hL : x.L ≤ 8 := by
    unfold L hatπ
    linarith only [hb]
  have ht : x.t ≤ 3 := by
    have hp := x.dom.hp'.trans (range_order x.dom.hk).2.2.1
    have hi := mul_le_of_le_one_right x.dom.hp.le (range_order x.dom.hk).2.1
    unfold t invN
    linarith only [hp,hi,x.bounds.hρ']
  have hM : x.M ≤ 6 := by
    have h := mul_le_of_le_one_left x.bounds.ht.le (sub_le_self 1 x.bounds.hu.le)
    unfold M C
    linarith only [ht,h]
  exact max_le (by linarith only [hL,hM]) (by linarith only [hL,hM])

variable {k : ℕ} {s : ℝ → Profile k} {r : Fin 6} {A E W : ℝ → ℝ}

theorem basic_nonneg (s : ℝ → Profile k) (hr : (constants r).HasOrder k)
    (A E : ℝ → ℝ) {x : ℝ} (hw : 0 ≤ W x) : 0 ≤ basic s r hr A E W x :=
  add_nonneg
    (mul_nonneg (mul_nonneg (s x).hF.le ((s x).datum r hr).Lstar_nonneg) (Real.sqrt_nonneg _))
    (mul_nonneg (add_nonneg hw (mul_nonneg
      (mul_nonneg (mul_nonneg (by unfold C; norm_num) (s x).hF.le) (s x).hb.le)
      ((s x).datum r hr).V_pos.le)) (Real.sqrt_nonneg _))

theorem basic_cap (hr : (constants r).HasOrder k) (x : ℝ)
    (ha : A x ≤ 1) (he : 0 ≤ E x) (hw : W x ≤ ((s x).datum r hr).W) :
    basic s r hr A E W x ≤ 50 + 50*E x := by
  let z := (s x).datum r hr
  have hb : (s x).b ≤ 6/5 := (s x).hbp.le.trans
    ((s x).hp'.trans (range_order (s x).hk).2.2.1)
  have hf : (s x).F ≤ 1 :=
    ((s x).F_le_G.trans (s x).G_le_D).trans (s x).hD
  have hL := (mul_le_of_le_one_left z.Lstar_nonneg hf).trans z.Lstar_cap
  have hV : z.V ≤ 1450/1000 := min_le_left _ _
  have hV' := mul_le_mul hb hV z.V_pos.le (by norm_num)
  have hW : W x+C*(s x).F*(s x).b*z.V ≤ 6 := by
    have h := mul_le_of_le_one_left (mul_nonneg (s x).hb.le z.V_pos.le) hf
    unfold C
    linarith only [hV',h,hw.trans z.W_cap]
  have hs : size A E x ≤ 2+2*E x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [ha,he,sq_nonneg (E x)]⟩
  have he' : Real.sqrt (E x) ≤ 1+E x := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith only [he,sq_nonneg (E x)]⟩
  have h1 := mul_le_mul hL hs (show 0 ≤ size A E x from Real.sqrt_nonneg _) (by norm_num)
  have h2 := mul_le_mul hW he' (Real.sqrt_nonneg _) (by norm_num)
  unfold basic
  unfold z at h1 h2
  linarith only [h1,h2,he]

end HeunSpectralTrees.Finite.High
