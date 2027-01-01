module

public import HeunSpectralTrees.Spatial.Proofs.Nonnegative

@[expose] public section

/-! # Tighter enclosures for the same four-variable estimate -/

namespace HeunSpectralTrees.Finite.High

open HeunSpectralTrees.Finite.High.Interval

namespace Box

variable (X : Box) (c : Coefficients)

/-- Intersect an enclosure of g with bounds from g A = (D − g) B,
using nonnegative B and 0 ≤ g ≤ D. A nonpositive denominator leaves
the corresponding endpoint unchanged. -/
def shrink (A B D G : Interval) : Interval :=
  let l := A.hi + B.lo
  let h := A.lo + B.hi
  ⟨if 0 < l then max G.lo (D.lo*B.lo/l) else G.lo,
   if 0 < h then min G.hi (Interval.ceilDiv (D.hi*B.hi) h) else G.hi⟩

def tightG : Interval :=
  let A := point 1-X.p*(point 1-c.invN)
  let B := X.p*X.z
  shrink ⟨max 0 A.lo,A.hi⟩ ⟨max 0 B.lo,B.hi⟩ X.D (X.G c)

/-- In each branch of the maximum write t = 1 − p f and collect the terms
linear in p before evaluating the enclosure. -/
def tightenedMC : Interval :=
  let f := point 1-c.invN-X.z
  let a := pi*X.U c
  let k := rational 785*rational 1814
  let h := rational 1092*rational 1814
  (X.MC c).meet ((point 1-X.u)*top (k+X.p*(a-k*f)) (h+X.p*(rational 2 3*a-h*f)))

end Box

namespace Datum.InBox

variable {x : Datum} {X : Box}

theorem shrink_encloses {A D T G : Interval} {a d t g : ℝ}
    (ha : A.Covers a) (hd : D.Covers d) (ht : T.Covers t)
    (hg : G.Covers g) (ht₀ : 0 ≤ T.lo)
    (hg₀ : 0 ≤ g) (hd' : g ≤ d) (he : g*a=(d-g)*t) :
    (Box.shrink A T D G).Covers g := by
  have ht₁ : 0 ≤ T.hi := ht₀.trans ht.ordered
  have h₁ := mul_le_mul_of_nonneg_left ha.2 hg₀
  have h₂ := mul_le_mul_of_nonneg_left ha.1 hg₀
  have h₃ := mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr hd')
  have h₄ := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hd')
  have h₅ := mul_le_mul_of_nonneg_right hd.1 (show (0:ℝ) ≤ T.lo by exact_mod_cast ht₀)
  have h₆ := mul_le_mul_of_nonneg_right hd.2 (show (0:ℝ) ≤ T.hi by exact_mod_cast ht₁)
  have h₇ := congrArg (fun z : ℝ => (scale:ℝ)*z) he
  unfold Box.shrink
  constructor
  · dsimp only
    split
    next h =>
      rw [cast_max]
      refine max_le hg.1 ?_
      apply (mul_le_mul_iff_left₀ (show (0:ℝ) < ↑(A.hi+T.lo) by exact_mod_cast h)).mp
      have hm : (((D.lo*T.lo/(A.hi+T.lo):ℤ):ℝ))*↑(A.hi+T.lo) ≤
          (D.lo:ℝ)*T.lo := by exact_mod_cast Int.ediv_mul_le (D.lo*T.lo) h.ne'
      refine hm.trans ?_
      push_cast
      linarith only [h₅,mul_le_mul_of_nonneg_left h₁ scale_pos_real.le,
        mul_le_mul_of_nonneg_left h₃ scale_pos_real.le,congrArg (fun y : ℝ => (scale:ℝ)*y) h₇]
    next => exact hg.1
  · dsimp only
    split
    next h =>
      rw [cast_min]
      refine le_min hg.2 ?_
      apply (mul_le_mul_iff_left₀ (show (0:ℝ) < ↑(A.lo+T.hi) by exact_mod_cast h)).mp
      rw [ceilDiv,Int.cast_neg,neg_mul]
      have hm : (((-(D.hi*T.hi)/(A.lo+T.hi):ℤ):ℝ))*↑(A.lo+T.hi) ≤
          -((D.hi:ℝ)*T.hi) := by exact_mod_cast Int.ediv_mul_le (-(D.hi*T.hi)) h.ne'
      refine le_trans ?_ (neg_le_neg hm)
      push_cast
      linarith only [h₆,mul_le_mul_of_nonneg_left h₂ scale_pos_real.le,
        mul_le_mul_of_nonneg_left h₄ scale_pos_real.le,congrArg (fun y : ℝ => (scale:ℝ)*y) h₇]
    next => exact hg.2

theorem tightG (h : x.InBox X) : (X.tightG x.c).Covers x.G := by
  have hi : x.c.invN.Covers (invN x.k) := x.valid.ranges.2
  have ht := h.hp.mul h.hz
  have ha := one_covers.sub (h.hp.mul (one_covers.sub hi))
  have hlo : 0 ≤ 1-x.p*(1-invN x.k) := by
    obtain ⟨_,hn,_,hp⟩ := range_order x.dom.hk
    have hm := (mul_le_mul_of_nonneg_right x.dom.hp' (sub_nonneg.mpr hn))
    unfold P at hm
    unfold invN
    linarith
  apply shrink_encloses (ha.lo_zero hlo) h.hD
    (ht.lo_zero (mul_pos x.dom.hp x.dom.hz).le) h.hG (le_max_left _ _)
    x.bounds.hG.le x.bounds.hGD
  have h₁ := x.bounds.ht
  unfold Datum.G Datum.R
  field_simp
  unfold Datum.t Datum.ρ
  ring

theorem tightMC (h : x.InBox X) : (X.tightenedMC x.c).Covers (x.MC X) := by
  have hi : x.c.invN.Covers (invN x.k) := x.valid.ranges.2
  have hf := (one_covers.sub hi).sub h.hz
  have ha := hatπ_covers.mul (hU x X)
  have hk := (mil 785).mul C_covers
  have hh := (mil 1092).mul C_covers
  have he : (rational 2 3).Covers (2/3) := by simpa using rational_covers 2 3 (by decide)
  have hu := one_covers.sub h.hu
  have ht := (hk.add (h.hp.mul (ha.sub (hk.mul hf)))).top
    (hh.add (h.hp.mul ((he.mul ha).sub (hh.mul hf))))
  apply h.hMC.meet
  have hp := sub_nonneg.mpr x.bounds.hu'
  have hj := hu.mul ht
  rw [mul_max_of_nonneg _ _ hp] at hj
  convert hj using 1
  unfold MC Lupper b M t ρ
  congr 1 <;> ring

end Datum.InBox

namespace Box

variable (X : Box) (c : Coefficients)

def tightF := X.tightG c*X.v
def tightY := rational 2300+rational 520*(X.R c).square*X.g+
  rational c.d*X.tightG c*(point 2-rational 1500*X.v)
def tight_quad := (rational 1814*X.b).square*X.tightF c/point 4
def tight_iy : Interval := ⟨0,ceilDiv (scale*scale) (X.tightY c).lo⟩
def tight_sy := if X.bounded c then (X.sy₁ c).bot (X.R c*X.tight_iy c) else X.sy₁ c
def tight_ty := if X.bounded c then X.ty₀.bot ((X.R c).square*X.tight_iy c) else X.ty₀
def tight_r₀ := X.tight_iy c*(X.mixed*X.V c+X.tight_quad c*(X.V c).square)
def tight_r₁ := X.tightenedMC c+rational 520*X.tight_sy c*(X.mixed+point 2*X.tight_quad c*X.V c)
def tight_r₂ := X.tight_quad c*(rational 520).square*X.tight_ty c
def tight_cost := X.tight_r₀ c+(X.tight_r₁ c).square/(point 4*(rational c.d-X.tight_r₂ c))
def tight_left := Coefficients.polynomialPart (rational c.a) (rational c.b) (rational c.c) X.p X.w 1 +
  X.tightG c*Coefficients.polynomialPart (rational c.e) (rational c.f) (rational c.g) X.p X.w 2
def tight_q := X.ρ*(rational c.i+rational c.j*X.tightG c)
def tight_poly := X.tight_left c-X.tight_q c*X.p*(X.r c+X.y)+rational c.j*X.H c*X.y*X.r c
def tight_extra := X.tight_q c*X.y.square*X.r c
def tight_margin := (X.tight_poly c).lo-(X.tight_cost c).hi + Coefficients.positiveFraction (X.pos c) X.D +
  Coefficients.positiveFraction (X.tight_extra c) (X.p*X.u)

def tightCheck : Bool :=
    if (X.r' c).hi < 0 ∨ X.ρ'.hi < 0 then true else
    if (X.t c).hi ≤ 0 then false else
    if (rational c.d).lo ≤ (X.tight_r₂ c).hi ∨ (X.tightY c).lo ≤ 0 then false else
    decide (0 ≤ X.tight_margin c)

end Box

namespace Datum.InBox

variable {x : Datum} {X : Box}

theorem tight_guard (h : x.InBox X) (ha : X.tightCheck x.c = true) :
    (X.tight_r₂ x.c).hi < (rational x.c.d).lo ∧ 0 < (X.tightY x.c).lo ∧ 0 ≤ X.tight_margin x.c := by
  have hr := h.hr'.hi_nonneg x.bounds.hr
  have hρ := h.hρ'.hi_nonneg x.bounds.hρ
  have ht := h.ht.hi_pos x.bounds.ht
  rw [Box.tightCheck,ite_eq_right (not_or_intro (not_lt.mpr hr) (not_lt.mpr hρ)),
    ite_eq_right (not_le.mpr ht)] at ha
  split at ha
  · contradiction
  next e => exact ⟨lt_of_not_ge (fun h₁ => e (.inl h₁)), lt_of_not_ge (fun h₂ => e (.inr h₂)),
    of_decide_eq_true ha⟩

theorem tight_F (h : x.InBox X) : (X.tightF x.c).Covers x.F := h.tightG.mul h.hv

theorem tight_Y (h : x.InBox X) : ((X.tightY x.c).lo : ℝ) ≤ (scale : ℝ)*x.Y := by
  have h15 : (rational 1500).Covers (3/2) := by convert mil 1500 using 1; norm_num
  have hy : (X.tightY x.c).Covers (denom (x.radius X) x.ρ x.d x.G x.v) :=
    (B_covers.add ((J_covers.mul h.hR.sq).mul h.hg)).add
      (((mil x.c.d).mul h.tightG).mul (two_covers.sub (h15.mul h.hv)))
  refine hy.1.trans (mul_le_mul_of_nonneg_left ?_ scale_pos_real.le)
  have hsq := pow_le_pow_left₀ (x.radius_pos X).le (x.radius_le X) 2
  have hg : 0 ≤ 1-x.ρ/2 := le_trans (by norm_num : (0:ℝ) ≤ 1/2) x.bounds.hg
  unfold Y denom
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (by unfold J; norm_num)) hg)) le_rfl

theorem tight_iy (h : x.InBox X) (hY : 0 < (X.tightY x.c).lo) : (X.tight_iy x.c).Covers (1/x.Y) := by
  have hceil : (scale : ℝ)*scale ≤
      (ceilDiv (scale*scale) (X.tightY x.c).lo : ℝ) * ((X.tightY x.c).lo : ℝ) := by
    have hh : ((-(scale*scale) / (X.tightY x.c).lo : ℤ) : ℝ) * ((X.tightY x.c).lo : ℝ) ≤
        -((scale : ℝ)*scale) := by exact_mod_cast Int.ediv_mul_le (-(scale*scale)) hY.ne'
    rw [ceilDiv,Int.cast_neg,neg_mul]
    linarith
  have hlo : (0:ℝ) < (X.tightY x.c).lo := by exact_mod_cast hY
  have hinv := one_div_pos.mpr x.bounds.hY
  have hn := (mul_pos scale_pos_real hinv).le
  refine ⟨by simpa [Box.tight_iy] using hn,(mul_le_mul_iff_left₀ hlo).mp ?_⟩
  refine (mul_le_mul_of_nonneg_left h.tight_Y hn).trans ?_
  rw [show (scale : ℝ)*(1/x.Y)*(scale*x.Y) = scale*scale by
    have := x.bounds.hY
    field_simp]
  exact hceil

theorem tight_sy (h : x.InBox X) (hY : 0 < (X.tightY x.c).lo) :
    (X.tight_sy x.c).Covers (x.R/x.Y) := by
  unfold Box.tight_sy
  split
  next e =>
    have hh := h.hR
    rw [radius_exact e] at hh
    have hm := hh.mul (h.tight_iy hY)
    rw [← mul_div_assoc,mul_one] at hm
    exact h.hsy₁.bot_le hm le_rfl
  next => exact h.hsy₁

theorem tight_ty (h : x.InBox X) (hY : 0 < (X.tightY x.c).lo) :
    (X.tight_ty x.c).Covers (x.R^2/x.Y) := by
  unfold Box.tight_ty
  split
  next e =>
    have hh := h.hR
    rw [radius_exact e] at hh
    have hm := hh.sq.mul (h.tight_iy hY)
    rw [← mul_div_assoc,mul_one] at hm
    exact h.hty₀.bot_le hm le_rfl
  next => exact h.hty₀

theorem tight_quad (h : x.InBox X) : (X.tight_quad x.c).Covers (quad x.b x.F) := by
  rw [quad,← mul_pow]
  exact ((C_covers.mul h.hb).sq.mul h.tight_F).div four_covers
    (mul_nonneg (sq_nonneg _) x.bounds.hF.le) (by decide)

theorem tight_r₀ (h : x.InBox X) (hY : 0 < (X.tightY x.c).lo) :
    (X.tight_r₀ x.c).Covers (r₀ x.b x.F (x.Vupper X) x.W x.Y) := by
  unfold r₀
  rw [div_eq_inv_mul,← one_div]
  exact (h.tight_iy hY).mul ((h.hmixed.mul h.hV).add (h.tight_quad.mul h.hV.sq))

theorem tight_r₁ (h : x.InBox X) (hY : 0 < (X.tightY x.c).lo) :
    (X.tight_r₁ x.c).Covers (r₁ x.b x.F (x.Vupper X) x.W x.Y x.R (x.MC X)) := by
  unfold r₁
  rw [mul_div_assoc]
  exact h.tightMC.add ((J_covers.mul (h.tight_sy hY)).mul
    (h.hmixed.add ((two_covers.mul h.tight_quad).mul h.hV)))

theorem tight_r₂ (h : x.InBox X) (hY : 0 < (X.tightY x.c).lo) :
    (X.tight_r₂ x.c).Covers x.r2 := by
  rw [show x.r2 = quad x.b x.F*J^2*(x.R^2/x.Y) by unfold r2 r₂ Y; ring]
  exact (h.tight_quad.mul J_covers.sq).mul (h.tight_ty hY)

theorem tight_cost (h : x.InBox X) (ha : X.tightCheck x.c = true) :
    (X.tight_cost x.c).Covers (x.upperCost X) := by
  obtain ⟨hr,hY,_⟩ := h.tight_guard ha
  have hden : (rational x.c.d-X.tight_r₂ x.c).Covers (x.d-x.r2) :=
    (mil x.c.d).sub (h.tight_r₂ hY)
  have hpos : 0 < (rational x.c.d-X.tight_r₂ x.c).lo := sub_pos.mpr hr
  have hprod : 1*scale ≤ (point 4).lo*(rational x.c.d-X.tight_r₂ x.c).lo := by
    change 1*1000000000 ≤ 4000000000*(rational x.c.d-X.tight_r₂ x.c).lo
    omega
  have hmul := four_covers.mul_floor hden (by decide) hpos.le hprod
  exact (h.tight_r₀ hY).add ((h.tight_r₁ hY).sq.div (four_covers.mul hden) (sq_nonneg _)
    (lt_of_lt_of_le (by decide : (0:ℤ) < 1) hmul))

theorem tight_cost_bound (h : x.InBox X) (ha : X.tightCheck x.c = true) :
    (scale : ℝ)*x.cost ≤ ((X.tight_cost x.c).hi:ℝ) :=
  (mul_le_mul_of_nonneg_left h.cost_le scale_pos_real.le).trans (h.tight_cost ha).2

theorem tight_left (h : x.InBox X) : (X.tight_left x.c).Covers x.left := by
  have hf := Coefficients.polynomialPart_covers (mil x.c.a) (mil x.c.b) (mil x.c.c) h.hp h.hw 1
  have hg := Coefficients.polynomialPart_covers (mil x.c.e) (mil x.c.f) (mil x.c.g) h.hp h.hw 2
  rw [Int.cast_one,one_mul] at hf
  rw [Int.cast_ofNat] at hg
  exact hf.add (h.tightG.mul hg)

theorem tight_q (h : x.InBox X) : (X.tight_q x.c).Covers x.q :=
  h.hρ.mul ((mil x.c.i).add ((mil x.c.j).mul h.tightG))

theorem tight_regular (h : x.InBox X) : (X.tight_poly x.c).Covers x.regular :=
  (h.tight_left.sub ((h.tight_q.mul h.hp).mul (h.hr.add h.hy))).add
    ((((mil x.c.j).mul h.hH).mul h.hy).mul h.hr)

theorem tight_extra (h : x.InBox X) : (X.tight_extra x.c).Covers x.extra :=
  (h.tight_q.mul h.hy.sq).mul h.hr

theorem tight_polynomial_bound (h : x.InBox X) :
    ((X.tight_poly x.c).lo:ℝ) + Coefficients.positiveFraction (X.pos x.c) X.D +
      Coefficients.positiveFraction (X.tight_extra x.c) (X.p*X.u) ≤
      (scale:ℝ)*(x.poly+aLo*x.Lambda) := by
  rw [x.decomposition,mul_add,mul_add]
  exact add_le_add (add_le_add h.tight_regular.1
    (Coefficients.positiveFraction_le h.hpos h.hD x.pos_nonneg x.dom.hD))
    (Coefficients.positiveFraction_le h.tight_extra (h.hp.mul h.hu) x.extra_nonneg
      (mul_pos x.dom.hp x.bounds.hu))

theorem tightSound (h : x.InBox X) (ha : X.tightCheck x.c = true) : x.Estimate := by
  refine ⟨x.r2_lt,(mul_le_mul_iff_right₀ scale_pos_real).mp ?_⟩
  have hm : (0:ℝ) ≤ X.tight_margin x.c := by exact_mod_cast (h.tight_guard ha).2.2
  simp only [Box.tight_margin,Int.cast_add,Int.cast_sub] at hm
  linarith only [hm,h.tight_cost_bound ha,h.tight_polynomial_bound]

end Datum.InBox

namespace Speed

/-- Inline the interval stages so that each endpoint can be shared within
a single leaf. The product is a parameter so the kernel can reduce on
natural numbers for nonnegative intervals. -/
def tightened (prod : Interval → Interval → Interval) (c : Coefficients) (X : Box) : Bool :=
  letI : Mul Interval := ⟨prod⟩
  let p := X.p
  let z := X.z
  let D := X.D
  let v := X.v
  let B := rational 2300
  let J := rational 520
  let d := rational c.d
  let iN := c.invN
  let P := c.pRange
  let y := point 1 - p
  let r' := P - p
  let ρ' := point 1 - p*(point 1-z)
  if r'.hi < 0 ∨ ρ'.hi < 0 then true else
    let r : Interval := ⟨max 0 r'.lo, r'.hi⟩
    let ρ := ρ'.unit
    let t₁ := point 1 - p*(point 1 - iN - z)
    let t₂ := ρ + p*iN
    let t : Interval := ⟨max (max t₁.lo iN.lo) t₂.lo,min t₁.hi t₂.hi⟩
    if t.hi ≤ 0 then false else
      let Xp := D*p
      let cap := 100 * scale
      let rl := min cap (Xp.lo * scale / t.hi)
      let bounded := decide (0 < t.lo ∧ Xp.hi*scale ≤ t.lo*cap)
      let rh := if bounded then ceilDiv (Xp.hi*scale) t.lo else cap
      let R : Interval := ⟨rl,rh⟩
      let w := p*p*z
      let G' := R*z
      let raw : Interval := ⟨max 0 G'.lo,if bounded then min G'.hi D.hi else D.hi⟩
      let af := point 1-p*(point 1-iN)
      let bf := p*z
      let G := Box.shrink ⟨max 0 af.lo,af.hi⟩ ⟨max 0 bf.lo,bf.hi⟩ D raw
      let H := if 0 < t.lo ∧ 0 < c.j then (D*ρ/t).unit else ⟨0,scale⟩
      let u := z*v
      let F := G*v
      let b := p*(point 1-u)
      let W := rational 1526*p*D
      let g := point 1-rational 500*ρ
      let Y := B+J*R.square*g+d*G*(point 2-rational 1500*v)
      let C := rational 1814
      let pi := rational 3141593 1000000
      let U := if p.hi ≤ 1050*scale/1000 ∧ c.U = 837 then rational 823 else rational c.U
      let V₀ := rational 1450
      let V := if 0 < p.lo then V₀.bot ((point 1).top (point 2*pi*(P-point 1)/p)) else V₀
      let L := pi*b*U
      let M := C*(point 1-u)*t
      let plain := top (L+rational 785*M) (rational 2 3*L+rational 1092*M)
      let f := point 1-iN-z
      let a := pi*U
      let k := rational 785*rational 1814
      let h := rational 1092*rational 1814
      let MC := plain.meet ((point 1-u)*top (k+p*(a-k*f)) (h+p*(rational 2 3*a-h*f)))
      let mixed := C*b*W/point 2
      let quad := (C*b).square*F/point 4
      let iy : Interval := ⟨0,ceilDiv (scale*scale) Y.lo⟩
      let sy₀ : Interval := ⟨0,(rational 647).hi⟩
      let ty₀ : Interval := ⟨0,(point 1/(J*g)).hi⟩
      let sy₁ := if scale < rl then sy₀.bot (point 1/(J*g*R)) else sy₀
      let sy := if bounded then sy₁.bot (R*iy) else sy₁
      let ty := if bounded then ty₀.bot (R.square*iy) else ty₀
      let r₀ := iy*(mixed*V+quad*V.square)
      let r₁ := MC+J*sy*(mixed+point 2*quad*V)
      let r₂ := quad*J.square*ty
      if d.lo ≤ r₂.hi ∨ Y.lo ≤ 0 then false else
        let cost := r₀ + r₁.square / (point 4*(d-r₂))
        let left := speedPoly prod (rational c.a) (rational c.b) (rational c.c) p w 1 +
          G*speedPoly prod (rational c.e) (rational c.f) (rational c.g) p w 2
        let q := ρ*(rational c.i+rational c.j*G)
        let poly := left-q*p*(r+y)+rational c.j*H*y*r
        let err := (u-rational 1 3).square*(rational 4 3-u)
        let pos := B*rational 46766 100000*C.square*p*t*err
        let extra := q*y.square*r
        decide (0 ≤ poly.lo-cost.hi + Coefficients.positiveFraction pos D + Coefficients.positiveFraction extra (p*u))

theorem tightened_eq (c : Coefficients) (X : Box) :
    tightened fastMul c X = X.tightCheck c := by
  rw [fastMul_eq]
  rfl

/-- A certificate for the same proposition as `Verified.packed`. -/
theorem tightPacked {r : Fin 6} {X : Box} {fuel bits : ℕ}
    (h : Plan.read (tightened fastMul (constants r)) fuel bits X = some 0) :
    Verified r X := by
  intro x hr hx
  subst r
  refine Plan.read_sound (p := x.p) (z := x.z) (D := x.D) (v := x.v)
    (accept := tightened fastMul (constants x.row)) ?_ ⟨hx.hp,hx.hz,hx.hD,hx.hv⟩ h
  intro Y hy e
  rw [tightened_eq] at e
  exact Datum.InBox.tightSound ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2⟩ e

end Speed
end HeunSpectralTrees.Finite.High
