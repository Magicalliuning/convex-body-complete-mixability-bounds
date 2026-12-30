import SignCover

/-! An explicit interval parameterization of the chamber in which both
diagonals at one vertex fail the strict test. The endpoints k=1 and
w=top represent equal neighboring ears and equality of the first test. -/
noncomputable section
namespace PentMix.Table.Signs

variable {p q u v k t w : ℝ}

def spanD (k t : ℝ) := 1 + t*(1+t-k)
def top (k t p : ℝ) := (t-p*spanD k t)/(t-p)

structure RangeI (k t p w : ℝ) : Prop where
  k0 : 0 < k
  k1 : k ≤ 1
  t0 : 0 < t
  p0 : 0 < p
  pd : p*spanD k t < t
  w0 : 0 < w
  w1 : w ≤ top k t p

lemma left_factor (u v p q : ℝ) :
    left u v p q = (p-q)*(1+q-v) - p*((1-u)*(1-v)-p*q) := by
  unfold left z
  ring

lemma first_sign (h : Strict u v p q) (hd : q ≤ p) (ha : left u v p q ≤ 0) :
    u < 1 ∧ v < 1 ∧ p*u < q := by
  have he := h.p0
  rw [left_factor] at ha
  have hf : 0 ≤ (1-u)*(1-v)-p*q :=
    nonneg_of_mul_nonneg_right
      ((mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h.v1.le)).trans
        (sub_nonpos.mp ha)) he
  have hu : u < 1 := by
    have hm := mul_pos h.q0 (sub_pos.mpr h.u1)
    by_contra! hg
    linarith only [hf,hm,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg)
      (sub_nonneg.mpr h.v1.le)]
  have hv : v < 1 := by
    by_contra! hg
    linarith only [hf,mul_pos h.p0 h.q0,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le) (sub_nonpos.mpr hg)]
  refine ⟨hu,hv,?_⟩
  by_contra! hg
  have hh := mul_pos h.q0 (add_pos_of_nonneg_of_pos (sub_nonneg.mpr hd) (sq_pos_of_pos he))
  linarith only [ha,hh,mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hg)]

lemma first_formula (k t p w : ℝ) (ht : 0 < t) :
    t * left (p*k/t) (w+p*t) p (p*k) =
      p*k * ((t-p)*w - (t-p*spanD k t)) := by
  unfold left z spanD
  field_simp
  ring

theorem isolated_to_range (h : Strict u v p q) (hd : q ≤ p) (ha : left u v p q ≤ 0) :
    ∃ k t w, RangeI k t p w ∧ u = p*k/t ∧ v = w+p*t ∧ q = p*k := by
  let k := q/p
  let t := q/u
  let w := v-p*t
  have hk := div_pos h.q0 h.p0
  have ht : 0 < t := div_pos h.q0 h.u0
  have he : p*k = q := mul_div_cancel₀ q h.p0.ne'
  have hu : u = p*k/t := by
    rw [he,eq_div_iff ht.ne',show u*t=q from mul_div_cancel₀ q h.u0.ne']
  have hv : v = w+p*t := (sub_add_cancel v _).symm
  have hpt : p < t := (lt_div_iff₀ h.u0).mpr (first_sign h hd ha).2.2
  have hw : 0 < w := by
    have hz := h.z0
    unfold z at hz
    unfold w t
    rw [sub_pos,← mul_div_assoc,div_lt_iff₀ h.u0]
    linarith only [hz]
  have hb := first_formula k t p w ht
  rw [← hu,← hv,he] at hb
  have hlt : (t-p)*w ≤ t-p*spanD k t := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ h.q0
    rw [← hb]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le ha
  have hpos := lt_of_lt_of_le (mul_pos (sub_pos.mpr hpt) hw) hlt
  exact ⟨k,t,w,⟨hk,(div_le_one h.p0).mpr hd,ht,h.p0,sub_pos.mp hpos,hw,
    (le_div_iff₀ (sub_pos.mpr hpt)).mpr (by rw [mul_comm];exact hlt)⟩,hu,hv,he.symm⟩

theorem range_to_isolated (h : RangeI k t p w) :
    Domain (p*k/t) (w+p*t) p (p*k) ∧ left (p*k/t) (w+p*t) p (p*k) ≤ 0 := by
  have hk := h.k0
  have ht := h.t0
  have hp := h.p0
  have hk1 := h.k1
  have hpos := mul_pos hp hk
  have hpd := h.pd
  unfold spanD at hpd
  have hpt : p < t := by
    linarith only [hpd,mul_pos (mul_pos hp ht) (show 0 < 1+t-k by linarith)]
  have hu : p*k/t < k := (div_lt_iff₀ ht).mpr (by
    rw [mul_comm];exact mul_lt_mul_of_pos_left hpt hk)
  have hw := (le_div_iff₀ (sub_pos.mpr hpt)).mp h.w1
  have hv : w+p*t < 1 := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hpt.le)
    unfold spanD at hw
    linarith only [hw,mul_pos (mul_pos hp ht) (show 0 < 1+p-k by linarith)]
  have hz : 0 < z (p*k/t) (w+p*t) p (p*k) := by
    have he : z (p*k/t) (w+p*t) p (p*k) = p*k/t*w := by
      unfold z
      field_simp
      ring
    rw [he]
    exact mul_pos (div_pos hpos ht) h.w0
  have hs : Strict (p*k/t) (w+p*t) p (p*k) :=
    ⟨div_pos hpos ht,add_pos h.w0 (mul_pos hp ht),hp,hpos,by linarith,by linarith,hz⟩
  have hh : left (p*k/t) (w+p*t) p (p*k) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ ht
    rw [first_formula k t p w ht]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr (by rw [mul_comm];exact hw))
  exact ⟨⟨hs,mul_le_of_le_one_right hp.le hk1,.inl hh⟩,hh⟩

end PentMix.Table.Signs
