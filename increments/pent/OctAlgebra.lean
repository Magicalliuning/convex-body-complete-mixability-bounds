import OctChoice

/-! Rational bounds for the two possible sizes of the negative half. -/
noncomputable section
open Set
namespace PentMix.Table.Eight

variable {G B H W L R : ℝ}

lemma rectangle {r : ℝ} (hr : 4/5 ≤ r) (hr' : r ≤ 61/60)
    (hb : 3/5 ≤ B) (hb' : B ≤ 1) :
    0 ≤ 13/10*r + 7/5*r*B - B^2 - 27/16*r^2 := by
  have ht := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')
  have hl : 0 ≤ 13/10*r + 7/5*r*(3/5) - (3/5:ℝ)^2 - 27/16*r^2 := by
    linarith only [ht,hr,hr']
  have hu : 0 ≤ 13/10*r + 7/5*r*1 - (1:ℝ)^2 - 27/16*r^2 := by
    linarith only [ht,hr,hr']
  linarith only [mul_nonneg (sub_nonneg.mpr hb) hu,
    mul_nonneg (sub_nonneg.mpr hb') hl,
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb')]

lemma modest (hw : 0 < W) (hw' : W ≤ 20/21) (hb : 3/5 ≤ B) (hb' : B ≤ 1)
    (h₁ : 4/5*W ≤ G) (h₂ : G ≤ 61/60*W)
    (hh : W*B-W^2*B^2/(4*G) ≤ H) :
    27/32*G ≤ 2*H+(1/3-W)*(2*B-1) := by
  have hg : 0 < G := lt_of_lt_of_le (by positivity) h₁
  have hq := rectangle ((le_div_iff₀ hw).mpr h₁) ((div_le_iff₀ hw).mpr h₂) hb hb'
  have hq' : 0 ≤ 13/10*G*W + 7/5*G*W*B - W^2*B^2 - 27/16*G^2 := by
    have hh' : 13/10*G*W + 7/5*G*W*B - W^2*B^2 - 27/16*G^2 =
        (13/10*(G/W) + 7/5*(G/W)*B - B^2 - 27/16*(G/W)^2)*W^2 := by
      field_simp
    rw [hh']
    exact mul_nonneg hq (sq_nonneg W)
  have he := mul_nonneg (mul_nonneg (show 0 ≤ 2/3-7/10*W by linarith only [hw'])
    (show 0 ≤ 2*B-1 by linarith only [hb])) hg.le
  have hs : W*B-H ≤ W^2*B^2/(4*G) := by linarith only [hh]
  rw [le_div_iff₀ (by positivity : 0 < 4*G)] at hs
  apply le_of_mul_le_mul_left _ hg
  linarith only [hq',hs,he]

lemma substantial (hw : L+R ≤ 20/21) (hb : 3/5 ≤ B) (hb' : B ≤ 1)
    (hw₀ : 2/3 ≤ L+R) (hbig : 61/60*(L+R) ≤ G)
    (ht : G-H ≤ 523/1000*large L R + 1/3000) :
    27/32*G ≤ 2*H+(1/3-(L+R))*(2*B-1)+(1+B)*gain L R := by
  have h₀ : 0 ≤ gain L R := gain_nn L R
  have h₁ : 13/20*|R-L|-(1-21/20*(L+R))/3 ≤ gain L R := le_max_right _ _
  have hx := mul_nonneg (show 0 ≤ L+R-1/3 by linarith only [hw₀]) (sub_nonneg.mpr hb')
  have hy := mul_nonneg (show 0 ≤ B by linarith only [hb]) h₀
  unfold large at ht
  linarith only [hx,hy,ht,hbig,hw,h₀,h₁,abs_nonneg (R-L)]

theorem cost_floor (hw : L+R ≤ 20/21) (hb : 3/5 ≤ B) (hb' : B ≤ 1)
    (hw₀ : 2/3 ≤ L+R) (hl : 4/5*(L+R) ≤ G)
    (hh : (L+R)*B-(L+R)^2*B^2/(4*G) ≤ H)
    (ht : G-H ≤ 523/1000*large L R + 1/3000) :
    27/32*G ≤ 2*H+(1/3-(L+R))*(2*B-1)+(1-(L+R))*(1-B)^2/2+(1+B)*gain L R := by
  have hx := mul_nonneg (show 0 ≤ 1-(L+R) by linarith only [hw]) (sq_nonneg (1-B))
  rcases le_total G (61/60*(L+R)) with h|h
  · have hy := mul_nonneg (show 0 ≤ 1+B by linarith only [hb]) (gain_nn L R)
    linarith only [hx,hy,modest (by linarith only [hw₀] : 0 < L+R) hw hb hb' hl h hh]
  · linarith only [hx,substantial hw hb hb' hw₀ h ht]

end PentMix.Table.Eight
