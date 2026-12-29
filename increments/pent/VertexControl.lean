import ExplicitCore

noncomputable section
namespace PentMix.Table.Local
open Five.Sample
variable {p : Verts}
abbrev rho : ℝ := 1/10^10

lemma smallPoint (i : Fin 5) : Small (point i) := by
  intro j
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
    norm_num [base0,base1,base2,base3,base4,a,b,c,d,x]

lemma Tight.area (hp : Tight p) (i j k : Fin 5) :
    |det (p i) (p j) (p k)-det (point i) (point j) (point k)| ≤ 72*rho :=
  det_error (hp i) (hp j) (hp k) (smallPoint i) (smallPoint j) (smallPoint k) (by norm_num)

lemma Tight.order (hp : Tight p) : positive p := by
  have ho (i j k : Fin 5) (h : 1 ≤ det (point i) (point j) (point k)) :
      0 < det (p i) (p j) (p k) := by
    have hb := (abs_le.mp (hp.area i j k)).1
    unfold rho at hb
    linarith only [h,hb]
  refine ⟨ho 0 1 2 ?_,ho 0 1 3 ?_,ho 0 1 4 ?_,ho 0 2 3 ?_,ho 0 2 4 ?_,ho 0 3 4 ?_,
    ho 1 2 3 ?_,ho 1 2 4 ?_,ho 1 3 4 ?_,ho 2 3 4 ?_⟩
  all_goals norm_num [det,base0,base1,base2,base3,base4,a,b,c,d,x]

lemma Tight.size (hp : Tight p) :
    |twice (p 0) (p 1) (p 2) (p 3) (p 4) - 15| ≤ 216*rho := by
  have h1 := abs_le.mp (hp.area 0 1 2)
  have h2 := abs_le.mp (hp.area 0 2 3)
  have h3 := abs_le.mp (hp.area 0 3 4)
  rw [show det (point 0) (point 1) (point 2) = 8 by norm_num [det,base0,base1,base2,a,b,c]] at h1
  rw [show det (point 0) (point 2) (point 3) = 6 by norm_num [det,base0,base2,base3,a,c,d]] at h2
  rw [show det (point 0) (point 3) (point 4) = 1 by norm_num [det,base0,base3,base4,a,d,x]] at h3
  unfold twice
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3]

lemma ratio_error {r t m : ℝ} (hr : |r-m| ≤ 72*rho) (ht : |t-15| ≤ 216*rho)
    (hm : |m| ≤ 8) : |r/t-m/15| ≤ 14*rho := by
  have h₀ : 14 < t := by unfold rho at ht; linarith only [(abs_le.mp ht).1]
  have h₁ : 0 < t := by linarith
  rw [show r/t-m/15=((r-m)*15-(t-15)*m)/(t*15) by field_simp; ring,
    abs_div,abs_of_pos (mul_pos h₁ (by norm_num : (0:ℝ)<15)),
    div_le_iff₀ (mul_pos h₁ (by norm_num : (0:ℝ)<15))]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<15)]
  have hk := mul_le_mul ht hm (abs_nonneg _) (by unfold rho; positivity)
  unfold rho at hr hk ⊢
  linarith only [hr,hk,h₀]

lemma blend_error {a b a' b' t u : ℝ} (ha : |a-a'| ≤ rho) (hb : |b-b'| ≤ rho)
    (hs : |a'| ≤ 4) (ht : |b'| ≤ 4) (htu : |t-u| ≤ 14*rho) (hv : 0 ≤ t) (hw : t ≤ 1) :
    |(t*a+(1-t)*b)-(u*a'+(1-u)*b')| ≤ 113*rho := by
  rw [show (t*a+(1-t)*b)-(u*a'+(1-u)*b') =
    (t*(a-a')+(1-t)*(b-b'))+(t-u)*(a'-b') by ring]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg (sub_nonneg.mpr hw)]
  have hy : |a'-b'| ≤ 8 := by linarith only [hs,ht,abs_sub a' b']
  linarith only [mul_le_mul_of_nonneg_left ha hv,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hw),
    mul_le_mul htu hy (abs_nonneg _) (by unfold rho; positivity)]

lemma Tight.center (hp : Tight p) : Near (centroid (region p)) fixedG (76*rho) := by
  let W := twice (p 0) (p 1) (p 2) (p 3) (p 4)
  let s := det (p 0) (p 1) (p 2) / W
  let t := det (p 0) (p 3) (p 4) / W
  have hc := hp.order.cycle
  have hs : |s-8/15| ≤ 14*rho := by
    apply ratio_error _ hp.size (by norm_num)
    simpa only [show det (point 0) (point 1) (point 2) = 8 by
      norm_num [det,base0,base1,base2,a,b,c]] using hp.area 0 1 2
  have ht : |t-1/15| ≤ 14*rho := by
    apply ratio_error _ hp.size (by norm_num)
    simpa only [show det (point 0) (point 3) (point 4) = 1 by
      norm_num [det,base0,base3,base4,a,d,x]] using hp.area 0 3 4
  intro i
  have h₁ := blend_error (hp 1 i) (hp 3 i) (smallPoint 1 i) (smallPoint 3 i) hs
    (div_nonneg hc.abc.le hc.twice_pos.le) ((div_le_one hc.twice_pos).mpr
      (by unfold twice; linarith only [hc.acd,hc.ade]))
  have h₂ := blend_error (hp 4 i) (hp 2 i) (smallPoint 4 i) (smallPoint 2 i) ht
    (div_nonneg hc.ade.le hc.twice_pos.le) ((div_le_one hc.twice_pos).mpr
      (by unfold twice; linarith only [hc.abc,hc.acd]))
  have he : point 0 i + (8/15 * point 1 i + (1-8/15)*point 3 i) +
      (1/15*point 4 i + (1-1/15)*point 2 i) = 3*fixedG i := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num [fixedG,base0,base1,base2,base3,base4,a,b,c,d,x]
  have hu := congrArg (fun z : E => z i) (hc.fan_sum hp.order.isPentagon)
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hu
  change p 0 i + (s*p 1 i + (1-s)*p 3 i) + (t*p 4 i + (1-t)*p 2 i) =
    (↑(3:ℕ):ℝ) * centroid (region p) i at hu
  norm_num only [Nat.cast_ofNat] at hu
  rw [abs_le]
  have hu₀ : |p 0 i - point 0 i| ≤ rho := hp 0 i
  obtain ⟨a1,b1⟩ := abs_le.mp h₁
  obtain ⟨a2,b2⟩ := abs_le.mp h₂
  obtain ⟨a3,b3⟩ := abs_le.mp hu₀
  have hr : 0 ≤ rho := by unfold rho; norm_num
  constructor
  · linear_combination (a1+a2+a3+ hu - he + hr)/3
  · linear_combination (b1+b2+b3- hu + he + hr)/3

end PentMix.Table.Local
