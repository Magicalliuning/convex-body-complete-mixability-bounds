import SideArea
import AffineMix

noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def reverseFrame : Frame :=
  (ContinuousLinearEquiv.neg ℝ (M := Plane)).toContinuousAffineEquiv

def swapFrame : Frame :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousAffineEquiv

lemma reverse_square : reverseFrame '' Q = Q := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact Q_neg hx
  · intro x hx
    exact ⟨-x,Q_neg hx,neg_neg _⟩

lemma swap_square : swapFrame '' Q = Q := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.2,hx.1⟩
  · intro x hx
    exact ⟨x.swap,⟨hx.2,hx.1⟩,rfl⟩

lemma frame_convex (e : Frame) {K : Set Plane} (hK : Convex ℝ K) : Convex ℝ (e '' K) :=
  hK.affine_image e.toAffineEquiv.toAffineMap

variable {K : Set Plane} {p : Plane}

lemma horizontal (hc : IsCompact K) (hK : Convex ℝ K) (hQ : Q ⊆ K)
    (hr : 48 * areaOf K ≤ 49 * areaOf Q) (hp : p ∈ K) :
    p.1 ∈ Icc (-(11/10:ℝ)) (11/10) := by
  have h₁ := frame_ratio reverseFrame hr
  have h₂ := image_mono (f := reverseFrame) hQ
  rw [reverse_square] at h₁ h₂
  have ha := right_bound (hc.image reverseFrame.continuous) (frame_convex reverseFrame hK)
    h₂ h₁ (mem_image_of_mem reverseFrame hp)
  change -p.1 ≤ 11/10 at ha
  exact ⟨by linarith only [ha],right_bound hc hK hQ hr hp⟩

lemma shell_support (hc : IsCompact K) (hK : Convex ℝ K) (hQ : Q ⊆ K)
    (hr : 48 * areaOf K ≤ 49 * areaOf Q) : K ⊆ Big := by
  intro x hx
  have h₁ := frame_ratio swapFrame hr
  have h₂ := image_mono (f := swapFrame) hQ
  rw [swap_square] at h₁ h₂
  exact ⟨horizontal hc hK hQ hr hx, horizontal (hc.image swapFrame.continuous)
    (frame_convex swapFrame hK) h₂ h₁ (mem_image_of_mem swapFrame hx)⟩

lemma unnormalize (ha : 0 < areaOf K) (F : Plane → ℝ) :
    (∫ x in K, F x) = areaOf K * ∫ x, F x ∂uniformOn K := by
  rw [uniform_integral,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

/-- Charge the entire nonnegative affine correction to the core.
No conditional law on a shell of area zero is needed. -/
lemma body_test (hc : IsCompact K) (hK : Convex ℝ K) (hQ : Q ⊆ K)
    (hr : 48 * areaOf K ≤ 49 * areaOf Q) (hz : center (uniformOn K) = 0)
    {F : Plane → ℝ} (hf : Continuous F) (h : Minor F) : 0 ≤ ∫ x, F x ∂uniformOn K := by
  have ha := area_pos_of_square hc hQ
  have hp := uniform_prob_of_pos ha
  have hs := shell_support hc hK hQ hr
  have hm : ∀ᵐ x ∂uniformOn K, x ∈ Big :=
    (uniform_mem hc.measurableSet).mono (fun _ hx => hs hx)
  obtain ⟨a,b,hab⟩ := h.2
  let G := adjusted F 48 a b
  have hg : Continuous G := adj_c hf 48 a b
  have hn : 0 ≤ᵐ[volume.restrict K] G :=
    (ae_restrict_mem hc.measurableSet).mono (fun x hx => sub_nonneg.mpr (hab x (hs hx)))
  have hi : Integrable G (volume.restrict K) := hg.continuousOn.integrableOn_compact hc
  have he := integral_mono_measure (Measure.restrict_mono hQ le_rfl) hn hi
  have heq : (∫ x, G x ∂uniformOn K) = (∫ x, F x ∂uniformOn K) + 48 * av F := by
    rw [adjusted_integral hm hz hf,probReal_univ,one_mul]
  have heq' : (∫ x, G x ∂uniformQ) = (48+1)*av F := by
    rw [← av_eq hg,av_adjusted hf]
  rw [unnormalize (by rw [area_square]; norm_num : 0 < areaOf Q),unnormalize ha,
    uniform_square,heq',heq] at he
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [he,mul_le_mul_of_nonneg_right hr h.1]

lemma normalized_body (hc : IsCompact K) (hK : Convex ℝ K) (hQ : Q ⊆ K)
    (hr : 48 * areaOf K ≤ 49 * areaOf Q) (hz : center (uniformOn K) = 0)
    (n : ℕ) (hn : 3 ≤ n) : CompletelyMixable n (uniformOn K) := by
  have := uniform_prob_of_pos (area_pos_of_square hc hQ)
  rw [CompletelyMixable,hz,smul_zero]
  exact joint_all _ (fun _ hf h => body_test hc hK hQ hr hz hf h) n hn

end ParaShell
