import OrbitLaw

/-! Translate the test back to an arbitrary vertex list for the given
input pentagon, keeping one joint probability law in the output. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Vary
open Normalize

variable {p : Corners} {P : Set E} {n : ℕ}

lemma order_of_cycle (h : Rim.ordered P p) : ordered p :=
  ⟨h.abc,h.abd,h.abe,h.acd,h.ace,h.ade,h.bcd,h.bce,h.bde,h.cde⟩

lemma adjusted_order (h : ordered p) : ordered (adjusted p) :=
  ordered_shift h _

lemma adjusted_zero (h : ordered p) : center (adjusted p) = 0 := by
  have hc : adjusted p ∈ closure family := subset_closure (show adjusted p ∈ family from ⟨p,h,rfl⟩)
  ext i
  change (area (adjusted p))⁻¹ * score (coord i) (adjusted p) = 0
  rw [centered_moment hc i,mul_zero]

lemma shift_frame (x g : E) :
    frame (-g) (xy 1 0) (xy 0 1) x = x-g := by
  ext i
  fin_cases i <;> simp [frame,xy] <;> ring

lemma shift_published (g : E) (h : Published P n) : Published ((fun x => x-g) '' P) n := by
  obtain ⟨μ,hμ,hm,s,hs⟩ := h
  have hj : Joint P n s := ⟨μ,hμ,hm,hs⟩
  have hv : det 0 (xy 1 0) (xy 0 1) ≠ 0 := by norm_num [det,xy]
  obtain ⟨ν,hν,hmap,hz⟩ := frame_joint (o:=-g) hv hj
  have he : frame (-g) (xy 1 0) (xy 0 1) = (fun x => x-g) := funext fun x => shift_frame x g
  rw [he] at hmap
  exact ⟨ν,hν,hmap,_,hz⟩

lemma shift_polygon (hp : IsPentagon P) (h : Rim.ordered P p) :
    polygon (adjusted p) = (fun x => x-Rim.mean p) '' P := by
  have hu : polygon p = P := by rw [polygon,hull5,← h.vertices,hp.hull]
  have he : (fun x => x-Rim.mean p) = frame (-Rim.mean p) (xy 1 0) (xy 0 1) :=
    funext fun x => (shift_frame x _).symm
  rw [← hu,he,polygon,polygon,frame_hull5]
  simp only [adjusted,shiftBy,shift_frame]

theorem adjusted_iff (hp : IsPentagon P) (h : Rim.ordered P p) :
    Published P n ↔ Published (polygon (adjusted p)) n := by
  rw [shift_polygon hp h]
  refine ⟨shift_published _,fun hm => ?_⟩
  have hf := shift_published (-Rim.mean p) hm
  rw [image_image] at hf
  simpa only [sub_neg_eq_add,sub_add_cancel,image_id'] using hf

theorem motion_original [NeZero n] (hp : IsPentagon P) (h : Rim.ordered P p) :
    Published P n ↔ MotionLaw n (adjusted p) :=
  (adjusted_iff hp h).trans (motion_iff (adjusted_order (order_of_cycle h))
    (adjusted_zero (order_of_cycle h)))

theorem original_joint [NeZero n] (hp : IsPentagon P) (h : Rim.ordered P p)
    (hm : MotionLaw n (adjusted p)) :
    ∃ μ : Measure (Fin n → E), IsProbabilityMeasure μ ∧
      (∀ i, μ.map (fun x => x i) = (volume P)⁻¹ • volume.restrict P) ∧
      ∀ᵐ x ∂μ, ∑ i, x i = n • (∫ y, y ∂((volume P)⁻¹ • volume.restrict P)) :=
  (published_iff hp n).mp ((motion_original hp h).mpr hm)

theorem all_counts_motion (hp : IsPentagon P) (h : Rim.ordered P p) :
    (∀ n : ℕ, 3 ≤ n → Published P n) ↔
      MotionLaw 3 (adjusted p) ∧ MotionLaw 4 (adjusted p) ∧ MotionLaw 5 (adjusted p) := by
  rw [← motion_original hp h,← motion_original hp h,← motion_original hp h]
  simp_rw [published_iff hp,mix_all_iff]

end PentMix.Table.Vary
