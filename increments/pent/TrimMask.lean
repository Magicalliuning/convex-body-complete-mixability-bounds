import TrimShape

/- A rectangle, a diagonal strip and a null boundary meet all pairs
left by two prefixes from the three chosen contacts. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Trim
open Normalize Pair LocalAreas

def B := K ∩ {p : E | p 0 ≤ 4*m-31/32 ∧ m ≤ p 1 ∧ p 1 ≤ 2*m}
def T := K ∩ {p : E | 6*m-1 ≤ p 0 + p 1}
def L := K ∩ {p : E | p 1 ≤ 0}
def mask := B ∪ T ∪ L

lemma closedB : IsCompact B := by
  apply pent.1.inter_right
  have h₀ : Continuous (fun p : E => p 0) := by fun_prop
  have h₁ : Continuous (fun p : E => p 1) := by fun_prop
  exact (isClosed_le h₀ continuous_const).inter
    ((isClosed_le continuous_const h₁).inter (isClosed_le h₁ continuous_const))

lemma closedT : IsCompact T := by
  apply pent.1.inter_right
  exact isClosed_le continuous_const (by fun_prop)

lemma closedL : IsCompact L := by
  apply pent.1.inter_right
  exact isClosed_le (by fun_prop) continuous_const

lemma compact_mask : IsCompact mask := (closedB.union closedT).union closedL

lemma rectangle_cap {S : Set E} {a b : ℝ} (o r s : E)
    (hd : det 0 r s = 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ p ∈ S, frame o r s p ∈ box a b) : volume.real S ≤ a*b := by
  have hv := measureReal_mono (μ:=volume) (image_subset_iff.mpr (show S ⊆ frame o r s ⁻¹' box a b
    from fun p hp => h p hp)) (box_finite _ _)
  rw [box_area ha hb,measureReal_def,frame_image_volume,ENNReal.toReal_mul,hd,
    abs_one,ENNReal.ofReal_one,ENNReal.toReal_one,one_mul] at hv
  exact hv

lemma areaB : volume.real B ≤ (4*m-31/32)*m := by
  apply rectangle_cap (V 0 (-m)) (V 1 0) (V 0 1) (by norm_num [V,det])
    (by norm_num [m]) (by norm_num [m])
  rintro p ⟨hp,hx,hy,hz⟩
  have h₀ := (edges hp).1
  norm_num [frame,V,box,PiLp.add_apply,PiLp.smul_apply]
  exact ⟨⟨h₀,hx⟩,by constructor <;> linarith⟩

lemma areaT : volume.real T ≤ 1*(2-6*m) := by
  apply rectangle_cap (V 0 (1-6*m)) (V 1 1) (V 0 1) (by norm_num [V,det])
    (by norm_num) (by norm_num [m])
  rintro p ⟨hp,h⟩
  change 6*m-1 ≤ p 0+p 1 at h
  obtain ⟨h₀,h₁,h₂,_⟩ := edges hp
  norm_num [frame,V,box,PiLp.add_apply,PiLp.smul_apply]
  refine ⟨⟨h₀,?_⟩,?_,?_⟩ <;> linarith

lemma areaL : volume.real L = 0 := by
  have hs : L ⊆ box 1 0 := by
    rintro p ⟨hp,h⟩
    obtain ⟨h₀,h₁,h₂,_⟩ := edges hp
    exact ⟨⟨h₀,by linarith⟩,h₁,h⟩
  have hh := measureReal_mono (μ:=volume) hs (box_finite _ _)
  rw [box_area (by norm_num) (by norm_num),mul_zero] at hh
  exact le_antisymm hh measureReal_nonneg

lemma mask_small : 4*volume.real mask < volume.real K := by
  have hu {U V : Set E} (h : IsCompact U) (k : IsCompact V) :
      volume.real (U ∪ V) ≤ volume.real U + volume.real V := by
    have he := measureReal_union_add_inter (μ:=volume) k.measurableSet h.measure_lt_top.ne
      k.measure_lt_top.ne
    linarith only [he,measureReal_nonneg (μ:=volume) (s:=U ∩ V)]
  have he := (hu (closedB.union closedT) closedL).trans (add_le_add (hu closedB closedT) le_rfl)
  have ha := areaB
  have hb := areaT
  rw [areaL] at he
  unfold mask
  rw [area]
  unfold m at ha hb
  linarith only [ha,hb,he]

def option (s : E) :=
  (s 0 + s 1 > 2) ∨ s 0 < 0 ∨ s 1 = 0 ∨ s 0+s 1=6*m ∨
  (s 0=4*m-31/32 ∧ (s 1=2*m ∨ s 1=4*m))

lemma all_options (p : Fin 2 → E) (hp : ∀ i, p i ∈ A) :
    option (sumFor K p) := by
  have h₀ := hp 0
  have h₁ := hp 1
  rw [sumFor,Fin.sum_univ_two]
  simp only [A,Finset.mem_insert,Finset.mem_singleton] at h₀ h₁
  rcases h₀ with h₀|h₀|h₀ <;> rcases h₁ with h₁|h₁|h₁ <;>
    rw [h₀,h₁,mean,← Nat.cast_smul_eq_nsmul ℝ] <;>
    norm_num [option,V,a,b,j,m,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply]

theorem hits : Hits K 2 A mask := by
  intro p hp x hx y hy he
  have h := all_options p hp
  rw [← he] at h
  unfold option at h
  simp only [PiLp.add_apply] at h
  obtain ⟨hx₀,hx₁,hx₂,hx₃⟩ := edges hx
  obtain ⟨hy₀,hy₁,hy₂,hy₃⟩ := edges hy
  have mark {z : E} (hz : z ∈ K) (h₀ : z 0 ≤ 4*m-31/32)
      (h₁ : m ≤ z 1) (h₂ : z 1 ≤ 2*m) : z ∈ mask :=
    Or.inl (Or.inl ⟨hz,h₀,h₁,h₂⟩)
  rcases h with h|h|h|h|⟨h,k|k⟩
  · linarith
  · linarith
  · exact Or.inl (Or.inr ⟨hx,show x 1 ≤ 0 by linarith⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨hx,show 6*m-1 ≤ x 0+x 1 by linarith⟩))
  · rcases le_total m (x 1) with hi|hi
    · exact Or.inl (mark hx (by linarith) hi (by linarith))
    exact Or.inr (mark hy (by linarith) (by linarith) (by linarith))
  have hm : 31/32 < 3*m := by norm_num [m]
  rcases le_total (x 1) (2*m) with hi|hi
  · exact Or.inl (mark hx (by linarith) (by linarith) hi)
  exact Or.inr (mark hy (by linarith) (by linarith) (by linarith))

theorem bounded (l : ℕ) (p : Fin l → Fin 2 → E) (w : Fin l → E → ℝ)
    (h : Routing K A p w) : 4*LocalAreas.weight K w < 2*volume.real K := by
  have hb := hit_bound pent h compact_mask.measurableSet hits compact_mask.measure_lt_top.ne
  linarith only [hb,mask_small]

theorem not_good_four : ¬ Good K 2 := by
  intro h
  obtain ⟨l,p,w,hw,h₁⟩ := h A contacts
  norm_num at h₁
  exact (bounded l p w hw).not_ge h₁

end PentMix.Table.Trim
