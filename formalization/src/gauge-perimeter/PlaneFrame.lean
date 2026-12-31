import PlaneSection

noncomputable section
open MeasureTheory Set
namespace GaugePlane

def frameMap (a b c : Form) : V →ₗ[ℝ] V := (b-a).prod (c-a)

def factor (L : V →ₗ[ℝ] V) : ℝ :=
  cross (L (1,0)) (L (0,1))

theorem cross_linear (L : V →ₗ[ℝ] V) (x y : V) :
    cross (L x) (L y) = factor L * cross x y := by
  have hs (w : V) : L w = w.1 • L (1,0) + w.2 • L (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  rw [hs x,hs y]
  simp only [factor,cross,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem frame_inj {L : V →ₗ[ℝ] V} (h : 0 < factor L) : Function.Injective L := by
  intro x y he
  have e (w : V) : cross x w = cross y w := by
    apply mul_left_cancel₀ h.ne'
    rw [← cross_linear,← cross_linear,he]
  exact Prod.ext (by simpa [cross] using e (0,1)) (by simpa [cross] using e (1,0))

theorem oriented_pos {t u v : ℝ} (ht : 0 < t) (ht' : t < 2)
    (hu : u < 0) (hu' : -2 < u) (hv : v < 0) (hv' : -2 < v) :
    0 < u*(t-2-v)-v*t := by
  have ha := mul_pos (mul_pos ht (neg_pos.mpr hv)) (show 0 < 2+u by linarith)
  have hb := mul_pos (mul_pos (show 0 < 2-t by linarith) (neg_pos.mpr hu))
    (show 0 < 2+v by linarith)
  linarith only [ha,hb]

variable {p : V → ℝ} {P : Polygon p} {a b c : P.Face} {x y z : V} {t : ℝ}

structure SectionData (P : Polygon p) (a : P.Face) (x : V) (t : ℝ) : Prop where
  peak : P.Peak a x
  inside : p x + p (-x) < 2
  pos : 0 < t
  lt : t < 2

theorem SectionData.diff (h : SectionData P a x t) (d : P.Face) (hd : d ≠ a) :
    -2 < d.val x - a.val x ∧ d.val x - a.val x < 0 := by
  have hl := P.below d (-x)
  rw [map_neg] at hl
  rw [h.peak.1]
  exact ⟨by linarith only [h.inside,hl], sub_neg.mpr (h.peak.2 d hd)⟩

theorem Fit.perimeter (h : Fit p a.val x t y z) (ha : a.val x = p x) :
    p x + p y + p z = 2 := by
  rw [← gap_sum ha h.sum,h.left,h.right]
  ring

theorem Fit.not_same (h : Fit p a.val x t y z) (hd : SectionData P a x t)
    (hb : b.val y = p y) (hc : c.val z = p z) : b ≠ a ∧ c ≠ a := by
  constructor
  · rintro rfl
    have he := h.left
    rw [gap,hb,sub_self] at he
    exact hd.pos.ne he
  · rintro rfl
    have he := h.right
    rw [gap,hc,sub_self] at he
    linarith only [hd.lt,he]

theorem Fit.coords (h : Fit p a.val x t y z) (hb : b.val y = p y) (hc : c.val z = p z) :
    frameMap a.val b.val c.val y = (t,t-2-(c.val x - a.val x)) := by
  have hs := congrArg (c.val - a.val) h.sum
  rw [map_add,map_add,map_zero] at hs
  simp only [LinearMap.sub_apply,hc] at hs
  have hl := h.left
  have hr := h.right
  unfold gap at hl hr
  apply Prod.ext
  · exact (show b.val y - a.val y = t by rw [hb]; exact hl)
  · change c.val y - a.val y = t-2-(c.val x - a.val x)
    linarith only [hr,hs]

theorem Fit.frame_pos (h : Fit p a.val x t y z) (hd : SectionData P a x t)
    (hb : b.val y = p y) (hc : c.val z = p z) :
    0 < factor (frameMap a.val b.val c.val) := by
  obtain ⟨hba,hca⟩ := h.not_same hd hb hc
  have hu := hd.diff b hba
  have hv := hd.diff c hca
  apply pos_of_mul_pos_left _ h.orient.le
  rw [← cross_linear,h.coords hb hc]
  exact oriented_pos hd.pos hd.lt hu.2 hu.1 hv.2 hv.1

theorem Fit.comparison (h : Fit p a.val x t y z) (hd : SectionData P a x t)
    (hb : b.val y = p y) (hc : c.val z = p z)
    {y' z' : V} (h' : Fit p a.val x t y' z') :
    cross x y' ≤ cross x y ∧ (cross x y' = cross x y → y' = y) := by
  obtain ⟨hba,hca⟩ := h.not_same hd hb hc
  have hu := (hd.diff b hba).2
  have hv := (hd.diff c hca).2
  let L := frameMap a.val b.val c.val
  have hf : 0 < factor L := h.frame_pos hd hb hc
  have hu' : (L y').1 ≤ (L y).1 := by
    change b.val y' - a.val y' ≤ b.val y - a.val y
    have h₁ := h.left
    have h₂ := h'.left
    unfold gap at h₁ h₂
    linarith only [P.below b y',hb,h₁,h₂]
  have hv' : (L y).2 ≤ (L y').2 := by
    change c.val y - a.val y ≤ c.val y' - a.val y'
    have h₁ := h.right
    have h₂ := h'.right
    unfold gap at h₁ h₂
    have hs := congrArg (c.val-a.val) h.sum
    have hs' := congrArg (c.val-a.val) h'.sum
    simp only [map_add,map_zero,LinearMap.sub_apply] at hs hs'
    linarith only [P.below c z',hc,h₁,h₂,hs,hs']
  have hx : (L x).1 < 0 := hu
  have hx' : (L x).2 < 0 := hv
  have h₁ := mul_le_mul_of_nonpos_left hu' hx'.le
  have h₂ := mul_le_mul_of_nonpos_left hv' hx.le
  constructor
  · apply le_of_mul_le_mul_left _ hf
    rw [← cross_linear,← cross_linear]
    exact sub_le_sub h₂ h₁
  · intro he
    have eq : cross (L x) (L y') = cross (L x) (L y) := by
      rw [cross_linear,cross_linear,he]
    unfold cross at eq
    apply frame_inj hf
    apply Prod.ext
    · apply mul_left_cancel₀ hx'.ne
      linarith only [eq,h₁,h₂]
    · apply mul_left_cancel₀ hx.ne
      linarith only [eq,h₁,h₂]

theorem Fit.unique (h : Fit p a.val x t y z) (hd : SectionData P a x t)
    {y' z' : V} (h' : Fit p a.val x t y' z') : y' = y ∧ z' = z := by
  obtain ⟨b,hb⟩ := P.hit y
  obtain ⟨c,hc⟩ := P.hit z
  obtain ⟨b',hb'⟩ := P.hit y'
  obtain ⟨c',hc'⟩ := P.hit z'
  have h₁ := h.comparison hd hb hc h'
  have h₂ := h'.comparison hd hb' hc' h
  have hy := h₁.2 (le_antisymm h₁.1 h₂.1)
  subst y'
  exact ⟨rfl,add_left_cancel (h'.sum.trans h.sum.symm)⟩

end GaugePlane
