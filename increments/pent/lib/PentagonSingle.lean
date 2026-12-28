import PentagonPair

/-! A single exterior triangle can use a movable second apex on a
frame segment. The inverse cost is at least the surviving segment fraction. -/
noncomputable section
namespace PentMix.Table.Level
open Twin Set

variable {P : Set E} {a b c d s x y z w : E} {h : C(E,ℝ)} {l : Plane} {H J t v : ℝ}

lemma blend_rev (a b : E) (t : ℝ) : blend a b (1-t) = blend b a t := by
  rw [blend,blend,sub_sub_cancel,add_comm]

lemma blend_zero (a b : E) : blend a b 0 = b := by simp [blend]
lemma blend_full (a b : E) : blend a b 1 = a := by simp [blend]

lemma SumSeg.comp (hf : a+b+c+d=s) (hp : SumSeg a b c d x) : SumSeg a b c d (s-x) := by
  obtain ⟨r,hr,u,hu,he⟩ := hp
  refine ⟨1-r,⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩,1-u,
    ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩,?_⟩
  rw [← hf,← he,blend_rev,blend_rev]
  ext i
  simp only [blend,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma Reach.comp (hf : a+b+c+d=s) (hp : Reach a b c d x) : Reach a b c d (s-x) := by
  rcases hp with h₀|h₀|h₀
  · exact .inl (h₀.comp (by rw [← hf]; abel))
  · exact .inr (.inl (h₀.comp hf))
  · exact .inr (.inr (h₀.comp (by rw [← hf]; abel)))

lemma Fits.paired (u : Fits P s a b c d h l H) (hx : x ∈ P) (hy : y ∈ P)
    (hr : Reach a b c d (x+y)) :
    loss h l H a b x+loss h l H c d y ≤ H :=
  u.pair hx hy (hr.comp u.total)

lemma Fits.single (u : Fits P s a b c d h l H) (hx : x ∈ P) (ht : t ∈ Icc (0:ℝ) 1)
    (hr : Reach a b c d (x + blend a c t)) :
    t * loss h l H a b x ≤ H := by
  have hz := blend_mem u.pent.2.1 u.va u.vc ht
  have h₁ := u.paired hx hz hr
  have r := u.mid.right.mid
  have h₂ := r.paired hz r.vb (.inl ⟨t,ht,1,⟨by norm_num,le_rfl⟩,by rw [blend_full]⟩)
  rw [r.turn.turn.right.zero₃] at h₂
  have h₃ := r.split ht
  linarith only [mul_le_mul_of_nonneg_left h₁ ht.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht.2),h₃]

def OptionAt (a b c d x : E) (t : ℝ) : Prop :=
  t ∈ Icc (0:ℝ) 1 ∧
    (Reach a b c d (x+blend a c t) ∨ Reach b a c d (x+blend b c t) ∨
     Reach a b d c (x+blend a d t) ∨ Reach b a d c (x+blend b d t))

lemma Fits.bound (u : Fits P s a b c d h l H) (hx : x ∈ P) (ho : OptionAt a b c d x t) :
    t * loss h l H a b x ≤ H := by
  obtain ⟨ht,hr|hr|hr|hr⟩ := ho
  · exact u.single hx ht hr
  · rw [flip]; exact u.left.single hx ht hr
  · exact u.right.single hx ht hr
  · rw [flip]; exact u.left.right.single hx ht hr

end PentMix.Table.Level
