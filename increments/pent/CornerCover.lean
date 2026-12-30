import SkewFiveGlobal
import SkewOutChart

/-! The entire residual three-copy corner is covered by the open unit
square. Open rectangles can be glued across either type of seam using
closedness of the feasible set. No determinant is divided out on a seam. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner
open Skew SkewOut

def uCoord (s : ℝ) := 1 / max 1 (1+s)
def vCoord (s r : ℝ) := (1-r) / max 1 ((2+s)*(1-r)+r)
def shapeAt (s r : ℝ) := bevelSkip (uCoord s) (vCoord s r)

def Checked (s r : ℝ) : Prop := shapeAt s r ∈ Skip.feasible 3

def Patch (l h a b : ℝ) : Prop :=
  ∀ s ∈ Ioo l h, ∀ r ∈ Ioo a b, Checked s r

lemma cont_at_shape : Continuous (fun z : ℝ × ℝ => shapeAt z.1 z.2) := by
  have h₁ : ∀ z : ℝ × ℝ, max 1 (1+z.1) ≠ 0 :=
    fun _ => ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  have h₂ : ∀ z : ℝ × ℝ, max (1:ℝ) ((2+z.1)*(1-z.2)+z.2) ≠ 0 :=
    fun _ => ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  unfold shapeAt uCoord vCoord bevelSkip
  fun_prop (disch := first | apply h₁ | apply h₂)

variable {s r a b l h t : ℝ}

lemma coords (hs : 0 < s) (hr : r ∈ Ioo (0:ℝ) 1) :
    uCoord s = 1 / (1+s) ∧ vCoord s r = 1 / (2+s+r/(1-r)) := by
  have hd : 1 ≤ (2+s)*(1-r)+r := by
    nlinarith only [mul_nonneg (by linarith : (0:ℝ) ≤ 1+s) (sub_nonneg.mpr hr.2.le)]
  have hu : 0 < 1-r := sub_pos.mpr hr.2
  have hv : 0 < (2+s)*(1-r)+r := zero_lt_one.trans_le hd
  rw [uCoord,vCoord,max_eq_right (show 1 ≤ 1+s by linarith),max_eq_right hd]
  refine ⟨rfl,?_⟩
  have hw := hr.1
  field_simp

lemma inputs (hs : 0 < s) (hr : r ∈ Ioo (0:ℝ) 1) :
    uCoord s ∈ Ioo (0:ℝ) 1 ∧ vCoord s r ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hu,hv⟩ := coords hs hr
  have ht := div_pos hr.1 (sub_pos.mpr hr.2)
  rw [hu,hv]
  refine ⟨⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩,
    ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩⟩ <;> linarith

theorem checked_iff (hs : 0 < s) (hr : r ∈ Ioo (0:ℝ) 1) :
    Checked s r ↔ Published (beveled 1 (uCoord s) (vCoord s r)) 3 := by
  obtain ⟨h₁,h₂⟩ := inputs hs hr
  exact (bevel_criterion h₁.1 h₁.2 h₂.1 h₂.2).symm

theorem Patch.glue_s (hl : l < t) (ha : Patch l t a b) (hb : Patch t h a b) : Patch l h a b := by
  intro s hs r hr
  rcases lt_trichotomy s t with h₁|rfl|h₂
  · exact ha s ⟨hs.1,h₁⟩ r hr
  · have hc : Continuous (fun x : ℝ => shapeAt x r) :=
      cont_at_shape.comp (continuous_id.prodMk continuous_const)
    have hh : Ioo l s ⊆ (fun x : ℝ => shapeAt x r) ⁻¹' Skip.feasible 3 :=
      fun x hx => ha x hx r hr
    have hm : s ∈ closure (Ioo l s) := by rw [closure_Ioo hl.ne]; exact ⟨hl.le,le_rfl⟩
    exact closure_minimal hh ((Skip.closed_feasible 3).preimage hc) hm
  exact hb s ⟨h₂,hs.2⟩ r hr

theorem Patch.glue_r (hl : a < t) (ha : Patch l h a t) (hb : Patch l h t b) : Patch l h a b := by
  intro s hs r hr
  rcases lt_trichotomy r t with h₁|rfl|h₂
  · exact ha s hs r ⟨hr.1,h₁⟩
  · have hc : Continuous (fun x : ℝ => shapeAt s x) :=
      cont_at_shape.comp (continuous_const.prodMk continuous_id)
    have hh : Ioo a r ⊆ (fun x : ℝ => shapeAt s x) ⁻¹' Skip.feasible 3 :=
      fun x hx => ha s hs x hx
    have hm : r ∈ closure (Ioo a r) := by rw [closure_Ioo hl.ne];exact ⟨hl.le,le_rfl⟩
    exact closure_minimal hh ((Skip.closed_feasible 3).preimage hc) hm
  exact hb s hs r ⟨h₂,hr.2⟩

def axis (l h x : ℝ) := (l+h*x)/(1+x)

lemma axis_surjective (hs : s ∈ Ioo l h) : ∃ x : ℝ, 0 < x ∧ axis l h x = s := by
  let x := (s-l)/(h-s)
  have hpos : 0 < x := div_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)
  refine ⟨x,hpos,?_⟩
  rw [axis,div_eq_iff (by positivity)]
  unfold x
  field_simp [(sub_pos.mpr hs.2).ne']
  ring

lemma axis_mem (hl : l < h) {x : ℝ} (hx : 0 < x) : axis l h x ∈ Ioo l h := by
  rw [axis]
  have hd : 0 < 1+x := by positivity
  exact ⟨(lt_div_iff₀ hd).mpr (by nlinarith), (div_lt_iff₀ hd).mpr (by linarith)⟩

theorem patch_of_quadrant
    (hpos : 0 ≤ l) (hr : 0 ≤ a) (hb : b ≤ 1)
    (ht : ∀ x y : ℝ, 0 < x → 0 < y →
      Published (beveled 1 (uCoord (axis l h x)) (vCoord (axis l h x) (axis a b y))) 3) :
    Patch l h a b := by
  intro s hs t hq
  obtain ⟨x,hx,he⟩ := axis_surjective hs
  obtain ⟨y,hy,hf⟩ := axis_surjective hq
  apply (checked_iff (lt_of_le_of_lt hpos hs.1) ⟨lt_of_le_of_lt hr hq.1,hq.2.trans_le hb⟩).mpr
  rw [← he,← hf]
  exact ht x y hx hy

theorem whole (h : Patch 0 1 0 1) : SkewFiveGlobal.Corner := by
  intro u v hu hu1 hv hout
  obtain ⟨s,t,hs,ht,rfl,rfl⟩ := st_inv (by linarith : 0 < u) hu1 hv hout
  have hs1 : s < 1 := by
    have hx := (lt_div_iff₀ (show 0 < 1+s by positivity)).mp hu
    linarith
  let r := t/(1+t)
  have hr : r ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos ht (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
  have he : r/(1-r) = t := by
    rw [div_eq_iff (sub_pos.mpr hr.2).ne']
    unfold r
    field_simp
    ring
  have hz := (checked_iff hs hr).mp (h s ⟨hs,hs1⟩ r hr)
  rw [(coords hs hr).1,(coords hs hr).2,he] at hz
  exact hz

theorem all_pairs (h : Patch 0 1 0 1) {P : Set E} (hp : IsPentagon P)
    {a b c d e : E} (hc : Cycle P a b c d e) (he : Skew.Pairs a b c d e) :
    ∀ n : ℕ, 3 ≤ n → Published P n :=
  SkewFiveGlobal.corner_iff.mpr (whole h) P hp a b c d e hc he

end PentMix.Table.Param.Corner
