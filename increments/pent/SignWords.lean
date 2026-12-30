import SignCover
import ThreeColumns

/-! Recover a deterministic third column on the chamber with an
isolated vertex. The formula uses different limits according to whether
the neighboring ear areas agree. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Signs
open Normalize Diagonal

variable {u v p q : ℝ} {P : Set E}

def total (p q : ℝ) := 1+p+q
def parallel (u v p q : ℝ) := (1-u)*(1-v)-p*q
def firstFrac (u v p q : ℝ) :=
  if p = q then p/total p q else -left u v p q / (total p q * parallel u v p q)
def lastFrac (u v p q : ℝ) :=
  if p = q then q/total p q else -right u v p q / (total p q * parallel u v p q)

def target (u v p q : ℝ) :=
  xy ((1+p+p*u-q^2)/total p q) ((1+q+q*v-p^2)/total p q)

lemma Strict.total_pos (h : Strict u v p q) : 0 < total p q := by
  unfold total
  linarith only [h.p0,h.q0]

lemma Strict.cycle (h : Strict u v p q) :
    Cycle (Skip.core u v p q) (xy 0 0) (xy u (-p)) (xy 1 0) (xy 0 1) (xy (-q) v) :=
  CCW.cycle h.ordered

lemma Strict.sum (h : Strict u v p q) : (3:ℕ) • centroid (Skip.core u v p q) = target u v p q := by
  have ht := h.total_pos
  have he : twice (xy 0 0) (xy u (-p)) (xy 1 0) (xy 0 1) (xy (-q) v) = total p q := by
    simp only [twice,Skip.dxy,total]; ring
  ext i
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  simp only [PiLp.smul_apply,smul_eq_mul,Nat.cast_ofNat]
  apply mul_left_cancel₀ ht.ne'
  rw [← he,h.cycle.mean h.pent,he]
  fin_cases i
  · change _ = total p q * ((1+p+p*u-q^2)/total p q)
    rw [mul_div_cancel₀ _ ht.ne']
    simp [det,xy]
    ring
  · change _ = total p q * ((1+q+q*v-p^2)/total p q)
    rw [mul_div_cancel₀ _ ht.ne']
    simp [det,xy]
    ring

lemma factors0 (u v p q : ℝ) :
    left u v p q = (p-q)*(1+q-v)-p*parallel u v p q ∧
    right u v p q = -(p-q)*(1+p-u)-q*parallel u v p q := by
  unfold left right z parallel
  constructor <;> ring

lemma strictly_transverse (h : Domain u v p q) (ha : left u v p q ≤ 0) (hne : p ≠ q) :
    0 < parallel u v p q ∧ (p-q)*(1+p-u) < parallel u v p q := by
  have hd := h.dir.lt_of_ne (Ne.symm hne)
  have hu := sub_pos.mpr h.u1
  have hv := sub_pos.mpr h.v1
  have hb : (p-q)*(1+q-v) ≤ p*parallel u v p q := by
    rw [(factors0 u v p q).1] at ha
    exact sub_nonpos.mp ha
  have hf := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (sub_pos.mpr hd) hv) hb) h.p0.le
  have hi : p*(1+p-u) < 1+q-v := by
    apply lt_of_mul_lt_mul_left _ h.q0.le
    have h₁ : 0 < p*u*(1+q-v) := mul_pos (mul_pos h.p0 h.u0) hv
    unfold left z at ha
    linarith only [ha,h₁]
  refine ⟨hf,?_⟩
  apply lt_of_mul_lt_mul_left _ h.p0.le
  linarith only [hb,mul_lt_mul_of_pos_left hi (sub_pos.mpr hd)]

lemma fractions (h : Domain u v p q) (ha : left u v p q ≤ 0) :
    firstFrac u v p q ∈ Icc (0:ℝ) 1 ∧ lastFrac u v p q ∈ Icc (0:ℝ) 1 := by
  have ht := h.toStrict.total_pos
  have h₀ : p < total p q := by unfold total;linarith only [h.q0]
  have h₁ : q < total p q := by unfold total;linarith only [h.p0]
  rw [firstFrac,lastFrac]
  split_ifs with he
  · exact ⟨⟨(div_pos h.p0 ht).le,(div_le_one ht).mpr h₀.le⟩,
      ⟨(div_pos h.q0 ht).le,(div_le_one ht).mpr h₁.le⟩⟩
  obtain ⟨hf,hb⟩ := strictly_transverse h ha he
  have hm := mul_pos ht hf
  have hh := (h.toStrict.comp h.dir).trans ha
  refine ⟨⟨div_nonneg (neg_nonneg.mpr ha) hm.le,(div_le_one hm).mpr ?_⟩,
    ⟨div_nonneg (neg_nonneg.mpr hh) hm.le,(div_le_one hm).mpr ?_⟩⟩
  · rw [(factors0 u v p q).1]
    linarith only [mul_nonneg (sub_nonneg.mpr h.dir) (sub_nonneg.mpr h.v1.le),
      mul_lt_mul_of_pos_right h₀ hf]
  · rw [(factors0 u v p q).2]
    unfold total
    linarith only [hb,mul_pos h.p0 hf]

def rightPoint (u v p q : ℝ) :=
  blend (xy u (-p)) (xy 1 0) (firstFrac u v p q)
def leftPoint (u v p q : ℝ) :=
  blend (xy (-q) v) (xy 0 1) (lastFrac u v p q)

lemma third_word_sum (h : Domain u v p q) (ha : left u v p q ≤ 0) :
    xy 0 0 + rightPoint u v p q + leftPoint u v p q =
      (3:ℕ) • centroid (Skip.core u v p q) := by
  rw [h.toStrict.sum]
  have ht := h.toStrict.total_pos
  by_cases he : p=q
  · subst q
    ext i
    fin_cases i <;>
      simp [rightPoint,leftPoint,firstFrac,lastFrac,target,blend,PiLp.smul_apply,xy]
    all_goals field_simp
    all_goals unfold total
    all_goals ring
  have hf := (strictly_transverse h ha he).1
  ext i
  fin_cases i <;>
    simp [rightPoint,leftPoint,firstFrac,lastFrac,target,blend,PiLp.smul_apply,xy,he]
  all_goals field_simp
  all_goals unfold left right total parallel z
  all_goals ring

end PentMix.Table.Signs
