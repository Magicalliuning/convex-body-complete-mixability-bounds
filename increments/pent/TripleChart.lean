import IsolatedChart

/-! With three consecutive safe diagonals, the remaining two positive
denominators determine an interval starting at zero. The upper end is
the smaller of two explicit rational functions. -/
noncomputable section
namespace PentMix.Table.Signs

variable {p q u v t b : ℝ}

def firstCap (p q t : ℝ) := (1+p+q)/(1+p+(1+q)*t)
def secondCap (p q t : ℝ) := p/t + 1+q - p/q
def cap (p q t : ℝ) := min (firstCap p q t) (secondCap p q t)

structure RangeT (p q t b : ℝ) : Prop where
  q0 : 0 < q
  qp : q ≤ p
  t0 : 0 < t
  b0 : 0 < b
  b1 : b < cap p q t

lemma middle_formula (p q t b : ℝ) :
    middle (1+p-t*b) (1+q-b) p q = (1+p+q) - b*(1+p+(1+q)*t) := by
  unfold middle z
  ring

lemma right_formula (p q t b : ℝ) (hq : 0 < q) (ht : 0 < t) :
    right (1+p-t*b) (1+q-b) p q = q*t*b*(secondCap p q t-b) := by
  unfold right z secondCap
  field_simp
  ring

lemma caps_iff (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) (hb : 0 < b) :
    b < cap p q t ↔
      0 < right (1+p-t*b) (1+q-b) p q ∧ 0 < middle (1+p-t*b) (1+q-b) p q := by
  rw [cap,lt_min_iff,firstCap,lt_div_iff₀ (by positivity),middle_formula,
    right_formula _ _ _ _ hq ht,mul_pos_iff_of_pos_left (by positivity),sub_pos,sub_pos]
  exact and_comm

theorem triple_to_range (h : Strict u v p q) (hd : q ≤ p)
    (ha : 0 < right u v p q) (hm : 0 < middle u v p q) :
    ∃ t b, RangeT p q t b ∧ u = 1+p-t*b ∧ v = 1+q-b := by
  let b := 1+q-v
  let t := (1+p-u)/b
  have hb : 0 < b := sub_pos.mpr h.v1
  have ht : 0 < t := div_pos (sub_pos.mpr h.u1) hb
  have hu : u = 1+p-t*b := by rw [show t*b = 1+p-u from div_mul_cancel₀ _ hb.ne'];ring
  have hv : v = 1+q-b := by unfold b;ring
  refine ⟨t,b,⟨h.q0,hd,ht,hb,(caps_iff h.p0 h.q0 ht hb).mpr ?_⟩,hu,hv⟩
  rw [← hu,← hv]
  exact ⟨ha,hm⟩

theorem range_to_triple (h : RangeT p q t b) :
    Domain (1+p-t*b) (1+q-b) p q ∧ 0 < right (1+p-t*b) (1+q-b) p q ∧
      0 < middle (1+p-t*b) (1+q-b) p q := by
  have hp := h.q0.trans_le h.qp
  have hq := h.q0
  have hb := h.b0
  have ht := h.t0
  obtain ⟨hr,hm⟩ := (caps_iff hp hq ht hb).mp h.b1
  have hsp := hm
  rw [middle_formula,sub_pos] at hsp
  have htb := mul_pos ht hb
  have hu : 0 < 1+p-t*b := by
    have hh := mul_pos (show 0 < 1+p by positivity) hb
    have hi := mul_pos hp hq
    by_contra! he
    have hv := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+q by positivity) he
    linarith only [hsp,hh,hi,hv]
  have hv : 0 < 1+q-b := by
    have hh := mul_pos (show 0 < 1+q by positivity) htb
    have hi := mul_pos hp hq
    by_contra! he
    have hf := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+p by positivity) he
    linarith only [hsp,hh,hi,hf]
  have hz : 0 < z (1+p-t*b) (1+q-b) p q := by
    unfold middle at hm
    linarith only [hm,mul_pos htb hb]
  exact ⟨⟨⟨hu,hv,hp,hq,sub_lt_self _ htb,sub_lt_self _ hb,hz⟩,h.qp,.inr ⟨hr,hm⟩⟩,hr,hm⟩

def FirstFamily (n : ℕ) :=
  ∀ k t p w, RangeI k t p w → Published (Skip.core (p*k/t) (w+p*t) p (p*k)) n

def SecondFamily (n : ℕ) :=
  ∀ p q t b, RangeT p q t b → Published (Skip.core (1+p-t*b) (1+q-b) p q) n

theorem two_families (n : ℕ) : Covers n ↔ FirstFamily n ∧ SecondFamily n := by
  constructor
  · intro h
    exact ⟨fun _ _ _ _ hk => h _ _ _ _ (range_to_isolated hk).1,
      fun _ _ _ _ hk => h _ _ _ _ (range_to_triple hk).1⟩
  rintro ⟨hi,ht⟩ u v p q hd
  rcases hd.shape with ha|⟨ha,hm⟩
  · obtain ⟨k,t,w,hk,hu,hv,hq⟩ := isolated_to_range hd.toStrict hd.dir ha
    rw [hu,hv,hq]
    exact hi _ _ _ _ hk
  obtain ⟨t,b,hk,hu,hv⟩ := triple_to_range hd.toStrict hd.dir ha hm
  rw [hu,hv]
  exact ht _ _ _ _ hk

theorem short_cases :
    AllPentagons ↔
      (FirstFamily 3 ∧ SecondFamily 3) ∧
      (FirstFamily 4 ∧ SecondFamily 4) ∧
      (FirstFamily 5 ∧ SecondFamily 5) := by
  rw [all_iff,two_families,two_families,two_families]

end PentMix.Table.Signs
