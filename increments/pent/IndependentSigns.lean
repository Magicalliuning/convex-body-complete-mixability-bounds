import TripleChart

/-! Independent half-line parameters for the two sign chambers. The
endpoints of closed half-lines are included, including ties. -/
noncomputable section
namespace PentMix.Table.Signs

variable {p q u v k t w b a x y r : ℝ}

def between (a x : ℝ) := a/(1+x)

lemma between_ok (ha : 0 < a) (hx : 0 ≤ x) :
    0 < between a x ∧ between a x ≤ a := by
  have he : 0 < 1+x := by linarith
  exact ⟨div_pos ha he,(div_le_iff₀ he).mpr (by nlinarith)⟩

lemma between_lt (ha : 0 < a) (hx : 0 < x) : between a x < a :=
  (div_lt_iff₀ (by positivity : 0 < 1+x)).mpr (by nlinarith)

lemma between_onto (hr : 0 < r) (ha : r ≤ a) : ∃ x : ℝ, 0 ≤ x ∧ between a x = r := by
  have hp := hr.trans_le ha
  refine ⟨a/r - 1,sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by simpa)),?_⟩
  rw [between,show 1+(a/r-1)=a/r by ring,div_eq_iff (div_pos hp hr).ne']
  field_simp

lemma between_onto_open (hr : 0 < r) (ha : r < a) :
    ∃ x : ℝ, 0 < x ∧ between a x = r := by
  obtain ⟨x,hx,he⟩ := between_onto hr ha.le
  refine ⟨x,hx.lt_of_ne ?_,he⟩
  intro h
  subst x
  simp [between] at he
  exact ha.ne he.symm

lemma span_pos (hk : k ≤ 1) (ht : 0 < t) : 1 < spanD k t := by
  unfold spanD
  linarith only [mul_pos ht (by linarith : 0 < 1+t-k)]

lemma isolated_inputs (hk : 0 < k) (hk1 : k ≤ 1) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 ≤ y) :
    let p := between (t/spanD k t) x
    RangeI k t p (between (top k t p) y) := by
  intro p
  have h₁ := span_pos hk1 ht
  have hd := zero_lt_one.trans h₁
  have hp : 0 < p := (between_ok (div_pos ht hd) hx.le).1
  have hpd : p*spanD k t < t := (lt_div_iff₀ hd).mp (between_lt (div_pos ht hd) hx)
  have hpt : p < t := by nlinarith
  have hv := between_ok (div_pos (sub_pos.mpr hpd) (sub_pos.mpr hpt)) hy
  exact ⟨hk,hk1,ht,hp,hpd,hv.1,hv.2⟩

def bottom (p q : ℝ) := max 0 (p/q-1-q)

lemma line_bound (hp : 0 < p) (ht : 0 < t) :
    0 < secondCap p q t ↔ bottom p q < p/t := by
  rw [bottom,max_lt_iff]
  unfold secondCap
  constructor
  · intro h
    exact ⟨div_pos hp ht,by linarith⟩
  rintro ⟨_,hh⟩
  linarith

lemma triple_inputs (hq : 0 < q) (hd : q ≤ p) (hx : 0 < x) (hy : 0 < y) :
    let t := p / (x + bottom p q)
    RangeT p q t (between (cap p q t) y) := by
  intro t
  have hp := hq.trans_le hd
  have hh : 0 < x + bottom p q := add_pos_of_pos_of_nonneg hx (le_max_left _ _)
  have ht : 0 < t := div_pos hp hh
  have ht' : p/t = x+bottom p q := by
    unfold t
    field_simp
  have hb := (line_bound (q:=q) hp ht).mpr (by rw [ht'];linarith)
  have hc : 0 < cap p q t := lt_min (by unfold firstCap;positivity) hb
  exact ⟨hq,hd,ht,(between_ok hc hy.le).1,between_lt hc hy⟩

def IndependentI (n : ℕ) : Prop :=
  ∀ a t x y : ℝ, 0 ≤ a → 0 < t → 0 < x → 0 ≤ y →
    let k := between 1 a
    let p := between (t/spanD k t) x
    let w := between (top k t p) y
    Published (Skip.core (p*k/t) (w+p*t) p (p*k)) n

def IndependentT (n : ℕ) : Prop :=
  ∀ q a x y : ℝ, 0 < q → 0 ≤ a → 0 < x → 0 < y →
    let p := q+a
    let t := p/(x+bottom p q)
    let b := between (cap p q t) y
    Published (Skip.core (1+p-t*b) (1+q-b) p q) n

theorem first_iff (n : ℕ) : FirstFamily n ↔ IndependentI n := by
  constructor
  · intro H a t x y ha ht hx hy
    have hk := between_ok (a:=1) zero_lt_one ha
    exact H _ _ _ _ (isolated_inputs hk.1 hk.2 ht hx hy)
  intro H k t p w h
  obtain ⟨a,ha,he⟩ := between_onto h.k0 h.k1
  have hd := zero_lt_one.trans (span_pos h.k1 h.t0)
  obtain ⟨x,hx,hf⟩ := between_onto_open h.p0 ((lt_div_iff₀ hd).mpr h.pd)
  obtain ⟨y,hy,hg⟩ := between_onto h.w0 h.w1
  have hu := H a t x y ha h.t0 hx hy
  dsimp only at hu
  rwa [he,hf,hg] at hu

theorem second_iff (n : ℕ) : SecondFamily n ↔ IndependentT n := by
  constructor
  · intro H q a x y hq ha hx hy
    exact H _ _ _ _ (triple_inputs hq (show q ≤ q+a by linarith) hx hy)
  intro H p q t b h
  have hp := h.q0.trans_le h.qp
  have h₀ : 0 < secondCap p q t := h.b0.trans (h.b1.trans_le (min_le_right _ _))
  let x := p/t-bottom p q
  have hx : 0 < x := sub_pos.mpr ((line_bound hp h.t0).mp h₀)
  have ht : p/(x+bottom p q) = t := by
    have he := h.t0
    unfold x
    rw [sub_add_cancel]
    field_simp
  obtain ⟨y,hy,hb⟩ := between_onto_open h.b0 h.b1
  have hu := H q (p-q) x y h.q0 (sub_nonneg.mpr h.qp) hx hy
  dsimp only at hu
  rwa [show q+(p-q)=p by ring,ht,hb] at hu

theorem independent (n : ℕ) :
    (∀ P, IsPentagon P → Published P n) ↔ IndependentI n ∧ IndependentT n := by
  rw [covers_iff,two_families,first_iff,second_iff]

theorem all_independent :
    AllPentagons ↔
      (IndependentI 3 ∧ IndependentT 3) ∧ (IndependentI 4 ∧ IndependentT 4) ∧
      (IndependentI 5 ∧ IndependentT 5) := by
  rw [short_cases]
  simp only [first_iff,second_iff]

end PentMix.Table.Signs
