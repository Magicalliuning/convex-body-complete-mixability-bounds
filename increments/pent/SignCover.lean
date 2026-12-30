import DiagonalSigns

/-! Translate the three oriented tests into a four-scalar cover. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Signs
open Normalize Diagonal

variable {P : Set E} {o a b c d : E} {u v p q : ℝ}

structure Units (o a b c d : E) (T u v p q : ℝ) : Prop where
  base : T = det o b c
  u : T*u = det o a c
  v : T*v = det o b d
  p : T*p = det o a b
  q : T*q = det o c d

variable {T : ℝ}

lemma factors (h : Cycle P o a b c d) (w : Units o a b c d T u v p q) :
    T*z u v p q = det o a d ∧
    T*(1+p-u) = det a b c ∧ T*(1+q-v) = det b c d ∧
    T*(q+u-z u v p q) = det a c d ∧ T*(p+v-z u v p q) = det a b d := by
  have ht : 0 < T := w.base.symm ▸ h.acd
  have he : T*z u v p q = det o a d := by
    apply mul_left_cancel₀ ht.ne'
    calc
      _ = (T*u)*(T*v)-(T*p)*(T*q) := by unfold z;ring
      _ = _ := by
        rw [w.u,w.v,w.p,w.q,w.base]
        linarith only [Diagonal.plucker o a b c d]
  refine ⟨he,?_,?_,?_,?_⟩
  · linarith only [w.p,w.u,w.base,Diagonal.split o a b c]
  · linarith only [w.q,w.v,w.base,Diagonal.split o b c d]
  · linarith only [w.q,w.u,he,Diagonal.split o a c d]
  · linarith only [w.p,w.v,he,Diagonal.split o a b d]

lemma units_strict (h : Cycle P o a b c d) (w : Units o a b c d T u v p q) : Strict u v p q := by
  have ht : 0 < T := w.base.symm ▸ h.acd
  obtain ⟨hz,h₁,h₂,_,_⟩ := factors h w
  have lift (x a : ℝ) (he : T*x = a) (hh : 0 < a) : 0 < x :=
    pos_of_mul_pos_right (he.symm ▸ hh) ht.le
  exact ⟨lift _ _ w.u h.abd,lift _ _ w.v h.ace,lift _ _ w.p h.abc,lift _ _ w.q h.ade,
    sub_pos.mp (lift _ _ h₁ h.bcd),sub_pos.mp (lift _ _ h₂ h.cde),lift _ _ hz h.abe⟩

lemma tests (h : Cycle P o a b c d) (w : Units o a b c d T u v p q) :
    (safe o a b c d ↔ 0 < left u v p q) ∧
    (safe c d o a b ↔ 0 < right u v p q) ∧
    (safe d o a b c ↔ 0 < middle u v p q) := by
  have ht : 0 < T := w.base.symm ▸ h.acd
  have hh := mul_pos ht ht
  obtain ⟨hz,h₁,h₂,h₃,h₄⟩ := factors h w
  refine ⟨?_,?_,?_⟩
  · have hx : T*T*left u v p q = det o a b*det a c d - det o c d*det b c d := by
      rw [← w.p,← h₃,← w.q,← h₂]
      unfold left
      ring
    rw [← mul_pos_iff_of_pos_left hh,hx,sub_pos]
    rfl
  · have hx : T*T*right u v p q = det o c d*det a b d - det o a b*det a b c := by
      rw [← w.q,← h₄,← w.p,← h₁]
      unfold right
      ring
    rw [← mul_pos_iff_of_pos_left hh,hx,sub_pos,safe,← det_next c a b,det_next o c d,
      ← det_next d a b,mul_comm (det a b c)]
  · have hx : T*T*middle u v p q = det o a d*T - det a b c*det b c d := by
      rw [← hz,← h₁,← h₂]
      unfold middle
      ring
    rw [← mul_pos_iff_of_pos_left hh,hx,sub_pos,w.base,safe,← det_next d b c,
      ← det_next d o a,mul_comm (det b c d)]

theorem normalize (hp : IsPentagon P) :
    ∃ u v p q : ℝ, Domain u v p q ∧
      ∃ o r s, det 0 r s ≠ 0 ∧ frame o r s '' Skip.core u v p q = P := by
  obtain ⟨o,a,b,c,d,h,hs⟩ := rotate hp
  let T := det o b c
  have ht : 0 < T := h.acd
  let u := det o a c/T
  let v := det o b d/T
  let p := det o a b/T
  let q := det o c d/T
  have hw : Units o a b c d T u v p q :=
    ⟨rfl,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne',
      mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne'⟩
  obtain ⟨h₁,h₂,h₃⟩ := tests h hw
  have hv := units_strict h hw
  have hk : Pattern u v p q := by
    rcases hs with hi|hi
    · exact .inl ⟨le_of_not_gt (mt h₁.mpr hi.1),le_of_not_gt (mt h₂.mpr hi.2.1)⟩
    exact .inr ⟨h₁.mp hi.1,h₂.mp hi.2.1,h₃.mp hi.2.2⟩
  have he : frame o (b-o) (c-o) '' Skip.core u v p q = P := Skip.recover hp h
  have hd : det 0 (b-o) (c-o) ≠ 0 := by simpa [det] using h.acd.ne'
  rcases le_total q p with hc|hc
  · exact ⟨u,v,p,q,domain hv hc hk,o,b-o,c-o,hd,he⟩
  exact ⟨v,u,q,p,domain hv.mirror hc (mirror hk),o,c-o,b-o,
    by rw [det_last_swap,neg_ne_zero];exact hd,(Skip.swap_image _ _ _).trans he⟩

def Covers (n : ℕ) := ∀ u v p q, Domain u v p q → Published (Skip.core u v p q) n

theorem covers_iff (n : ℕ) :
    (∀ P, IsPentagon P → Published P n) ↔ Covers n := by
  constructor
  · exact fun h _ _ _ _ hq => h _ hq.toStrict.pent
  intro H P hp
  obtain ⟨u,v,p,q,h,o,r,s,hd,he⟩ := normalize hp
  exact (published_iff hp n).mpr
    (Skip.transfer hp ((published_iff h.toStrict.pent n).mp (H _ _ _ _ h)) hd he)

theorem all_iff : AllPentagons ↔ Covers 3 ∧ Covers 4 ∧ Covers 5 := by
  rw [three_counts,← covers_iff,← covers_iff,← covers_iff]
  constructor
  · intro h
    exact ⟨fun P hp => (published_iff hp _).mpr (h P hp).1,
      fun P hp => (published_iff hp _).mpr (h P hp).2.1,
      fun P hp => (published_iff hp _).mpr (h P hp).2.2⟩
  rintro ⟨h₃,h₄,h₅⟩ P hp
  exact ⟨(published_iff hp _).mp (h₃ P hp),(published_iff hp _).mp (h₄ P hp),
    (published_iff hp _).mp (h₅ P hp)⟩

end PentMix.Table.Signs
