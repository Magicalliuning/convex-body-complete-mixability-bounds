import ExplicitFamily

/- Choose the largest of the five triangles having exactly one polygon
side. The two remaining vertices are outside different triangle sides. -/
noncomputable section
namespace PentMix.Table.Skip
open Local Normalize
variable {P : Set E} {o a b c d : E} {u v p q : ℝ}

def Largest (o a b c d : E) :=
  det o a c ≤ det o b c ∧ det o b d ≤ det o b c ∧
  det a b d ≤ det o b c ∧ det a c d ≤ det o b c

lemma largest (hp : IsPentagon P) :
    ∃ o a b c d, Cycle P o a b c d ∧ Largest o a b c d := by
  obtain ⟨o,a,b,c,d,h⟩ := exists_cycle hp
  classical
  let S := ({det o b c,det a c d,det o b d,det o a c,det a b d} : Finset ℝ)
  obtain ⟨m,hm,hu⟩ := Finset.exists_max_image S id (by simp [S])
  have h0 : det o b c ≤ m := hu _ (by simp [S,det])
  have h1 : det a c d ≤ m := hu _ (by simp [S,det])
  have h2 : det o b d ≤ m := hu _ (by simp [S,det])
  have h3 : det o a c ≤ m := hu _ (by simp [S,det])
  have h4 : det a b d ≤ m := hu _ (by simp [S,det])
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,_,h,h3,h2,h4,h1⟩
  · refine ⟨_,_,_,_,_,h.next,?_⟩
    rw [Largest,det_next o a c,det_next o b c,det_next o b d]
    exact ⟨h4,h3,h0,h2⟩
  · refine ⟨_,_,_,_,_,h.next.next,?_⟩
    rw [Largest,det_next o b c,det_next o b d,det_next a b d,det_next a c d,
      Five.rot o a c]
    exact ⟨h0,h4,h1,h3⟩
  · refine ⟨_,_,_,_,_,h.next.next.next,?_⟩
    rw [Largest,det_next a c d,Five.rot o a c,Five.rot o b c,Five.rot o b d,
      Five.rot a b d]
    exact ⟨h1,h0,h2,h4⟩
  · refine ⟨_,_,_,_,_,h.next.next.next.next,?_⟩
    rw [Largest,Five.rot o b d,Five.rot a b d,Five.rot a c d]
    exact ⟨h2,h1,h3,h0⟩

structure Shape (u v p q : ℝ) : Prop where
  u0 : 0 < u
  v0 : 0 < v
  p0 : 0 < p
  q0 : 0 < q
  u1 : u ≤ 1
  v1 : v ≤ 1
  corner : p*q < u*v
  first : p*(1+q)+v*(1-u) ≤ 1
  second : q*(1+p)+u*(1-v) ≤ 1

def model (u v p q : ℝ) : Verts := ![xy 0 0,xy u (-p),xy 1 0,xy 0 1,xy (-q) v]

lemma dxy (a b c d e f : ℝ) :
    det (xy a b) (xy c d) (xy e f) = (c-a)*(f-b)-(e-a)*(d-b) := rfl

lemma Shape.ccw (s : Shape u v p q) : positive (model u v p q) := by
  change CCW (xy 0 0) (xy u (-p)) (xy 1 0) (xy 0 1) (xy (-q) v)
  constructor <;> rw [dxy]
  · linarith only [s.p0]
  · linarith only [s.u0]
  · linarith only [s.corner]
  · norm_num
  · linarith only [s.v0]
  · linarith only [s.q0]
  · linarith only [s.p0,s.u1]
  · linarith only [s.p0,mul_pos s.p0 s.q0,mul_nonneg s.v0.le (sub_nonneg.mpr s.u1)]
  · linarith only [s.q0,mul_pos s.p0 s.q0,mul_nonneg s.u0.le (sub_nonneg.mpr s.v1)]
  · linarith only [s.q0,s.v1]

lemma Shape.swap (s : Shape u v p q) : Shape v u q p :=
  ⟨s.v0,s.u0,s.q0,s.p0,s.v1,s.u1,by simpa only [mul_comm] using s.corner,s.second,s.first⟩

lemma Shape.ceilings (s : Shape u v p q) :
    p*(1+q) ≤ 1 ∧ q*(1+p) ≤ 1 ∧ p < 1 ∧ q < 1 := by
  have ha := mul_nonneg s.v0.le (sub_nonneg.mpr s.u1)
  have hb := mul_nonneg s.u0.le (sub_nonneg.mpr s.v1)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [s.first,s.second,ha,hb,mul_pos s.p0 s.q0]

lemma Shape.deficit (s : Shape u v p q) (hp : q ≤ p) :
    p-q+4*v*(1-u) ≤ 5-(1+p+q)^2 ∧
    u*(1-v) ≤ 5-(1+p+q)^2 := by
  have ht : 0 ≤ (p-q)*(1-(p-q)) :=
    mul_nonneg (sub_nonneg.mpr hp) (by linarith only [s.ceilings.2.2.1,s.q0])
  have he : p-q+4*v*(1-u) ≤ 5-(1+p+q)^2 := by
    linarith only [s.first,ht]
  have hl := mul_nonneg s.v0.le (sub_nonneg.mpr s.u1)
  exact ⟨he,by linarith only [s.second,ht,he,hl]⟩

theorem Shape.area_bound (s : Shape u v p q) :
    |p-q| ≤ 5-(1+p+q)^2 := by
  rcases le_total q p with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [(s.deficit h).1,mul_nonneg s.v0.le (sub_nonneg.mpr s.u1)]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [(s.swap.deficit h).1,mul_nonneg s.u0.le (sub_nonneg.mpr s.v1)]

theorem Shape.equality (s : Shape u v p q) :
    (1+p+q)^2 = 5 ↔ u=1 ∧ v=1 ∧ p=q ∧ p^2+p=1 := by
  constructor
  · intro he
    have ht := s.area_bound
    rw [he,sub_self,abs_nonpos_iff] at ht
    have hp := sub_eq_zero.mp ht
    have h := s.deficit hp.ge
    have h1 := s.swap.deficit hp.le
    refine ⟨?_,?_,hp,?_⟩
    · by_contra hn
      linarith only [he,h.1,hp,mul_pos s.v0 (sub_pos.mpr (lt_of_le_of_ne s.u1 hn))]
    · by_contra hn
      linarith only [he,h1.1,hp,mul_pos s.u0 (sub_pos.mpr (lt_of_le_of_ne s.v1 hn))]
    rw [← hp] at he
    linarith
  rintro ⟨rfl,rfl,rfl,h⟩
  linarith only [h]

end PentMix.Table.Skip
