import SkipClosed

/- Simultaneous inward variation gives strict inequalities even at
multiple ties for the largest triangle. The smaller ear moves faster. -/
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Skip
open Local
variable {u v p q t : ℝ}

def strict : Set Par :=
  {z | 0 < z.1} ∩ {z | z.1 < 1} ∩ {z | 0 < z.2.1} ∩ {z | z.2.1 < 1} ∩
  {z | 0 < z.2.2.2} ∩ {z | z.2.2.2 < z.2.2.1} ∩
  {z | z.2.2.1*z.2.2.2 < z.1*z.2.1} ∩
  {z | z.2.2.1*(1+z.2.2.2)+z.2.1*(1-z.1) < 1} ∩
  {z | z.2.2.2*(1+z.2.2.1)+z.1*(1-z.2.1) < 1}

lemma isOpen_strict : IsOpen strict := by
  unfold strict
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt <;> fun_prop

lemma strict_info {z : Par} (h : z ∈ strict) :
    Valid z ∧ z.2.2.2 < z.2.2.1 ∧ z.1 < 1 ∧ z.2.1 < 1 := by
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩
  exact ⟨⟨ha,hc,he.trans hf,he,hb.le,hd.le,hg,hh.le,hi.le⟩,hf,hb,hd⟩

lemma Shape.shrink (s : Shape u v p q) (ht : 0 < t) (hl : t < 1) :
    (t*p)*(1+t*q)+(t*v)*(1-t*u) < 1 := by
  have h₀ : u*v ≤ 1 := mul_le_one₀ s.u1 s.v0.le s.v1
  have h₁ : u*v-p*q ≤ 1 := by linarith only [h₀,mul_pos s.p0 s.q0]
  have hr := mul_le_mul_of_nonneg_left h₁ (mul_pos ht (sub_pos.mpr hl)).le
  linarith only [hr,mul_le_mul_of_nonneg_left s.first ht.le,sq_pos_of_pos (sub_pos.mpr hl)]

def approach (z : Par) (t : ℝ) : Par := (t*z.1,t*z.2.1,t*z.2.2.1,t*(t*z.2.2.2))

lemma enters (s : Shape u v p q) (hs : q ≤ p) (ht : 0 < t) (hl : t < 1) :
    approach (u,v,p,q) t ∈ strict := by
  have hu := mul_lt_of_lt_one_left s.u0 hl
  have hv := mul_lt_of_lt_one_left s.v0 hl
  have he := mul_lt_of_lt_one_left (mul_pos ht s.q0) hl
  have hq := mul_le_mul_of_nonneg_left hs ht.le
  refine ⟨⟨⟨⟨⟨⟨⟨⟨mul_pos ht s.u0,hu.trans_le s.u1⟩,mul_pos ht s.v0⟩,
    hv.trans_le s.v1⟩,mul_pos ht (mul_pos ht s.q0)⟩,he.trans_le hq⟩,?_⟩,?_⟩,?_⟩
  · change t*p*(t*(t*q)) < t*u*(t*v)
    linarith only [mul_lt_mul_of_pos_left s.corner (mul_pos ht ht),
      mul_lt_mul_of_pos_left he (mul_pos ht s.p0)]
  · change t*p*(1+t*(t*q))+t*v*(1-t*u)<1
    linarith only [s.shrink ht hl,mul_lt_mul_of_pos_left he (mul_pos ht s.p0)]
  change t*(t*q)*(1+t*p)+t*u*(1-t*v)<1
  linarith only [s.swap.shrink ht hl,mul_lt_mul_of_pos_right he (add_pos zero_lt_one (mul_pos ht s.p0))]

lemma dense_strict (s : Shape u v p q) (hs : q ≤ p) : (u,v,p,q) ∈ closure strict := by
  rw [mem_closure_iff]
  intro U ho hx
  have ht : Continuous (approach (u,v,p,q)) := by unfold approach; fun_prop
  have hu : (1:ℝ) ∈ approach (u,v,p,q) ⁻¹' U := by simpa [approach]
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (ho.preimage ht) 1 hu
  obtain ⟨r,hr,hmin⟩ := exists_between (lt_min hδ zero_lt_one)
  have h1 := (lt_min_iff.mp hmin).1
  have h2 := (lt_min_iff.mp hmin).2
  have hmem : 1-r ∈ Metric.ball (1:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hr]
    exact h1
  exact ⟨_,hsub hmem,enters s hs (sub_pos.mpr h2) (sub_lt_self _ hr)⟩

def bad (n : ℕ) : Set Par := strict ∩ (feasible n)ᶜ

lemma open_bad (n : ℕ) : IsOpen (bad n) := isOpen_strict.inter (closed_feasible n).isOpen_compl

lemma genuine {n : ℕ} [NeZero n] {z : Par} (h : z ∈ bad n) :
    IsPentagon (body z) ∧ ¬ Published (body z) n := by
  have hz := (strict_info h.1).1
  exact ⟨isPentagon hz,fun H => h.2 ((mix_iff hz).mp ((published_iff (isPentagon hz) n).mp H))⟩

theorem open_failure : ¬ AllPentagons ↔ ∃ n : ℕ, 3 ≤ n ∧ n ≤ 5 ∧ (bad n).Nonempty := by
  constructor
  · intro h
    rw [all_iff,Claim] at h
    push Not at h
    obtain ⟨P,hp,n,hn,hf⟩ := h
    obtain ⟨m,hm,hM,hb⟩ := (bad_count P hp).mp ⟨n,hn,fun H => hf ((published_iff hp n).mp H)⟩
    have _ : NeZero m := ⟨by omega⟩
    obtain ⟨u,v,p,q,hs,hr,o,x,y,hd,he⟩ := normalized hp
    have hm' : (u,v,p,q) ∉ feasible m := by
      intro hz
      exact hb (transfer hp ((mix_iff (q:=(u,v,p,q)) hs).mpr hz) hd he)
    obtain ⟨z,ha,hc⟩ := mem_closure_iff.mp (dense_strict hs hr)
      _ (closed_feasible m).isOpen_compl hm'
    exact ⟨m,hm,hM,z,hc,ha⟩
  rintro ⟨n,hn,_,z,hz⟩ ht
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨hp,hf⟩ := genuine hz
  exact hf ((published_iff hp n).mpr (all_iff.mp ht _ hp _ hn))

end PentMix.Table.Skip
