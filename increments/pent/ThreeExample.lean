import FourExample
/- An exact certificate consisting of thirteen three-column tables.
Its sole nontrivial edge subdivision is at v on the segment from a to w. -/
noncomputable section
namespace PentMix.Table.Five.Sample
open Set

def u := V (-3/5) (3/5)
def v := V (2/5) (8/5)
def w := V (7/5) (3/5)

lemma inside {p q r z : E} (hp : p ∈ K) (hq : q ∈ K) (hr : r ∈ K)
    (h : 0 < det p q r) (hv : 0 ≤ det q r z ∧ 0 ≤ det r p z ∧ 0 ≤ det p q z) : z ∈ K := by
  obtain ⟨t,ht,he⟩ := (cell_pos h).mpr hv
  exact he ▸ pt_mem ordered.isPentagon.2.1 hp hq hr ht

lemma anchors : u ∈ K ∧ v ∈ K ∧ w ∈ K := by
  have h := ordered.cycle
  refine ⟨inside h.mem h.next.mem h.next.next.mem h.abc ?_,
    inside h.mem h.next.next.mem h.next.next.next.mem h.acd ?_,
    inside h.mem h.next.next.mem h.next.next.next.mem h.acd ?_⟩
  all_goals norm_num [det,a,b,c,d,u,v,w]

lemma col {i j l : E} (hi : i ∈ K) (hj : j ∈ K) (hl : l ∈ K)
    (ht : i+j+l=3 • centroid K) : ![i,j,l] ∈ Dual.slice 3 K (3 • centroid K) := by
  constructor
  · intro z
    fin_cases z <;> first | exact hi | exact hj | exact hl
  rw [Fin.sum_univ_three]
  exact ht

lemma subdivide {F : E → E → ℝ} (hf : PathLaw F) : F a w = F a v + F v w := by
  apply hf.2
  refine ⟨5/7,2/7,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  fin_cases i <;> norm_num [a,v,w,PiLp.add_apply,PiLp.smul_apply]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem three : Mix K 3 := by
  apply ordered.cycle.mix_of_edgeTest (s:=3 • centroid K) ordered.isPentagon
  intro F hf h
  have ha := ordered.cycle.mem
  have hb := ordered.cycle.next.mem
  have hc := ordered.cycle.next.next.mem
  have hd := ordered.cycle.next.next.next.mem
  have hx := ordered.cycle.next.next.next.next.mem
  obtain ⟨hu,hv,hw⟩ := anchors
  have C025 := col ha hc hu (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [a,c,u,PiLp.add_apply,PiLp.smul_apply])
  have C163 := col hb hv hd (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [b,v,d,PiLp.add_apply,PiLp.smul_apply])
  have C631 := col hv hd hb (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [v,d,b,PiLp.add_apply,PiLp.smul_apply])
  have C136 := col hb hd hv (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [b,d,v,PiLp.add_apply,PiLp.smul_apply])
  have C361 := col hd hv hb (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [d,v,b,PiLp.add_apply,PiLp.smul_apply])
  have C613 := col hv hb hd (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [v,b,d,PiLp.add_apply,PiLp.smul_apply])
  have C741 := col hw hx hb (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [w,x,b,PiLp.add_apply,PiLp.smul_apply])
  have C714 := col hw hb hx (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [w,b,x,PiLp.add_apply,PiLp.smul_apply])
  have C316 := col hd hb hv (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [d,b,v,PiLp.add_apply,PiLp.smul_apply])
  have C471 := col hx hw hb (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [x,w,b,PiLp.add_apply,PiLp.smul_apply])
  have C174 := col hb hw hx (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [b,w,x,PiLp.add_apply,PiLp.smul_apply])
  have d016 : det a b v = (50:ℝ)/25 := by norm_num [det,a,b,v]
  have d263 : det c v d = (-120:ℝ)/25 := by norm_num [det,c,v,d]
  have d531 : det u d b = (-15:ℝ)/25 := by norm_num [det,u,d,b]
  have d013 : det a b d = (275:ℝ)/25 := by norm_num [det,a,b,d]
  have d236 : det c d v = (120:ℝ)/25 := by norm_num [det,c,d,v]
  have d561 : det u v b = (95:ℝ)/25 := by norm_num [det,u,v,b]
  have d231 : det c d b = (75:ℝ)/25 := by norm_num [det,c,d,b]
  have d563 : det u v d = (-105:ℝ)/25 := by norm_num [det,u,v,d]
  have d036 : det a d v = (-10:ℝ)/25 := by norm_num [det,a,d,v]
  have d261 : det c v b = (170:ℝ)/25 := by norm_num [det,c,v,b]
  have d513 : det u b d = (15:ℝ)/25 := by norm_num [det,u,b,d]
  have d017 : det a b w = (175:ℝ)/25 := by norm_num [det,a,b,w]
  have d264 : det c v x = (-70:ℝ)/25 := by norm_num [det,c,v,x]
  have d534 : det u d x = (75:ℝ)/25 := by norm_num [det,u,d,x]
  have d037 : det a d w = (-35:ℝ)/25 := by norm_num [det,a,d,w]
  have d214 : det c b x = (-150:ℝ)/25 := by norm_num [det,c,b,x]
  have d034 : det a d x = (25:ℝ)/25 := by norm_num [det,a,d,x]
  have d217 : det c b w = (-95:ℝ)/25 := by norm_num [det,c,b,w]
  have d234 : det c d x = (75:ℝ)/25 := by norm_num [det,c,d,x]
  have d014 : det a b x = (150:ℝ)/25 := by norm_num [det,a,b,x]
  have d237 : det c d w = (45:ℝ)/25 := by norm_num [det,c,d,w]
  have d564 : det u v x = (-55:ℝ)/25 := by norm_num [det,u,v,x]
  have d031 : det a d b = (-275:ℝ)/25 := by norm_num [det,a,d,b]
  have d267 : det c v w = (-50:ℝ)/25 := by norm_num [det,c,v,w]
  have d514 : det u b x = (-60:ℝ)/25 := by norm_num [det,u,b,x]
  have d064 : det a v x = (10:ℝ)/25 := by norm_num [det,a,v,x]
  have q0 := h _ _ _ C025 C163 C631 (by
    intro j
    fin_cases j
    · change det a b v ≠ 0
      rw [d016]; norm_num
    · change det c v d ≠ 0
      rw [d263]; norm_num
    · change det u d b ≠ 0
      rw [d531]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q0
  change 0 ≤ ratio F a b v + ratio F c v d + ratio F u d b at q0
  unfold ratio at q0
  rw [d016,d263,d531,hf.1 a v,hf.1 d v,hf.1 c d,hf.1 d u,hf.1 b d] at q0
  have q1 := h _ _ _ C025 C136 C361 (by
    intro j
    fin_cases j
    · change det a b d ≠ 0
      rw [d013]; norm_num
    · change det c d v ≠ 0
      rw [d236]; norm_num
    · change det u v b ≠ 0
      rw [d561]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q1
  change 0 ≤ ratio F a b d + ratio F c d v + ratio F u v b at q1
  unfold ratio at q1
  rw [d013,d236,d561,hf.1 a d,hf.1 c v,hf.1 b v] at q1
  have q2 := h _ _ _ C025 C136 C613 (by
    intro j
    fin_cases j
    · change det a b v ≠ 0
      rw [d016]; norm_num
    · change det c d b ≠ 0
      rw [d231]; norm_num
    · change det u v d ≠ 0
      rw [d563]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q2
  change 0 ≤ ratio F a b v + ratio F c d b + ratio F u v d at q2
  unfold ratio at q2
  rw [d016,d231,d563,hf.1 a v,hf.1 b d,hf.1 d v] at q2
  have q3 := h _ _ _ C025 C361 C613 (by
    intro j
    fin_cases j
    · change det a d v ≠ 0
      rw [d036]; norm_num
    · change det c v b ≠ 0
      rw [d261]; norm_num
    · change det u b d ≠ 0
      rw [d513]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q3
  change 0 ≤ ratio F a d v + ratio F c v b + ratio F u b d at q3
  unfold ratio at q3
  rw [d036,d261,d513,hf.1 a v,hf.1 b v,hf.1 b u] at q3
  have q4 := h _ _ _ C025 C163 C741 (by
    intro j
    fin_cases j
    · change det a b w ≠ 0
      rw [d017]; norm_num
    · change det c v x ≠ 0
      rw [d264]; norm_num
    · change det u d b ≠ 0
      rw [d531]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q4
  change 0 ≤ ratio F a b w + ratio F c v x + ratio F u d b at q4
  unfold ratio at q4
  rw [d017,d264,d531,hf.1 a w,hf.1 x v,hf.1 c x,hf.1 d u,hf.1 b d] at q4
  have q5 := h _ _ _ C025 C163 C714 (by
    intro j
    fin_cases j
    · change det a b w ≠ 0
      rw [d017]; norm_num
    · change det c v b ≠ 0
      rw [d261]; norm_num
    · change det u d x ≠ 0
      rw [d534]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q5
  change 0 ≤ ratio F a b w + ratio F c v b + ratio F u d x at q5
  unfold ratio at q5
  rw [d017,d261,d534,hf.1 a w,hf.1 b v,hf.1 d u] at q5
  have q6 := h _ _ _ C025 C316 C741 (by
    intro j
    fin_cases j
    · change det a d w ≠ 0
      rw [d037]; norm_num
    · change det c b x ≠ 0
      rw [d214]; norm_num
    · change det u v b ≠ 0
      rw [d561]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q6
  change 0 ≤ ratio F a d w + ratio F c b x + ratio F u v b at q6
  unfold ratio at q6
  rw [d037,d214,d561,hf.1 a w,hf.1 b c,hf.1 c x,hf.1 b v] at q6
  have q7 := h _ _ _ C025 C316 C471 (by
    intro j
    fin_cases j
    · change det a d x ≠ 0
      rw [d034]; norm_num
    · change det c b w ≠ 0
      rw [d217]; norm_num
    · change det u v b ≠ 0
      rw [d561]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q7
  change 0 ≤ ratio F a d x + ratio F c b w + ratio F u v b at q7
  unfold ratio at q7
  rw [d034,d217,d561,hf.1 a x,hf.1 b c,hf.1 c w,hf.1 b v] at q7
  have q8 := h _ _ _ C025 C136 C741 (by
    intro j
    fin_cases j
    · change det a b w ≠ 0
      rw [d017]; norm_num
    · change det c d x ≠ 0
      rw [d234]; norm_num
    · change det u v b ≠ 0
      rw [d561]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q8
  change 0 ≤ ratio F a b w + ratio F c d x + ratio F u v b at q8
  unfold ratio at q8
  rw [d017,d234,d561,hf.1 a w,hf.1 c x,hf.1 b v] at q8
  have q9 := h _ _ _ C025 C136 C471 (by
    intro j
    fin_cases j
    · change det a b x ≠ 0
      rw [d014]; norm_num
    · change det c d w ≠ 0
      rw [d237]; norm_num
    · change det u v b ≠ 0
      rw [d561]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q9
  change 0 ≤ ratio F a b x + ratio F c d w + ratio F u v b at q9
  unfold ratio at q9
  rw [d014,d237,d561,hf.1 a x,hf.1 c w,hf.1 b v] at q9
  have q10 := h _ _ _ C025 C136 C714 (by
    intro j
    fin_cases j
    · change det a b w ≠ 0
      rw [d017]; norm_num
    · change det c d b ≠ 0
      rw [d231]; norm_num
    · change det u v x ≠ 0
      rw [d564]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q10
  change 0 ≤ ratio F a b w + ratio F c d b + ratio F u v x at q10
  unfold ratio at q10
  rw [d017,d231,d564,hf.1 a w,hf.1 b d,hf.1 x v] at q10
  have q11 := h _ _ _ C025 C361 C174 (by
    intro j
    fin_cases j
    · change det a d b ≠ 0
      rw [d031]; norm_num
    · change det c v w ≠ 0
      rw [d267]; norm_num
    · change det u b x ≠ 0
      rw [d514]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q11
  change 0 ≤ ratio F a d b + ratio F c v w + ratio F u b x at q11
  unfold ratio at q11
  rw [d031,d267,d514,hf.1 b d,hf.1 a b,hf.1 c w,hf.1 b u] at q11
  have q12 := h _ _ _ C025 C613 C471 (by
    intro j
    fin_cases j
    · change det a v x ≠ 0
      rw [d064]; norm_num
    · change det c b w ≠ 0
      rw [d217]; norm_num
    · change det u d b ≠ 0
      rw [d531]; norm_num
    )
  rw [cost,Fin.sum_univ_three] at q12
  change 0 ≤ ratio F a v x + ratio F c b w + ratio F u d b at q12
  unfold ratio at q12
  rw [d064,d217,d531,hf.1 x v,hf.1 a x,hf.1 b c,hf.1 c w,hf.1 d u,hf.1 b d] at q12
  unfold boundary
  rw [hf.1 a x]
  linear_combination
    (410763/7487530)*q0 +
    (713217/1497506)*q1 +
    (4872966/3743765)*q2 +
    (629794/3743765)*q3 +
    (122157/7487530)*q4 +
    (1117939/1497506)*q5 +
    (472885/1497506)*q6 +
    (518660/748753)*q7 +
    (262619/1497506)*q8 +
    (607995/1497506)*q9 +
    (1925704/3743765)*q10 +
    (27022/748753)*q11 +
    (717707/7487530)*q12 +
    (13511/748753)*(subdivide hf)

theorem every (n : ℕ) (hn : 3 ≤ n) : Published K n :=
  only_three.mpr ((published_iff result.1 3).mpr three) n hn

end PentMix.Table.Five.Sample
