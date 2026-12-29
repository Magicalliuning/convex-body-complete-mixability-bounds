import TrimShape

/- Thirteen four-row tables. All coefficients, incidence equations,
signs and nondegeneracy assertions are checked in Lean. -/
noncomputable section
open Set
namespace PentMix.Table.Trim

lemma col {i j k l : E} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K) (hl : l ∈ K)
    (ht : i+j+k+l=4 • centroid K) : ![i,j,k,l] ∈ Dual.slice 4 K (4 • centroid K) := by
  constructor
  · intro z
    fin_cases z <;> first | exact hi | exact hj | exact hk | exact hl
  rw [Fin.sum_univ_four]
  exact ht

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 8192 in
theorem four : Published K 4 := by
  apply (published_iff pent 4).mpr
  apply ordered.cycle.mix_of_edgeTest (s:=4 • centroid K) pent
  intro F hf h
  have ha := ordered.cycle.mem
  have hb := ordered.cycle.next.mem
  have hc := ordered.cycle.next.next.mem
  have hd := ordered.cycle.next.next.next.mem
  have he := ordered.cycle.next.next.next.next.mem
  obtain ⟨hu,hv⟩ := extra
  have C0135 := col ha hb hd hu (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [a,b,d,u,V,PiLp.add_apply,PiLp.smul_apply])
  have C1350 := col hb hd hu ha (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [b,d,u,a,V,PiLp.add_apply,PiLp.smul_apply])
  have C1503 := col hb hu ha hd (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [b,u,a,d,V,PiLp.add_apply,PiLp.smul_apply])
  have C2064 := col hc ha hv he (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [c,a,v,e,V,PiLp.add_apply,PiLp.smul_apply])
  have C2460 := col hc he hv ha (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [c,e,v,a,V,PiLp.add_apply,PiLp.smul_apply])
  have C2604 := col hc hv ha he (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [c,v,a,e,V,PiLp.add_apply,PiLp.smul_apply])
  have C2640 := col hc hv he ha (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [c,v,e,a,V,PiLp.add_apply,PiLp.smul_apply])
  have C3510 := col hd hu hb ha (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [d,u,b,a,V,PiLp.add_apply,PiLp.smul_apply])
  have C4062 := col he ha hv hc (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [e,a,v,c,V,PiLp.add_apply,PiLp.smul_apply])
  have C4206 := col he hc ha hv (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [e,c,a,v,V,PiLp.add_apply,PiLp.smul_apply])
  have C4602 := col he hv ha hc (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [e,v,a,c,V,PiLp.add_apply,PiLp.smul_apply])
  have C4620 := col he hv hc ha (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [e,v,c,a,V,PiLp.add_apply,PiLp.smul_apply])
  have C6024 := col hv ha hc he (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [v,a,c,e,V,PiLp.add_apply,PiLp.smul_apply])
  have C6042 := col hv ha he hc (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [v,a,e,c,V,PiLp.add_apply,PiLp.smul_apply])
  have C6204 := col hv hc ha he (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [v,c,a,e,V,PiLp.add_apply,PiLp.smul_apply])
  have C6402 := col hv he ha hc (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [v,e,a,c,V,PiLp.add_apply,PiLp.smul_apply])
  have C6420 := col hv he hc ha (by
    rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [v,e,c,a,V,PiLp.add_apply,PiLp.smul_apply])
  have d012 : det a b c = (31:ℝ)/1024 := by norm_num [det,a,b,c,V]
  have d014 : det a b e = (961:ℝ)/1024 := by norm_num [det,a,b,e,V]
  have d016 : det a b v = (84165:ℝ)/261632 := by norm_num [det,a,b,v,V]
  have d024 : det a c e = (961:ℝ)/1024 := by norm_num [det,a,c,e,V]
  have d026 : det a c v = (162389:ℝ)/523264 := by norm_num [det,a,c,v,V]
  have d034 : det a d e = (31:ℝ)/1024 := by norm_num [det,a,d,e,V]
  have d046 : det a e v = (-184171:ℝ)/523264 := by norm_num [det,a,e,v,V]
  have d104 : det b a e = (-961:ℝ)/1024 := by norm_num [det,b,a,e,V]
  have d106 : det b a v = (-84165:ℝ)/261632 := by norm_num [det,b,a,v,V]
  have d130 : det b d a = (961:ℝ)/1024 := by norm_num [det,b,d,a,V]
  have d132 : det b d c = (-15:ℝ)/512 := by norm_num [det,b,d,c,V]
  have d134 : det b d e = (31:ℝ)/1024 := by norm_num [det,b,d,e,V]
  have d136 : det b d v = (1125:ℝ)/4088 := by norm_num [det,b,d,v,V]
  have d150 : det b u a = (184171:ℝ)/523264 := by norm_num [det,b,u,a,V]
  have d152 : det b u c = (-10411:ℝ)/523264 := by norm_num [det,b,u,c,V]
  have d154 : det b u e = (-69285:ℝ)/261632 := by norm_num [det,b,u,e,V]
  have d160 : det b v a = (84165:ℝ)/261632 := by norm_num [det,b,v,a,V]
  have d162 : det b v c = (-2475:ℝ)/130816 := by norm_num [det,b,v,c,V]
  have d164 : det b v e = (-69285:ℝ)/261632 := by norm_num [det,b,v,e,V]
  have d302 : det d a c = (15:ℝ)/16 := by norm_num [det,d,a,c,V]
  have d304 : det d a e = (-31:ℝ)/1024 := by norm_num [det,d,a,e,V]
  have d306 : det d a v = (178741:ℝ)/523264 := by norm_num [det,d,a,v,V]
  have d310 : det d b a = (-961:ℝ)/1024 := by norm_num [det,d,b,a,V]
  have d320 : det d c a = (-15:ℝ)/16 := by norm_num [det,d,c,a,V]
  have d342 : det d e c = (15:ℝ)/512 := by norm_num [det,d,e,c,V]
  have d350 : det d u a = (-162389:ℝ)/523264 := by norm_num [det,d,u,a,V]
  have d356 : det d u v = (4981:ℝ)/523264 := by norm_num [det,d,u,v,V]
  have d360 : det d v a = (-178741:ℝ)/523264 := by norm_num [det,d,v,a,V]
  have d362 : det d v c = (74715:ℝ)/261632 := by norm_num [det,d,v,c,V]
  have d502 : det u a c = (178741:ℝ)/523264 := by norm_num [det,u,a,c,V]
  have d504 : det u a e = (-84165:ℝ)/261632 := by norm_num [det,u,a,e,V]
  have d506 : det u a v = (11371:ℝ)/523264 := by norm_num [det,u,a,v,V]
  have d530 : det u d a = (162389:ℝ)/523264 := by norm_num [det,u,d,a,V]
  have d532 : det u d c = (-74715:ℝ)/261632 := by norm_num [det,u,d,c,V]
  have d540 : det u e a = (84165:ℝ)/261632 := by norm_num [det,u,e,a,V]
  have d542 : det u e c = (-1125:ℝ)/4088 := by norm_num [det,u,e,c,V]
  have q0 := h _ _ _ C0135 C1503 C2460 (by
    intro j
    fin_cases j
    · change det a b c ≠ 0
      rw [d012]; norm_num
    · change det b u e ≠ 0
      rw [d154]; norm_num
    · change det d a v ≠ 0
      rw [d306]; norm_num
    · change det u d a ≠ 0
      rw [d530]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q0
  change 0 ≤ ratio F a b c + ratio F b u e + ratio F d a v + ratio F u d a at q0
  unfold ratio at q0
  rw [d012,d154,d306,d530,hf.1 a c,hf.1 a d,hf.1 b e,hf.1 d u,hf.1 d v,hf.1 e u] at q0
  have q1 := h _ _ _ C0135 C1503 C4062 (by
    intro j
    fin_cases j
    · change det a b e ≠ 0
      rw [d014]; norm_num
    · change det b u a ≠ 0
      rw [d150]; norm_num
    · change det d a v ≠ 0
      rw [d306]; norm_num
    · change det u d c ≠ 0
      rw [d532]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q1
  change 0 ≤ ratio F a b e + ratio F b u a + ratio F d a v + ratio F u d c at q1
  unfold ratio at q1
  rw [d014,d150,d306,d532,hf.1 a d,hf.1 a e,hf.1 a u,hf.1 c d,hf.1 d u,hf.1 d v] at q1
  have q2 := h _ _ _ C0135 C3510 C4206 (by
    intro j
    fin_cases j
    · change det a d e ≠ 0
      rw [d034]; norm_num
    · change det b u c ≠ 0
      rw [d152]; norm_num
    · change det d b a ≠ 0
      rw [d310]; norm_num
    · change det u a v ≠ 0
      rw [d506]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q2
  change 0 ≤ ratio F a d e + ratio F b u c + ratio F d b a + ratio F u a v at q2
  unfold ratio at q2
  rw [d034,d152,d310,d506,hf.1 a b,hf.1 a e,hf.1 a u,hf.1 b c,hf.1 b d,hf.1 c u,hf.1 u v] at q2
  have q3 := h _ _ _ C0135 C1350 C4602 (by
    intro j
    fin_cases j
    · change det a b e ≠ 0
      rw [d014]; norm_num
    · change det b d v ≠ 0
      rw [d136]; norm_num
    · change det d u a ≠ 0
      rw [d350]; norm_num
    · change det u a c ≠ 0
      rw [d502]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q3
  change 0 ≤ ratio F a b e + ratio F b d v + ratio F d u a + ratio F u a c at q3
  unfold ratio at q3
  rw [d014,d136,d350,d502,hf.1 a e,hf.1 a u,hf.1 b v] at q3
  have q4 := h _ _ _ C0135 C1350 C6204 (by
    intro j
    fin_cases j
    · change det a b v ≠ 0
      rw [d016]; norm_num
    · change det b d c ≠ 0
      rw [d132]; norm_num
    · change det d u a ≠ 0
      rw [d350]; norm_num
    · change det u a e ≠ 0
      rw [d504]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q4
  change 0 ≤ ratio F a b v + ratio F b d c + ratio F d u a + ratio F u a e at q4
  unfold ratio at q4
  rw [d016,d132,d350,d504,hf.1 a u,hf.1 a v,hf.1 b c,hf.1 c d] at q4
  have q5 := h _ _ _ C0135 C1350 C4062 (by
    intro j
    fin_cases j
    · change det a b e ≠ 0
      rw [d014]; norm_num
    · change det b d a ≠ 0
      rw [d130]; norm_num
    · change det d u v ≠ 0
      rw [d356]; norm_num
    · change det u a c ≠ 0
      rw [d502]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q5
  change 0 ≤ ratio F a b e + ratio F b d a + ratio F d u v + ratio F u a c at q5
  unfold ratio at q5
  rw [d014,d130,d356,d502,hf.1 a d,hf.1 a e,hf.1 a u,hf.1 d v] at q5
  have q6 := h _ _ _ C0135 C1350 C6402 (by
    intro j
    fin_cases j
    · change det a b v ≠ 0
      rw [d016]; norm_num
    · change det b d e ≠ 0
      rw [d134]; norm_num
    · change det d u a ≠ 0
      rw [d350]; norm_num
    · change det u a c ≠ 0
      rw [d502]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q6
  change 0 ≤ ratio F a b v + ratio F b d e + ratio F d u a + ratio F u a c at q6
  unfold ratio at q6
  rw [d016,d134,d350,d502,hf.1 a u,hf.1 a v,hf.1 b e] at q6
  have q7 := h _ _ _ C0135 C4620 C6204 (by
    intro j
    fin_cases j
    · change det a e v ≠ 0
      rw [d046]; norm_num
    · change det b v c ≠ 0
      rw [d162]; norm_num
    · change det d c a ≠ 0
      rw [d320]; norm_num
    · change det u a e ≠ 0
      rw [d504]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q7
  change 0 ≤ ratio F a e v + ratio F b v c + ratio F d c a + ratio F u a e at q7
  unfold ratio at q7
  rw [d046,d162,d320,d504,hf.1 a c,hf.1 a u,hf.1 a v,hf.1 b c,hf.1 c d,hf.1 c v] at q7
  have q8 := h _ _ _ C0135 C2604 C6042 (by
    intro j
    fin_cases j
    · change det a c v ≠ 0
      rw [d026]; norm_num
    · change det b v a ≠ 0
      rw [d160]; norm_num
    · change det d a e ≠ 0
      rw [d304]; norm_num
    · change det u e c ≠ 0
      rw [d542]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q8
  change 0 ≤ ratio F a c v + ratio F b v a + ratio F d a e + ratio F u e c at q8
  unfold ratio at q8
  rw [d026,d160,d304,d542,hf.1 a d,hf.1 a v,hf.1 c e,hf.1 d e,hf.1 e u] at q8
  have q9 := h _ _ _ C0135 C2064 C4620 (by
    intro j
    fin_cases j
    · change det a c e ≠ 0
      rw [d024]; norm_num
    · change det b a v ≠ 0
      rw [d106]; norm_num
    · change det d v c ≠ 0
      rw [d362]; norm_num
    · change det u e a ≠ 0
      rw [d540]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q9
  change 0 ≤ ratio F a c e + ratio F b a v + ratio F d v c + ratio F u e a at q9
  unfold ratio at q9
  rw [d024,d106,d362,d540,hf.1 a b,hf.1 a e,hf.1 b v,hf.1 c v,hf.1 e u] at q9
  have q10 := h _ _ _ C0135 C2604 C6420 (by
    intro j
    fin_cases j
    · change det a c v ≠ 0
      rw [d026]; norm_num
    · change det b v e ≠ 0
      rw [d164]; norm_num
    · change det d a c ≠ 0
      rw [d302]; norm_num
    · change det u e a ≠ 0
      rw [d540]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q10
  change 0 ≤ ratio F a c v + ratio F b v e + ratio F d a c + ratio F u e a at q10
  unfold ratio at q10
  rw [d026,d164,d302,d540,hf.1 a d,hf.1 a e,hf.1 a v,hf.1 b e,hf.1 e u,hf.1 e v] at q10
  have q11 := h _ _ _ C0135 C2640 C6024 (by
    intro j
    fin_cases j
    · change det a c v ≠ 0
      rw [d026]; norm_num
    · change det b v a ≠ 0
      rw [d160]; norm_num
    · change det d e c ≠ 0
      rw [d342]; norm_num
    · change det u a e ≠ 0
      rw [d504]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q11
  change 0 ≤ ratio F a c v + ratio F b v a + ratio F d e c + ratio F u a e at q11
  unfold ratio at q11
  rw [d026,d160,d342,d504,hf.1 a u,hf.1 a v,hf.1 c e] at q11
  have q12 := h _ _ _ C0135 C2064 C6402 (by
    intro j
    fin_cases j
    · change det a c v ≠ 0
      rw [d026]; norm_num
    · change det b a e ≠ 0
      rw [d104]; norm_num
    · change det d v a ≠ 0
      rw [d360]; norm_num
    · change det u e c ≠ 0
      rw [d542]; norm_num
    )
  rw [cost,Fin.sum_univ_four] at q12
  change 0 ≤ ratio F a c v + ratio F b a e + ratio F d v a + ratio F u e c at q12
  unfold ratio at q12
  rw [d026,d104,d360,d542,hf.1 a b,hf.1 a v,hf.1 b e,hf.1 c e,hf.1 e u] at q12
  unfold boundary
  rw [hf.1 a e]
  linear_combination
    (29783549699198719558591770819803852115/2415893903895980352201725180276041015808)*q0 +
    (17228869209016527933851411041775093475/284222812223056512023732374150122472448)*q1 +
    (6040720606513302108723783654818830523/2415893903895980352201725180276041015808)*q2 +
    (162131461611445561778991379826556329175/2340397219399230966195421268392414734064)*q3 +
    (1020850962448887488895756782262103851457/74892711020775390918253480588557271490048)*q4 +
    (155653076924491910813127131374717909/142111406111528256011866187075061236224)*q5 +
    (61348868498534313650403020435539883625/9663575615583921408806900721104164063232)*q6 +
    (162445014658834836549849376674297915/4680794438798461932390842536784829468128)*q7 +
    (154080000901868641583778079055876523285/9663575615583921408806900721104164063232)*q8 +
    (1434419862200082239387292709640499181/35527851527882064002966546768765309056)*q9 +
    (61111699673875754871050893261581525/2340397219399230966195421268392414734064)*q10 +
    (198592127244178901645067841643850422835/37446355510387695459126740294278635745024)*q11 +
    (6600371882200379248455261207095014914165/299570844083101563673013922354229085960192)*q12

end PentMix.Table.Trim
