import PentagonArea

/- Fourier–Motzkin elimination for ten triples on five vertices.
All projections and every inequality are proved below. -/
namespace PentMix.Table.Five

private lemma project3 {rabc rabd rabe racd race rade rbcd rbce rbde rcde : ℝ}
    (h : 0 ≤ 2*rabe + racd + rbcd + rcde ∧
      0 ≤ rabd + 2*race + rbcd + rbde ∧
      0 ≤ rabd + racd + rade + 2*rbce ∧
      0 ≤ 2*rabc + rade + rbde + rcde ∧
      0 ≤ rabd + racd + race + rbce + rbde ∧
      0 ≤ 2*rabd + race + rbce + rcde ∧
      0 ≤ rabd + race + rade + rbcd + rbce ∧
      0 ≤ rabc + racd + race + 2*rbde ∧
      0 ≤ rabc + rabd + race + rbde + rcde ∧
      0 ≤ rabc + race + rade + rbcd + rbde ∧
      0 ≤ rabc + racd + rade + rbce + rbde ∧
      0 ≤ rabc + rabd + rade + rbce + rcde ∧
      0 ≤ rabc + 2*rade + rbcd + rbce ∧
      0 ≤ rabe + 2*racd + rbce + rbde ∧
      0 ≤ rabd + rabe + racd + rbce + rcde ∧
      0 ≤ rabe + racd + rade + rbcd + rbce ∧
      0 ≤ rabc + rabe + racd + rbde + rcde ∧
      0 ≤ rabc + rabd + rabe + 2*rcde ∧
      0 ≤ rabc + rabe + rade + rbcd + rcde ∧
      0 ≤ rabe + racd + race + rbcd + rbde ∧
      0 ≤ rabd + rabe + race + rbcd + rcde ∧
      0 ≤ rabe + race + rade + 2*rbcd) :
    ∃ x : ℝ, 0 ≤ - x + racd + rbde ∧
      0 ≤ - x + rabd + rcde ∧
      0 ≤ x + rabd + race + rbce ∧
      0 ≤ x + rabc + race + rbde ∧
      0 ≤ - x + rade + rbcd ∧
      0 ≤ x + rabc + rade + rbce ∧
      0 ≤ x + rabe + racd + rbce ∧
      0 ≤ x + rabc + rabe + rcde ∧
      0 ≤ x + rabe + race + rbcd ∧
      0 ≤ 3*x + rabc + rabe + race + rbce ∧
      0 ≤ 2*rabe + racd + rbcd + rcde ∧
      0 ≤ rabd + 2*race + rbcd + rbde ∧
      0 ≤ rabd + racd + rade + 2*rbce ∧
      0 ≤ 2*rabc + rade + rbde + rcde := by
  obtain ⟨p2_10,p2_13,p2_16,p2_22,p3_4,p3_5,p3_6,p3_7,p3_8,p3_9,p3_10,p3_11,p3_12,p3_13,p3_14,p3_15,p3_16,p3_17,p3_18,p3_19,p3_20,p3_21⟩ := h
  let L : Fin 7 → ℝ := ![(- rabd - race - rbce) / 1,
    (- rabc - race - rbde) / 1,
    (- rabc - rade - rbce) / 1,
    (- rabe - racd - rbce) / 1,
    (- rabc - rabe - rcde) / 1,
    (- rabe - race - rbcd) / 1,
    (- rabc - rabe - race - rbce) / 3]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
  refine ⟨L i,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · fin_cases i
    · simp [L]; linarith only [p3_4]
    · simp [L]; linarith only [p3_7]
    · simp [L]; linarith only [p3_10]
    · simp [L]; linarith only [p3_13]
    · simp [L]; linarith only [p3_16]
    · simp [L]; linarith only [p3_19]
    · simp [L]; linarith only [p3_7,p3_13]
  · fin_cases i
    · simp [L]; linarith only [p3_5]
    · simp [L]; linarith only [p3_8]
    · simp [L]; linarith only [p3_11]
    · simp [L]; linarith only [p3_14]
    · simp [L]; linarith only [p3_17]
    · simp [L]; linarith only [p3_20]
    · simp [L]; linarith only [p3_5,p3_17]
  · have he : (- rabd - race - rbce) / 1 ≤ L i := hi 0 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- rabc - race - rbde) / 1 ≤ L i := hi 1 (Finset.mem_univ _)
    linarith only [he]
  · fin_cases i
    · simp [L]; linarith only [p3_6]
    · simp [L]; linarith only [p3_9]
    · simp [L]; linarith only [p3_12]
    · simp [L]; linarith only [p3_15]
    · simp [L]; linarith only [p3_18]
    · simp [L]; linarith only [p3_21]
    · simp [L]; linarith only [p3_12,p3_21]
  · have he : (- rabc - rade - rbce) / 1 ≤ L i := hi 2 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- rabe - racd - rbce) / 1 ≤ L i := hi 3 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- rabc - rabe - rcde) / 1 ≤ L i := hi 4 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- rabe - race - rbcd) / 1 ≤ L i := hi 5 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- rabc - rabe - race - rbce) / 3 ≤ L i := hi 6 (Finset.mem_univ _)
    linarith only [he]
  · exact p2_10
  · exact p2_13
  · exact p2_16
  · exact p2_22

private lemma project2 {x rabc rabd rabe racd race rade rbcd rbce rbde rcde : ℝ}
    (h : 0 ≤ - x + racd + rbde ∧
      0 ≤ - x + rabd + rcde ∧
      0 ≤ x + rabd + race + rbce ∧
      0 ≤ x + rabc + race + rbde ∧
      0 ≤ - x + rade + rbcd ∧
      0 ≤ x + rabc + rade + rbce ∧
      0 ≤ x + rabe + racd + rbce ∧
      0 ≤ x + rabc + rabe + rcde ∧
      0 ≤ x + rabe + race + rbcd ∧
      0 ≤ 3*x + rabc + rabe + race + rbce ∧
      0 ≤ 2*rabe + racd + rbcd + rcde ∧
      0 ≤ rabd + 2*race + rbcd + rbde ∧
      0 ≤ rabd + racd + rade + 2*rbce ∧
      0 ≤ 2*rabc + rade + rbde + rcde) :
    ∃ w : ℝ, 0 ≤ w + x + rabe ∧
      0 ≤ - w + racd + rbce ∧
      0 ≤ - x + racd + rbde ∧
      0 ≤ - w + rabc + rcde ∧
      0 ≤ - x + rabd + rcde ∧
      0 ≤ - w + race + rbcd ∧
      0 ≤ - w + 2*x + rabc + race + rbce ∧
      0 ≤ x + rabd + race + rbce ∧
      0 ≤ x + rabc + race + rbde ∧
      0 ≤ w + rabd + race + rbde ∧
      0 ≤ - x + rade + rbcd ∧
      0 ≤ x + rabc + rade + rbce ∧
      0 ≤ w + rabd + rade + rbce ∧
      0 ≤ w + rabc + rade + rbde ∧
      0 ≤ 2*w - x + rabd + rade + rbde ∧
      0 ≤ - 2*w - 2*x + racd + rbcd + rcde := by
  obtain ⟨p0_9,p0_11,p1_7,p1_8,p1_10,p1_11,p2_6,p2_7,p2_8,p2_9,p2_10,p2_13,p2_16,p2_22⟩ := h
  let L : Fin 5 → ℝ := ![(- x - rabe) / 1,
    (- rabd - race - rbde) / 1,
    (- rabd - rade - rbce) / 1,
    (- rabc - rade - rbde) / 1,
    (x - rabd - rade - rbde) / 2]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
  refine ⟨L i,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have he : (- x - rabe) / 1 ≤ L i := hi 0 (Finset.mem_univ _)
    linarith only [he]
  · fin_cases i
    · simp [L]; linarith only [p2_6]
    · simp [L]; linarith only [p0_9,p1_7]
    · simp [L]; linarith only [p2_16]
    · simp [L]; linarith only [p0_9,p1_11]
    · simp [L]; linarith only [p0_9,p2_16]
  · exact p0_9
  · fin_cases i
    · simp [L]; linarith only [p2_7]
    · simp [L]; linarith only [p0_11,p1_8]
    · simp [L]; linarith only [p0_11,p1_11]
    · simp [L]; linarith only [p2_22]
    · simp [L]; linarith only [p0_11,p2_22]
  · exact p0_11
  · fin_cases i
    · simp [L]; linarith only [p2_8]
    · simp [L]; linarith only [p2_13]
    · simp [L]; linarith only [p1_7,p1_10]
    · simp [L]; linarith only [p1_8,p1_10]
    · simp [L]; linarith only [p1_10,p2_13]
  · fin_cases i
    · simp [L]; linarith only [p2_9]
    · simp [L]; linarith only [p1_7,p1_8]
    · simp [L]; linarith only [p1_7,p1_11]
    · simp [L]; linarith only [p1_8,p1_11]
    · simp [L]; linarith only [p1_7,p1_8,p1_11]
  · exact p1_7
  · exact p1_8
  · have he : (- rabd - race - rbde) / 1 ≤ L i := hi 1 (Finset.mem_univ _)
    linarith only [he]
  · exact p1_10
  · exact p1_11
  · have he : (- rabd - rade - rbce) / 1 ≤ L i := hi 2 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- rabc - rade - rbde) / 1 ≤ L i := hi 3 (Finset.mem_univ _)
    linarith only [he]
  · have he : (x - rabd - rade - rbde) / 2 ≤ L i := hi 4 (Finset.mem_univ _)
    linarith only [he]
  · fin_cases i
    · simp [L]; linarith only [p2_10]
    · simp [L]; linarith only [p0_9,p0_11,p2_13]
    · simp [L]; linarith only [p0_11,p1_10,p2_16]
    · simp [L]; linarith only [p0_9,p1_10,p2_22]
    · simp [L]; linarith only [p0_9,p0_11,p1_10]

private lemma project1 {w x rabc rabd rabe racd race rade rbcd rbce rbde rcde : ℝ}
    (h : 0 ≤ w + x + rabe ∧
      0 ≤ - w + racd + rbce ∧
      0 ≤ - x + racd + rbde ∧
      0 ≤ - w + rabc + rcde ∧
      0 ≤ - x + rabd + rcde ∧
      0 ≤ - w + race + rbcd ∧
      0 ≤ - w + 2*x + rabc + race + rbce ∧
      0 ≤ x + rabd + race + rbce ∧
      0 ≤ x + rabc + race + rbde ∧
      0 ≤ w + rabd + race + rbde ∧
      0 ≤ - x + rade + rbcd ∧
      0 ≤ x + rabc + rade + rbce ∧
      0 ≤ w + rabd + rade + rbce ∧
      0 ≤ w + rabc + rade + rbde ∧
      0 ≤ 2*w - x + rabd + rade + rbde ∧
      0 ≤ - 2*w - 2*x + racd + rbcd + rcde) :
    ∃ v : ℝ, 0 ≤ w + x + rabe ∧
      0 ≤ v + x + race ∧
      0 ≤ v + w + rade ∧
      0 ≤ - v - w - x + rbcd ∧
      0 ≤ - v - w + x + rabc + rbce ∧
      0 ≤ - v + rabd + rbce ∧
      0 ≤ - w + racd + rbce ∧
      0 ≤ - v + rabc + rbde ∧
      0 ≤ - v + w - x + rabd + rbde ∧
      0 ≤ - x + racd + rbde ∧
      0 ≤ - w + rabc + rcde ∧
      0 ≤ - x + rabd + rcde ∧
      0 ≤ v - w - x + racd + rcde := by
  obtain ⟨h2,p0_6,p0_9,p0_10,p0_11,p1_5,p1_6,p1_7,p1_8,p1_9,p1_10,p1_11,p1_12,p1_13,p1_14,p1_15⟩ := h
  let L : Fin 3 → ℝ := ![(- x - race) / 1,
    (- w - rade) / 1,
    (w + x - racd - rcde) / 1]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
  refine ⟨L i,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h2
  · have he : (- x - race) / 1 ≤ L i := hi 0 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- w - rade) / 1 ≤ L i := hi 1 (Finset.mem_univ _)
    linarith only [he]
  · fin_cases i
    · simp [L]; linarith only [p1_5]
    · simp [L]; linarith only [p1_10]
    · simp [L]; linarith only [p1_15]
  · fin_cases i
    · simp [L]; linarith only [p1_6]
    · simp [L]; linarith only [p1_11]
    · simp [L]; linarith only [p0_6,p0_10]
  · fin_cases i
    · simp [L]; linarith only [p1_7]
    · simp [L]; linarith only [p1_12]
    · simp [L]; linarith only [p0_6,p0_11]
  · exact p0_6
  · fin_cases i
    · simp [L]; linarith only [p1_8]
    · simp [L]; linarith only [p1_13]
    · simp [L]; linarith only [p0_9,p0_10]
  · fin_cases i
    · simp [L]; linarith only [p1_9]
    · simp [L]; linarith only [p1_14]
    · simp [L]; linarith only [p0_9,p0_11]
  · exact p0_9
  · exact p0_10
  · exact p0_11
  · have he : (w + x - racd - rcde) / 1 ≤ L i := hi 2 (Finset.mem_univ _)
    linarith only [he]

private lemma project0 {v w x rabc rabd rabe racd race rade rbcd rbce rbde rcde : ℝ}
    (h : 0 ≤ w + x + rabe ∧
      0 ≤ v + x + race ∧
      0 ≤ v + w + rade ∧
      0 ≤ - v - w - x + rbcd ∧
      0 ≤ - v - w + x + rabc + rbce ∧
      0 ≤ - v + rabd + rbce ∧
      0 ≤ - w + racd + rbce ∧
      0 ≤ - v + rabc + rbde ∧
      0 ≤ - v + w - x + rabd + rbde ∧
      0 ≤ - x + racd + rbde ∧
      0 ≤ - w + rabc + rcde ∧
      0 ≤ - x + rabd + rcde ∧
      0 ≤ v - w - x + racd + rcde) :
    ∃ u : ℝ, 0 ≤ - u - v - w + rabc ∧
      0 ≤ - u - v - x + rabd ∧
      0 ≤ w + x + rabe ∧
      0 ≤ - u - w - x + racd ∧
      0 ≤ v + x + race ∧
      0 ≤ v + w + rade ∧
      0 ≤ - v - w - x + rbcd ∧
      0 ≤ u + x + rbce ∧
      0 ≤ u + w + rbde ∧
      0 ≤ u + v + rcde := by
  obtain ⟨h2,h4,h5,h6,p0_4,p0_5,p0_6,p0_7,p0_8,p0_9,p0_10,p0_11,p0_12⟩ := h
  let L : Fin 3 → ℝ := ![(- x - rbce) / 1,
    (- w - rbde) / 1,
    (- v - rcde) / 1]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
  refine ⟨L i,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · fin_cases i
    · simp [L]; linarith only [p0_4]
    · simp [L]; linarith only [p0_7]
    · simp [L]; linarith only [p0_10]
  · fin_cases i
    · simp [L]; linarith only [p0_5]
    · simp [L]; linarith only [p0_8]
    · simp [L]; linarith only [p0_11]
  · exact h2
  · fin_cases i
    · simp [L]; linarith only [p0_6]
    · simp [L]; linarith only [p0_9]
    · simp [L]; linarith only [p0_12]
  · exact h4
  · exact h5
  · exact h6
  · have he : (- x - rbce) / 1 ≤ L i := hi 0 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- w - rbde) / 1 ≤ L i := hi 1 (Finset.mem_univ _)
    linarith only [he]
  · have he : (- v - rcde) / 1 ≤ L i := hi 2 (Finset.mem_univ _)
    linarith only [he]

theorem potentials {rabc rabd rabe racd race rade rbcd rbce rbde rcde : ℝ}
    (h : 0 ≤ 2*rabe + racd + rbcd + rcde ∧
      0 ≤ rabd + 2*race + rbcd + rbde ∧
      0 ≤ rabd + racd + rade + 2*rbce ∧
      0 ≤ 2*rabc + rade + rbde + rcde ∧
      0 ≤ rabd + racd + race + rbce + rbde ∧
      0 ≤ 2*rabd + race + rbce + rcde ∧
      0 ≤ rabd + race + rade + rbcd + rbce ∧
      0 ≤ rabc + racd + race + 2*rbde ∧
      0 ≤ rabc + rabd + race + rbde + rcde ∧
      0 ≤ rabc + race + rade + rbcd + rbde ∧
      0 ≤ rabc + racd + rade + rbce + rbde ∧
      0 ≤ rabc + rabd + rade + rbce + rcde ∧
      0 ≤ rabc + 2*rade + rbcd + rbce ∧
      0 ≤ rabe + 2*racd + rbce + rbde ∧
      0 ≤ rabd + rabe + racd + rbce + rcde ∧
      0 ≤ rabe + racd + rade + rbcd + rbce ∧
      0 ≤ rabc + rabe + racd + rbde + rcde ∧
      0 ≤ rabc + rabd + rabe + 2*rcde ∧
      0 ≤ rabc + rabe + rade + rbcd + rcde ∧
      0 ≤ rabe + racd + race + rbcd + rbde ∧
      0 ≤ rabd + rabe + race + rbcd + rcde ∧
      0 ≤ rabe + race + rade + 2*rbcd) :
    ∃ u v w x y : ℝ, u+v+w+x+y=0 ∧
      u+v+w ≤ rabc ∧
      u+v+x ≤ rabd ∧
      u+v+y ≤ rabe ∧
      u+w+x ≤ racd ∧
      u+w+y ≤ race ∧
      u+x+y ≤ rade ∧
      v+w+x ≤ rbcd ∧
      v+w+y ≤ rbce ∧
      v+x+y ≤ rbde ∧
      w+x+y ≤ rcde := by
  obtain ⟨x,h⟩ := project3 h
  obtain ⟨w,h⟩ := project2 h
  obtain ⟨v,h⟩ := project1 h
  obtain ⟨u,h⟩ := project0 h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  refine ⟨u,v,w,x,-(u+v+w+x),by ring,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h0]
  · linarith only [h1]
  · linarith only [h2]
  · linarith only [h3]
  · linarith only [h4]
  · linarith only [h5]
  · linarith only [h6]
  · linarith only [h7]
  · linarith only [h8]
  · linarith only [h9]

end PentMix.Table.Five

