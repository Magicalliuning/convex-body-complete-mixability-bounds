import PentagonEdges

/-! Derivation of an ordered five-vertex description from the literal
extreme-point formulation.  No rational or generic-position hypothesis. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table
variable {P : Set E} {a b c d : E}

lemma det_last_swap (a b c : E) : det a c b = -det a b c := by unfold det; ring

lemma no_midpoint (hp : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P.extremePoints ℝ) (hac : a ≠ c) (hbc : b ≠ c) :
    c ∉ segment ℝ a b := by
  intro h
  exact ((hp.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).mp hc).2
    (segment_subset_convexHull (show a ∈ P \ {c} from ⟨ha,hac⟩) ⟨hb,hbc⟩ h)

private lemma on_line {a b c : E} (hab : a ≠ b) (he : det a b c = 0) :
    ∃ t : ℝ, a + t • (b-a) = c := by
  unfold det at he
  by_cases h : b 0 - a 0 = 0
  · have h' : b 1 - a 1 ≠ 0 := by
      intro ht
      apply hab
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp h).symm
      · exact (sub_eq_zero.mp ht).symm
    refine ⟨(c 1-a 1)/(b 1-a 1), ?_⟩
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp only [PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul] <;> field_simp <;> linarith only [he]
  · refine ⟨(c 0-a 0)/(b 0-a 0), ?_⟩
    ext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp only [PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul] <;> field_simp <;> linarith only [he]

theorem vertex_det_ne (hp : Convex ℝ P) (ha : a ∈ P.extremePoints ℝ)
    (hb : b ∈ P.extremePoints ℝ) (hc : c ∈ P.extremePoints ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : det a b c ≠ 0 := by
  intro he
  obtain ⟨t,rfl⟩ := on_line hab he
  rcases le_or_gt t 0 with ht|ht
  · apply no_midpoint hp hb.1 hc.1 ha hab.symm hac.symm
    rw [segment_eq_image']
    have ht' : 0 < 1-t := by linarith
    refine ⟨(1-t)⁻¹, ⟨(inv_pos.mpr ht').le, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp
    ring
  · rcases le_or_gt t 1 with h|h
    · apply no_midpoint hp ha.1 hb.1 hc hac hbc
      rw [segment_eq_image']
      exact ⟨t,⟨ht.le,h⟩,rfl⟩
    · apply no_midpoint hp ha.1 hc.1 hb hab hbc.symm
      rw [segment_eq_image']
      refine ⟨t⁻¹, ⟨(inv_pos.mpr ht).le, inv_le_one_of_one_le₀ h.le⟩, ?_⟩
      simp [inv_smul_smul₀ ht.ne']

private theorem no_cell (hp : Convex ℝ P) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hd : d ∈ P.extremePoints ℝ) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    d ∉ cell a b c := by
  rintro ⟨u, hu, he⟩
  apply ((hp.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).mp hd).2
  exact he ▸ pt_mem (convex_convexHull ℝ (P \ {d})) (subset_convexHull _ _ ⟨ha,had⟩)
    (subset_convexHull _ _ ⟨hb,hbd⟩) (subset_convexHull _ _ ⟨hc,hcd⟩) hu

theorem corner_trans (hp : Convex ℝ P) (ha : a ∈ P.extremePoints ℝ)
    (hb : b ∈ P.extremePoints ℝ) (hc : c ∈ P.extremePoints ℝ) (hd : d ∈ P.extremePoints ℝ)
    (h : 0 < det a b c) (k : 0 < det a c d) :
    0 < det a b d ∧ 0 < det b c d := by
  have hab : a ≠ b := fun he => by rw [he] at h; simp [det] at h
  have hac : a ≠ c := fun he => by rw [he] at h; simp [det] at h
  have had : a ≠ d := fun he => by rw [he] at k; simp [det] at k
  have hbc : b ≠ c := fun he => by rw [he] at h; simp [det] at h
  have hdc : d ≠ c := fun he => by rw [he] at k; simp [det] at k
  have he : det b c d + det a b d = det a b c + det a c d := by unfold det; ring
  constructor
  · by_contra! h'
    have hl : 0 < det b c d := by linarith
    apply no_cell hp hb.1 hc.1 hd.1 ha hab.symm hac.symm had.symm
    rw [mem_cell hl.ne',det_next a c d,det_next a d b,det_last_swap a b d,det_next a b c]
    exact ⟨div_nonneg k.le hl.le,div_nonneg (neg_nonneg.mpr h') hl.le,div_nonneg h.le hl.le⟩
  · by_contra! h'
    have hl : 0 < det a b d := by linarith
    apply no_cell hp ha.1 hb.1 hd.1 hc hac hbc hdc
    rw [mem_cell hl.ne',det_last_swap b c d,det_next c d a,det_next a c d]
    exact ⟨div_nonneg (neg_nonneg.mpr h') hl.le,div_nonneg k.le hl.le,div_nonneg h.le hl.le⟩

end PentMix.Table
