import BucketBound

/-! Round triangle representatives to lattice points of spacing 2^(-m).
The test on rounded sums lies between the two certified distance thresholds. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Mesh
open Skip Normalize

variable {z : Par} {m n B : ℕ}

abbrev Bin := ℤ × ℤ

def nearest (m : ℕ) (x : ℝ) := ⌊(2:ℝ)^m * x + 1/2⌋

def encode (m : ℕ) (x : E) : Bin := (nearest m (x 0),nearest m (x 1))

def decode (m : ℕ) : Bin →+ E where
  toFun a := xy ((a.1:ℝ)/2^m) ((a.2:ℝ)/2^m)
  map_zero' := by ext j;fin_cases j <;> simp [xy]
  map_add' a b := by
    ext j
    fin_cases j <;> simp [xy,add_div]

lemma coordinate_error (m : ℕ) (x : ℝ) :
    |(nearest m x:ℝ)/2^m - x| ≤ (1/2:ℝ)/2^m := by
  have hp : (0:ℝ) < 2^m := by positivity
  have hh := Int.floor_le ((2:ℝ)^m*x+1/2)
  have hl := Int.lt_floor_add_one ((2:ℝ)^m*x+1/2)
  have he : (nearest m x:ℝ)/2^m - x = ((nearest m x:ℝ)-2^m*x)/2^m := by
    rw [sub_div,mul_div_cancel_left₀ _ hp.ne']
  rw [he,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp]
  unfold nearest
  rw [abs_le]
  constructor <;> linarith only [hh,hl]

theorem point_error (m : ℕ) (x : E) : dist (decode m (encode m x)) x ≤ 1/2^m := by
  rw [arithmetic_dist _ _ (by positivity),closeEnough]
  change ((nearest m (x 0):ℝ)/2^m - x 0)^2 + ((nearest m (x 1):ℝ)/2^m - x 1)^2 ≤ _
  have hh (i : Fin 2) := pow_le_pow_left₀ (abs_nonneg _) (coordinate_error m (x i)) 2
  have h₀ := hh 0
  have h₁ := hh 1
  rw [sq_abs] at h₀ h₁
  have hc : 2 * ((1/2:ℝ)/2^m)^2 ≤ ((1:ℝ)/2^m)^2 := by
    field_simp
    norm_num
  linarith only [h₀,h₁,hc]

theorem sum_error (m : ℕ) (x : Fin n → E) :
    dist (decode m (∑ i, encode m (x i))) (∑ i, x i) ≤ (n:ℝ)/2^m := by
  rw [map_sum]
  refine (dist_sum_sum_le _ (fun i => decode m (encode m (x i))) x).trans ?_
  refine (Finset.sum_le_sum (fun i _ => point_error m (x i))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

def bin (z : Par) (m : ℕ) (i : Label m) := encode m (rep z m i)

def nearBin (z : Par) (n m : ℕ) (b : Bin) :=
  closeEnough (decode m b) (n • mean z) (7*(n:ℝ)/2^m)

def rounded (z : Par) (n m B : ℕ) :=
  ∃ w : Label m → ℤ, (∀ i, |w i| ≤ (B:ℤ)) ∧ total z (fun i => (w i:ℝ)) < 0 ∧
    ∀ j : Fin n → Label m, nearBin z n m (∑ i, bin z m (j i)) → 0 ≤ ∑ i, w (j i)

theorem SmallWitness.round (hw : SmallWitness z n m B) : rounded z n m B := by
  obtain ⟨w,hb,hc,hg⟩ := hw
  refine ⟨w,hb,hc,fun j hj => ?_⟩
  have ha := sum_error m (fun i => rep z m (j i))
  have hd : dist (decode m (∑ i, bin z m (j i))) (n • mean z) ≤ 7*(n:ℝ)/2^m :=
    (arithmetic_dist _ _ (by positivity)).mpr hj
  have hn : dist (∑ i, rep z m (j i)) (n • mean z) ≤ 2*n*rad m := by
    apply (dist_triangle _ (decode m (∑ i, bin z m (j i))) _).trans
    rw [dist_comm (∑ i, rep z m (j i))]
    exact (add_le_add ha hd).trans (le_of_eq (by unfold rad;ring))
  have hf := hg j ((arithmetic_dist _ _ (by unfold rad;positivity)).mp hn)
  exact_mod_cast hf

theorem rounded.refutes [NeZero n] (hz : z ∈ strict) (hr : rounded z n m B) :
    IsPentagon (body z) ∧ ¬ Published (body z) n := by
  have hp := isPentagon (strict_info hz).1
  obtain ⟨w,_,hw,ht⟩ := hr
  refine ⟨hp,fun hm => hw.not_ge (small_necessary hz ((published_iff hp _).mp hm) m _ ?_)⟩
  intro j hj
  have ha := sum_error m (fun i => rep z m (j i))
  have hne : nearBin z n m (∑ i, bin z m (j i)) := by
    apply (arithmetic_dist _ _ (by positivity : (0:ℝ) ≤ 7*n/2^m)).mp
    apply (dist_triangle _ (∑ i, rep z m (j i)) _).trans
    exact (add_le_add ha hj).trans (le_of_eq (by ring))
  change (0:ℝ) ≤ ∑ i, (w (j i):ℝ)
  exact_mod_cast ht j hne

end PentMix.Table.Mesh
