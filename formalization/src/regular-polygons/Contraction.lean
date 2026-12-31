import ManyDual
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A positive dual criterion from m isometries and a homothety.
If the pointwise sum vanishes and the signed ratio s maps K into K
with m*s² ≥ 1, the measure
difference between the identity and the scaled pushforward divided by m is
positive. Applied to the sum of tests this gives I(ts²) ≤ m² I(t). -/
noncomputable section
open MeasureTheory Set
namespace RegularMix.Rest

def Shrinks (K : Set E) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, t • x ∈ K

private lemma pos_by_dilation {K : Set E} (hc : IsCompact K)
    {m s : ℝ} (hs : s ≠ 0) (hsub : ∀ x ∈ K, s • x ∈ K) (harea : 1 ≤ m * s^2)
    {g : E → ℝ} (hg : Continuous g) (hp : ∀ x ∈ K, 0 ≤ g x) :
    (∫ x in K, g (s • x)) ≤ m * ∫ x in K, g x := by
  have ha : |(s^2)⁻¹| ≤ m := by
    rw [abs_of_pos (by positivity : 0 < (s^2)⁻¹), ← one_div]
    exact (div_le_iff₀ (by positivity : 0 < s^2)).mpr harea
  have ht : (fun x : E => s • x) '' K ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact hsub x hx
  have hnon : 0 ≤ᵐ[volume.restrict K] g := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
    exact hp x hx
  rw [Measure.setIntegral_comp_smul volume g K hs, finrank_euclideanSpace_fin,
    smul_eq_mul, ← Set.image_smul]
  exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (hg.continuousOn.integrableOn_compact hc) hnon (Filter.Eventually.of_forall ht))
    (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right ha (integral_nonneg_of_ae hnon))

private lemma inf_contraction (I : ℝ → ℝ) {m s : ℝ} (hm : 1 < m)
    (hs : s^2 ≤ 1) (hb : BddBelow (I '' Icc (0 : ℝ) 1))
    (step : ∀ t ∈ Icc (0 : ℝ) 1, I (t*s*s) ≤ m^2 * I t) : 0 ≤ I 1 := by
  have mul_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : a*s*s ∈ Icc (0 : ℝ) 1 := by
    rw [mul_assoc, ← sq]
    exact ⟨mul_nonneg ha.1 (sq_nonneg _), (mul_le_of_le_one_right ha.1 hs).trans ha.2⟩
  let b := sInf (I '' Icc (0 : ℝ) 1)
  have h1 := mem_image_of_mem I (right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
  have h : b / m^2 ≤ b := by
    refine le_csInf ⟨_, h1⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    rw [div_le_iff₀ (by nlinarith : 0 < m^2), mul_comm]
    exact (csInf_le hb (mem_image_of_mem I (mul_mem ht))).trans (step t ht)
  rw [div_le_iff₀ (by nlinarith : 0 < m^2)] at h
  have bpos : 0 ≤ b := by
    by_contra! hn
    have hneg := mul_neg_of_neg_of_pos hn (show 0 < m^2-1 by nlinarith)
    linarith
  exact bpos.trans (csInf_le hb h1)

theorem signed_orbit_mix {K : Set E} {m : ℕ} (hm : 1 < m)
    (hc : IsCompact K) (hok : AreaOK K) (hK : Shrinks K)
    (R : Fin m → E ≃ₗᵢ[ℝ] E) (hR : ∀ i, R i '' K = K)
    {s : ℝ} (hs : s ≠ 0) (hs' : s^2 ≤ 1) (hsub : ∀ x ∈ K, s • x ∈ K)
    (harea : 1 ≤ (m:ℝ) * s^2)
    (hz : ∀ x : E, s • x + ∑ i, R i x = 0) : Joint K (m + 1) 0 := by
  apply Many.joint_of_test hc hok
  intro f hf
  let I (t : ℝ) := ∫ x in K, f (t • x)
  have hfi (t : ℝ) : IntegrableOn (fun x : E => f (t • x)) K volume :=
    (show Continuous (fun x : E => f (t • x)) by fun_prop).continuousOn.integrableOn_compact hc
  have hb : BddBelow (I '' Icc (0:ℝ) 1) := by
    obtain ⟨b,hb⟩ := hc.bddBelow_image f.continuous.continuousOn
    refine ⟨∫ _ : E in K, b, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact hc)
      (hfi t) hok.1 (fun x hx => hb (mem_image_of_mem f (hK t ht x hx)))
  have hstep (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : I (t*s*s) ≤ (m:ℝ)^2 * I t := by
    let G (t : ℝ) (x : E) := f (s • (t • x)) + ∑ i, f (R i (t • x))
    have hg (u : ℝ) : Continuous (G u) := by unfold G; fun_prop
    have heq (u : ℝ) : (∫ x in K, G u x) = I (u*s) + (m:ℝ) * I u := by
      have hi (i : Fin m) : IntegrableOn (fun x => f (R i (u • x))) K volume :=
        (show Continuous (fun x => f (R i (u • x))) by fun_prop).continuousOn.integrableOn_compact hc
      have hsc : (fun x : E => f (s • (u • x))) = fun x => f ((u*s) • x) := by
        ext x; rw [smul_smul, mul_comm]
      have hi' (i : Fin m) : (∫ x in K, f (R i (u • x))) = I u := by
        simp only [map_smul]
        have he := (R i).measurePreserving.setIntegral_image_emb
          (R i).toHomeomorph.measurableEmbedding (fun y => f (u • y)) K
        rw [hR i] at he
        exact he.symm
      unfold G
      simp_rw [show ∀ x : E, f (s • (u • x)) = f ((u*s) • x) from congrFun hsc]
      rw [integral_add (hfi (u*s)) (integrable_finsetSum _ (fun i _ => hi i)),
        integral_finsetSum _ (fun i _ => hi i)]
      simp only [hi', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, I]
    have hpos (x : E) (hx : x ∈ K) : 0 ≤ G t x := by
      let y : Fin (m+1) → E := Fin.cons (s • (t • x)) (fun i => R i (t • x))
      have hy (i : Fin (m+1)) : y i ∈ K := by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hsub _ (hK t ht x hx)
        · change R j (t • x) ∈ K
          exact (hR j).subset (mem_image_of_mem _ (hK t ht x hx))
      have hyn : ∑ i, y i = 0 := by
        rw [Fin.sum_univ_succ]; exact hz (t • x)
      have H := hf y hy hyn
      rw [Fin.sum_univ_succ] at H
      exact H
    have h := pos_by_dilation hc hs hsub harea (hg t) hpos
    have he : (fun x => G t (s • x)) = G (t*s) := by
      funext x; simp only [G, smul_smul, mul_assoc]
    rw [he, heq, heq] at h
    linarith
  have hi := inf_contraction I (show (1:ℝ) < m by exact_mod_cast hm) hs' hb hstep
  simp only [I, one_smul] at hi
  rw [uniformOn, integral_smul_measure, smul_eq_mul]
  exact mul_nonneg ENNReal.toReal_nonneg hi

theorem orbit_mix {K : Set E} {m : ℕ} (hm : 1 < m)
    (hc : IsCompact K) (hok : AreaOK K) (hK : Shrinks K)
    (R : Fin m → E ≃ₗᵢ[ℝ] E) (hR : ∀ i, R i '' K = K)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (harea : 1 ≤ (m:ℝ) * s^2)
    (hz : ∀ x : E, s • x + ∑ i, R i x = 0) : Joint K (m + 1) 0 := by
  exact signed_orbit_mix hm hc hok hK R hR hs.ne' (by nlinarith)
    (hK s ⟨hs.le,hs'⟩) harea hz

end RegularMix.Rest
end
