import ApexFrame
import OrbitOriginal

/-! Four independent positive parameters. The seam of equal ear areas
is reached by continuity on strict vertex lists. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Apex
open Normalize Vary

variable {P : Set E} {p : Corners} {n : ℕ}

lemma valid_integral [NeZero n] (ho : ordered p) (F : C(E,ℝ)) (hg : Global n F)
    (hh : Published (polygon p) n) : 0 ≤ score F (centered p) := by
  obtain ⟨hp,hc⟩ := valid_body ho
  have he : centered p = adjusted p := by rw [centered,adjusted,center_eq hp hc,Rim.mean_eq hp hc]
  rw [he,score_eq hp hc]
  exact le_of_not_gt (fun h => ((sign_iff hp).mpr h).not_ge (hg.nonneg hp hh))

theorem through_closure [NeZero n] {X : Type} [TopologicalSpace X]
    {A : Set X} {z : X} {f : X → Corners} (hc : ContinuousAt f z)
    (hz : z ∈ closure A) (ho : ordered (f z))
    (hs : ∀ x ∈ A, ordered (f x) ∧ Published (polygon (f x)) n) :
    Published (polygon (f z)) n := by
  by_contra hh
  obtain ⟨hp,ht⟩ := valid_body ho
  obtain ⟨F,hF⟩ := (global_iff hp).mp hh
  have hv := (sign_iff hp).mp hF.negative
  have he : centered (f z) = adjusted (f z) := by
    rw [centered,adjusted,center_eq hp ht,Rim.mean_eq hp ht]
  have hn : score F (centered (f z)) < 0 := by rw [he,score_eq hp ht];exact hv
  have ha := area_pos_of_ordered ho
  have hc' : ContinuousAt (fun x => score F (centered (f x))) z :=
    (cont_score _).continuousAt.comp ((centered_cont ha.ne').comp hc)
  let S := {x | score F (centered (f x)) < 0}
  have hz' : z ∈ interior S := mem_interior_iff_mem_nhds.mpr
    (hc'.eventually_lt continuousAt_const hn)
  obtain ⟨u,hu,ht'⟩ := mem_closure_iff.mp hz _ isOpen_interior hz'
  have hx : u ∈ S := interior_subset hu
  exact (valid_integral (hs u ht').1 F hF.valid (hs u ht').2).not_gt hx

def ratio (x : ℝ) := x / (1+x)
lemma ratio_mem {x : ℝ} (hx : 0 < x) : ratio x ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos hx (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma ratio_onto {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : ∃ x > (0:ℝ), ratio x = r := by
  have hd := sub_pos.mpr hr.2
  have hp := div_pos hr.1 hd
  refine ⟨r/(1-r),hp,?_⟩
  rw [ratio,div_eq_iff (by positivity)]
  field_simp
  ring

def list (x y q z : ℝ) := Skip.model (ratio x+(q+z)) (ratio y+q) (q+z) q
def chart (x y q z : ℝ) := polygon (list x y q z)

lemma ordered_list {x y q z : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) (hz : 0 ≤ z) :
    ordered (list x y q z) :=
  convex (ratio_mem hx) (ratio_mem hy) (add_pos_of_pos_of_nonneg hq hz) hq

lemma chart_valid {x y q z : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) (hz : 0 ≤ z) :
    IsPentagon (chart x y q z) := (valid_body (ordered_list hx hy hq hz)).1

lemma list_cont (x y q : ℝ) : Continuous (list x y q) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [list,Skip.model] <;> apply Skip.cont_xy <;> fun_prop

theorem normalize_ordered (hp : IsPentagon P) :
    ∃ x > (0:ℝ), ∃ y > (0:ℝ), ∃ q > (0:ℝ), ∃ z ≥ (0:ℝ), ∃ o u v : E,
      det 0 u v ≠ 0 ∧ frame o u v '' chart x y q z = P := by
  obtain ⟨r,hr,s,hs,p,hp',q,hq,o,u,v,hd,he⟩ := normalize hp
  obtain ⟨x,hx,rfl⟩ := ratio_onto hr
  obtain ⟨y,hy,rfl⟩ := ratio_onto hs
  rcases le_total q p with hh|hh
  · refine ⟨x,hx,y,hy,q,hq,p-q,sub_nonneg.mpr hh,o,u,v,hd,?_⟩
    rw [chart,list,show q+(p-q)=p by ring]
    exact he
  refine ⟨y,hy,x,hx,p,hp',q-p,sub_nonneg.mpr hh,o,v,u,?_,?_⟩
  · rw [det_last_swap,neg_ne_zero]
    exact hd
  rw [chart,list,show p+(q-p)=q by ring]
  exact (Skip.swap_image o u v).trans he

def OnCone (n : ℕ) : Prop :=
  ∀ x y q z : ℝ, 0 < x → 0 < y → 0 < q → 0 < z → Published (chart x y q z) n

theorem cone_iff [NeZero n] : (∀ P, IsPentagon P → Published P n) ↔ OnCone n := by
  constructor
  · exact fun h _ _ _ _ hx hy hq hz => h _ (chart_valid hx hy hq hz.le)
  intro H P hp
  obtain ⟨x,hx,y,hy,q,hq,z,hz,o,u,v,hd,he⟩ := normalize_ordered hp
  have hh : Published (chart x y q z) n := by
    have hcl : z ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi];exact hz
    exact through_closure (list_cont x y q).continuousAt hcl (ordered_list hx hy hq hz)
      (fun w hw => ⟨ordered_list hx hy hq (le_of_lt hw), H _ _ _ _ hx hy hq hw⟩)
  have hm := (published_iff (chart_valid hx hy hq hz) n).mp hh
  apply (published_iff hp n).mpr
  have hj := frame_joint (o:=o) hd hm
  rw [he] at hj
  rw [Mix,← hj.sum_eq_centroid hp]
  exact hj

theorem all_iff_cone : AllPentagons ↔ OnCone 3 ∧ OnCone 4 ∧ OnCone 5 := by
  rw [three_counts,← cone_iff,← cone_iff,← cone_iff]
  constructor
  · intro h
    exact ⟨fun P hp => (published_iff hp _).mpr (h P hp).1,
      fun P hp => (published_iff hp _).mpr (h P hp).2.1,
      fun P hp => (published_iff hp _).mpr (h P hp).2.2⟩
  rintro ⟨h₃,h₄,h₅⟩ P hp
  exact ⟨(published_iff hp _).mp (h₃ P hp),(published_iff hp _).mp (h₄ P hp),
    (published_iff hp _).mp (h₅ P hp)⟩

end PentMix.Table.Apex
