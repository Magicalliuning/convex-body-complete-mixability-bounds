import Early3
import High3a
import High3b
import Early4
import Cross4
import Late4
import Early5a
import Early5b
import Cross5
import Late5
import BevelAudit

/- All intervals of the clipped square parameter. Each chart starts
from exact integer polynomial data. Closedness handles the joins. -/
noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param
open Normalize

lemma Early3.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (0:ℝ) (9/20)) : Published (shape 1 p) 3 := by
  apply open_transfer (R:=Early3.widthAt) (S:=Early3.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Early3.dimensions ht) _ Early3.valid hp hq h
  intro t
  linarith only [Early3.proportion t]

lemma High3a.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (3/5:ℝ) (7/8)) : Published (shape 1 p) 3 := by
  apply open_transfer (R:=High3a.widthAt) (S:=High3a.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => High3a.dimensions ht) _ High3a.valid hp hq h
  intro t
  linarith only [High3a.proportion t]

lemma High3b.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (7/8:ℝ) (1)) : Published (shape 1 p) 3 := by
  apply open_transfer (R:=High3b.widthAt) (S:=High3b.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => High3b.dimensions ht) _ High3b.valid hp hq h
  intro t
  linarith only [High3b.proportion t]

lemma Early4.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (0:ℝ) (1/4)) : Published (shape 1 p) 4 := by
  apply open_transfer (R:=Early4.widthAt) (S:=Early4.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Early4.dimensions ht) _ Early4.valid hp hq h
  intro t
  linarith only [Early4.proportion t]

lemma Cross4.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (1/4:ℝ) (9/20)) : Published (shape 1 p) 4 := by
  apply open_transfer (R:=Cross4.widthAt) (S:=Cross4.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Cross4.dimensions ht) _ Cross4.valid hp hq h
  intro t
  linarith only [Cross4.proportion t]

lemma Late4.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (3/5:ℝ) (1)) : Published (shape 1 p) 4 := by
  apply open_transfer (R:=Late4.widthAt) (S:=Late4.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Late4.dimensions ht) _ Late4.valid hp hq h
  intro t
  linarith only [Late4.proportion t]

lemma Early5a.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (0:ℝ) (1/12)) : Published (shape 1 p) 5 := by
  apply open_transfer (R:=Early5a.widthAt) (S:=Early5a.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Early5a.dimensions ht) _ Early5a.valid hp hq h
  intro t
  linarith only [Early5a.proportion t]

lemma Early5b.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (1/12:ℝ) (1/5)) : Published (shape 1 p) 5 := by
  apply open_transfer (R:=Early5b.widthAt) (S:=Early5b.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Early5b.dimensions ht) _ Early5b.valid hp hq h
  intro t
  linarith only [Early5b.proportion t]

lemma Cross5.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (1/5:ℝ) (9/20)) : Published (shape 1 p) 5 := by
  apply open_transfer (R:=Cross5.widthAt) (S:=Cross5.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Cross5.dimensions ht) _ Cross5.valid hp hq h
  intro t
  linarith only [Cross5.proportion t]

lemma Late5.range {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (h : p ∈ Icc (3/5:ℝ) (1)) : Published (shape 1 p) 5 := by
  apply open_transfer (R:=Late5.widthAt) (S:=Late5.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Late5.dimensions ht) _ Late5.valid hp hq h
  intro t
  linarith only [Late5.proportion t]

theorem three_range {p : ℝ} (hp : 0 < p) (hq : p < 1) : Published (shape 1 p) 3 := by
  rcases le_total p (9/20) with h|h
  · exact Early3.range hp hq ⟨hp.le,h⟩
  rcases le_total p (3/5) with k|k
  · exact mid3 ⟨h,k⟩
  rcases le_total p (7/8) with l|l
  · exact High3a.range hp hq ⟨k,l⟩
  exact High3b.range hp hq ⟨l,hq.le⟩

theorem four_range {p : ℝ} (hp : 0 < p) (hq : p < 1) : Published (shape 1 p) 4 := by
  rcases le_total p (1/4) with h|h
  · exact Early4.range hp hq ⟨hp.le,h⟩
  rcases le_total p (9/20) with k|k
  · exact Cross4.range hp hq ⟨h,k⟩
  rcases le_total p (3/5) with l|l
  · exact mid4 ⟨k,l⟩
  exact Late4.range hp hq ⟨l,hq.le⟩

theorem five_range {p : ℝ} (hp : 0 < p) (hq : p < 1) : Published (shape 1 p) 5 := by
  rcases le_total p (1/12) with h|h
  · exact Early5a.range hp hq ⟨hp.le,h⟩
  rcases le_total p (1/5) with k|k
  · exact Early5b.range hp hq ⟨h,k⟩
  rcases le_total p (9/20) with l|l
  · exact Cross5.range hp hq ⟨k,l⟩
  rcases le_total p (3/5) with j|j
  · exact mid5 ⟨l,j⟩
  exact Late5.range hp hq ⟨j,hq.le⟩

theorem all_bevels {p : ℝ} (hp : 0 < p) (hq : p < 1) (n : ℕ) (hn : 3 ≤ n) :
    Published (shape 1 p) n :=
  counts hp hq (three_range hp hq) (four_range hp hq) (five_range hp hq) n hn

theorem bevel_images {p : ℝ} (hp : 0 < p) (hq : p < 1) (o r s : E)
    (hd : det 0 r s ≠ 0) :
    let K := hull5 o (o+r) (o+r+p • s) (o+p • r+s) (o+s)
    IsPentagon K ∧ ∀ n : ℕ, 3 ≤ n →
      OMA.S_finance_convex_body_complete_mixability.CompletelyMixable n
        (OMA.S_finance_convex_body_complete_mixability.uniformOn K) := by
  refine ⟨image_pent hp hq o r s hd,?_⟩
  intro n hn
  have he := push (all_bevels hp hq n hn) hd o
  rw [frame_body] at he
  exact he

end PentMix.Table.Param
