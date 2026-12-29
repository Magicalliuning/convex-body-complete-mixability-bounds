import Mid3
import Mid4
import Mid5
import BevelTransport

/- A full interval of clipped squares, all copy counts and all
invertible affine images. -/
noncomputable section
open MeasureTheory Set
namespace PentMix.Table.Param
open Normalize
variable {p : ℝ}

theorem mid3 (h : p ∈ Icc (9/20:ℝ) (3/5)) : Published (shape 1 p) 3 := by
  apply chart_transfer (R:=Mid3.widthAt) (S:=Mid3.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Mid3.dimensions ht) _ Mid3.valid
    (by linarith only [h.1]) (by linarith only [h.2]) h
  intro t
  linarith only [Mid3.proportion t]

theorem mid4 (h : p ∈ Icc (9/20:ℝ) (3/5)) : Published (shape 1 p) 4 := by
  apply chart_transfer (R:=Mid4.widthAt) (S:=Mid4.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Mid4.dimensions ht) _ Mid4.valid
    (by linarith only [h.1]) (by linarith only [h.2]) h
  intro t
  linarith only [Mid4.proportion t]

theorem mid5 (h : p ∈ Icc (9/20:ℝ) (3/5)) : Published (shape 1 p) 5 := by
  apply chart_transfer (R:=Mid5.widthAt) (S:=Mid5.cutAt) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ht => Mid5.dimensions ht) _ Mid5.valid
    (by linarith only [h.1]) (by linarith only [h.2]) h
  intro t
  linarith only [Mid5.proportion t]

theorem mid_all (h : p ∈ Icc (9/20:ℝ) (3/5)) (n : ℕ) (hn : 3 ≤ n) :
    Published (shape 1 p) n :=
  counts (by linarith only [h.1]) (by linarith only [h.2]) (mid3 h) (mid4 h) (mid5 h) n hn

lemma frame_body (p : ℝ) (o r s : E) :
    frame o r s '' shape 1 p =
    hull5 o (o+r) (o+r+p • s) (o+p • r+s) (o+s) := by
  unfold shape O B C D E₀
  rw [frame_hull5]
  simp only [frame_xy,zero_smul,one_smul,add_zero]

theorem mid_images (h : p ∈ Icc (9/20:ℝ) (3/5)) (o r s : E)
    (hd : det 0 r s ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    Published (hull5 o (o+r) (o+r+p • s) (o+p • r+s) (o+s)) n := by
  rw [← frame_body]
  exact push (mid_all h n hn) hd o

end PentMix.Table.Param
