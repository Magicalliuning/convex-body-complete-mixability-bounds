import TripleDual

/- Splitting one uniform square entry into two uniform entries. The
four half-size copies occur in antipodal pairs with the prescribed sum. -/
noncomputable section
open MeasureTheory Set CentralInterval SquareFan
namespace ParaShell

def left (x : ℝ) := pos (1/2) (1/2) x
def right (x : ℝ) := pos (-1/2) (1/2) x

def halvesSum (f : ℝ → ℝ) (x : ℝ) := f (left x) + f (right x)
def fourTiles (F : Plane → ℝ) (x : Plane) :=
  halvesSum (fun s => halvesSum (row F s) x.2) x.1

variable {F G : Plane → ℝ} {f : ℝ → ℝ}

lemma U_halves (hf : Continuous f) : U (halvesSum f) = 2 * U f := by
  have h₁ := U_shift (by norm_num : (0:ℝ)<1/2) (1/2) f
  have h₂ := U_shift (by norm_num : (0:ℝ)<1/2) (-1/2) f
  rw [show -(1/2:ℝ)-1/2= -1 by norm_num,show -(1/2:ℝ)+1/2=0 by norm_num] at h₁
  rw [show -(-1/2:ℝ)-1/2=0 by norm_num,show -(-1/2:ℝ)+1/2=1 by norm_num] at h₂
  unfold halvesSum left right
  rw [U_add (f := fun x => f (pos (1/2) (1/2) x)) (g := fun x => f (pos (-1/2) (1/2) x))
    (by unfold pos; fun_prop) (by unfold pos; fun_prop), U_mass f]
  linarith only [h₁,h₂,intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-1) 0) (hf.intervalIntegrable 0 1)]

lemma av_tiles (hc : Continuous F) : av (fourTiles F) = 4*av F := by
  have hv := V_c hc
  have e (s : ℝ) : V (fourTiles F) s = 2 * halvesSum (V F) s := by
    change U (fun y => halvesSum (row F (left s)) y + halvesSum (row F (right s)) y) = _
    have hh (a : ℝ) : Continuous (halvesSum (row F a)) := by
      unfold halvesSum left right pos row
      fun_prop
    rw [U_add (hh _) (hh _), U_halves (row_c hc _), U_halves (row_c hc _)]
    unfold halvesSum V
    ring
  rw [av,funext e,U_mul,U_halves hv,av]
  ring

lemma av_add (hf : Continuous F) (hg : Continuous G) :
    av (fun a => F a + G a) = av F + av G := by
  rw [av_eq (by fun_prop),av_eq hf,av_eq hg,integral_add (square_int hf) (square_int hg)]

lemma av_const (c : ℝ) : av (fun _ => c) = c := by
  change U (fun _ => U (fun _ => c)) = c
  rw [U_const,U_const]

lemma av_nonneg (h : ∀ x ∈ Q, 0 ≤ F x) : 0 ≤ av F :=
  U_nonneg (fun s hs => U_nonneg (fun z hz => h (s,z) ⟨hs,hz⟩))

lemma av_neg (F : Plane → ℝ) : av (fun x => F (-x)) = av F := by
  change U (fun s => U (fun z => F (-s,-z))) = U (fun s => U (fun z => F (s,z)))
  have e (s : ℝ) : U (fun z => F (-s,-z)) = U (fun z => F (-s,z)) := U_flip (fun z => F (-s,z))
  simp_rw [e]
  exact U_flip (fun s => U (fun z => F (s,z)))

def doubled (F : Plane → ℝ) (x : Plane) := 2*F x + 1/2*fourTiles F x

lemma tiles_c (hc : Continuous F) : Continuous (fourTiles F) := by
  unfold fourTiles halvesSum row left right pos
  fun_prop

lemma doubled_c (hc : Continuous F) : Continuous (doubled F) := by
  have := tiles_c hc
  unfold doubled
  fun_prop

lemma av_doubled (hc : Continuous F) : av (doubled F) = 4*av F := by
  have ht := tiles_c hc
  unfold doubled
  rw [av_add (F := fun x => 2*F x) (G := fun x => 1/2*fourTiles F x)
    (by fun_prop) (by fun_prop),av_mul,av_mul,av_tiles hc]
  ring

lemma tiles_test {w : Plane} {a : ℝ} (hw : w ∈ Q)
    (h : ∀ y ∈ Q, ∀ z ∈ Q, y+z=w → 0 ≤ a + F y + F z) :
    0 ≤ a + 1/2*fourTiles F w := by
  have hl {s : ℝ} (hs : s ∈ J) : left s ∈ J :=
    pos_mem (by norm_num) (by norm_num) hs
  have hr {s : ℝ} (hs : s ∈ J) : right s ∈ J :=
    pos_mem (by norm_num) (by norm_num) hs
  have h₁ := h (left w.1,left w.2) ⟨hl hw.1,hl hw.2⟩
    (right w.1,right w.2) ⟨hr hw.1,hr hw.2⟩ (by ext <;> simp [left,right,pos] <;> ring)
  have h₂ := h (left w.1,right w.2) ⟨hl hw.1,hr hw.2⟩
    (right w.1,left w.2) ⟨hr hw.1,hl hw.2⟩ (by ext <;> simp [left,right,pos] <;> ring)
  unfold fourTiles halvesSum row
  linarith only [h₁,h₂]

end ParaShell
