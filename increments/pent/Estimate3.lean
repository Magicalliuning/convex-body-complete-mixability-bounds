import PivotControl
import Bound3
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local.P3

set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

lemma close {p : Verts} (h : Box p) : Close (nodes p) sample := by
  intro j
  fin_cases j
  · change Near (nodes p 0) (sample 0) (1/10^7) ∧ Small (sample 0)
    rw [node0,sample0]
    rw [← base0]
    exact ⟨h.node 0,smallPoint 0⟩
  · change Near (nodes p 1) (sample 1) (1/10^7) ∧ Small (sample 1)
    rw [node1,sample1]
    rw [← base1]
    exact ⟨h.node 1,smallPoint 1⟩
  · change Near (nodes p 2) (sample 2) (1/10^7) ∧ Small (sample 2)
    rw [node2,sample2]
    rw [← base2]
    exact ⟨h.node 2,smallPoint 2⟩
  · change Near (nodes p 3) (sample 3) (1/10^7) ∧ Small (sample 3)
    rw [node3,sample3]
    rw [← base3]
    exact ⟨h.node 3,smallPoint 3⟩
  · change Near (nodes p 4) (sample 4) (1/10^7) ∧ Small (sample 4)
    rw [node4,sample4]
    rw [← base4]
    exact ⟨h.node 4,smallPoint 4⟩
  · change Near (nodes p 5) (sample 5) (1/10^7) ∧ Small (sample 5)
    rw [node5,sample5]
    constructor
    · intro i
      have hg := abs_le.mp (h.2 i)
      have h0 := abs_le.mp (h.1 0 i)
      have h2 := abs_le.mp (h.1 2 i)
      rw [abs_le]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
        norm_num [fixedG,base0,base1,base2,base3,base4,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x,PiLp.sub_apply,PiLp.smul_apply] at hg h0 h2 ⊢ <;>
        constructor <;> linarith only [hg,h0,h2]
    intro i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num
  · change Near (nodes p 6) (sample 6) (1/10^7) ∧ Small (sample 6)
    rw [node6,sample6]
    constructor
    · intro i
      have hg := abs_le.mp (h.2 i)
      have h1 := abs_le.mp (h.1 1 i)
      have h3 := abs_le.mp (h.1 3 i)
      rw [abs_le]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
        norm_num [fixedG,base0,base1,base2,base3,base4,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x,PiLp.sub_apply,PiLp.smul_apply] at hg h1 h3 ⊢ <;>
        constructor <;> linarith only [hg,h1,h3]
    intro i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num
  · change Near (nodes p 7) (sample 7) (1/10^7) ∧ Small (sample 7)
    rw [node7,sample7]
    constructor
    · intro i
      have hg := abs_le.mp (h.2 i)
      have h1 := abs_le.mp (h.1 1 i)
      have h4 := abs_le.mp (h.1 4 i)
      rw [abs_le]
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
        norm_num [fixedG,base0,base1,base2,base3,base4,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x,PiLp.sub_apply,PiLp.smul_apply] at hg h1 h4 ⊢ <;>
        constructor <;> linarith only [hg,h1,h4]
    intro i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> norm_num

lemma members {p : Verts} (h : Box p) (i : Fin 8) : nodes p i ∈ region p := by
  have hp := h.order
  have hc := close h
  fin_cases i
  · exact hp.cycle.mem
  · exact hp.cycle.next.mem
  · exact hp.cycle.next.next.mem
  · exact hp.cycle.next.next.next.mem
  · exact hp.cycle.next.next.next.next.mem
  · refine inner hp hp.cycle.mem hp.cycle.next.mem hp.cycle.next.next.mem hp.abc
      (close_pos hc 0 1 5 ?_) (close_pos hc 1 2 5 ?_) (close_pos hc 2 0 5 ?_)
    all_goals norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
  · refine inner hp hp.cycle.mem hp.cycle.next.mem hp.cycle.next.next.next.mem hp.abd
      (close_pos hc 0 1 6 ?_) (close_pos hc 1 3 6 ?_) (close_pos hc 3 0 6 ?_)
    all_goals norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]
  · refine inner hp hp.cycle.mem hp.cycle.next.mem hp.cycle.next.next.next.mem hp.abd
      (close_pos hc 0 1 7 ?_) (close_pos hc 1 3 7 ?_) (close_pos hc 3 0 7 ?_)
    all_goals norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x]

theorem exact_mix {p : Verts} (h : Box p) : Mix (region p) 3 := by
  have hp := h.order
  have hd := close h
  have he := regular hd
  have hx0 := close_ne hd 1 0 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x])
  have hx1 := close_ne hd 1 2 3 (by norm_num [det,Five.Sample.a,Five.Sample.b,Five.Sample.c,Five.Sample.d,Five.Sample.x])
  apply mix_pinned hp.isPentagon hp.cycle hx0 hx1 h.pivot3
  intro F hf hv
  by_contra! hneg
  have hz := rigid hd _ (impose p (members h) he F hf hv hneg.le)
  obtain ⟨rev,basezero,g0,g1⟩ := hf
  change boundary F (nodes p 0) (nodes p 1) (nodes p 2) (nodes p 3) (nodes p 4) < 0 at hneg
  have b04 : F (nodes p 0) (nodes p 4) = 0 := congrFun hz 2
  have b34 : F (nodes p 3) (nodes p 4) = 0 := congrFun hz 6
  unfold boundary at hneg
  have t0 : F (nodes p 0) (nodes p 1) = 0 := by rw [rev,basezero,neg_zero]
  have t1 : F (nodes p 1) (nodes p 2) = 0 := basezero _
  have t2 : F (nodes p 2) (nodes p 3) = 0 := g1
  have t3 : F (nodes p 3) (nodes p 4) = 0 := b34
  have t4 : F (nodes p 4) (nodes p 0) = 0 := by rw [rev,b04,neg_zero]
  linarith only [hneg,t0,t1,t2,t3,t4]

end PentMix.Table.Local.P3
