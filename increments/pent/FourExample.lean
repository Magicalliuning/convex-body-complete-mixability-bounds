import FourCuts
import Unequal

noncomputable section
open Set
namespace PentMix.Table.Five.Sample
open Level

def j := V (2/3) 0
def k' := V (38/15) (7/15)

lemma edgeJ : j ∈ segment ℝ c d := by
  refine ⟨7/9,2/9,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  fin_cases i <;> norm_num [j,c,d,PiLp.add_apply,PiLp.smul_apply]

lemma edgeK : k' ∈ segment ℝ d x := by
  refine ⟨8/15,7/15,by norm_num,by norm_num,by norm_num,?_⟩
  ext i
  fin_cases i <;> norm_num [k',d,x,PiLp.add_apply,PiLp.smul_apply]

lemma frame4 : Board K (4 • centroid K) b j k' a := by
  have h := ordered.cycle
  have hc : Convex ℝ K := ordered.isPentagon.2.1
  refine ⟨ordered.isPentagon,h.next.mem,hc.segment_subset h.next.next.mem h.next.next.next.mem edgeJ,
    hc.segment_subset h.next.next.next.mem h.next.next.next.next.mem edgeK,h.mem,?_,?_,?_,?_,?_⟩
  · rw [mean,← Nat.cast_smul_eq_nsmul ℝ]
    ext i
    fin_cases i <;> norm_num [a,b,j,k',PiLp.add_apply,PiLp.smul_apply]
  all_goals norm_num [det,a,b,j,k']

lemma pairAC : Opposite b j k' a c x (7/10) := by
  refine ⟨8/15,1/6,0,by norm_num,.inr (.inl ?_),.inr ⟨by norm_num,4/5,?_,?_⟩,
    .inl ⟨?_,rfl⟩,by norm_num⟩
  · refine ⟨23/143,by constructor <;> norm_num,111/143,by constructor <;> norm_num,?_⟩
    ext i
    fin_cases i <;> norm_num [blend,a,b,c,x,j,k',PiLp.add_apply,PiLp.smul_apply]
  · refine ⟨by constructor <;> norm_num,.inr (.inr (.inl (.inr (.inr ?_))))⟩
    refine ⟨277/286,by constructor <;> norm_num,255/286,by constructor <;> norm_num,?_⟩
    ext i
    fin_cases i <;> norm_num [blend,a,b,c,j,k',PiLp.add_apply,PiLp.smul_apply]
  all_goals norm_num [det,a,b,c,x,j,k']

lemma pairBD : Opposite j k' a b d a (49/27) := by
  refine ⟨0,49/27,0,le_rfl,.inl rfl,.inr ⟨by norm_num,3/5,?_,?_⟩,
    .inl ⟨?_,rfl⟩,by norm_num⟩
  · refine ⟨by constructor <;> norm_num,.inr (.inr (.inr (.inl ?_)))⟩
    refine ⟨1383/1430,by constructor <;> norm_num,129/143,by constructor <;> norm_num,?_⟩
    ext i
    fin_cases i <;> norm_num [blend,a,b,d,j,k',PiLp.add_apply,PiLp.smul_apply]
  all_goals norm_num [det,a,b,d,j,k']

theorem cuts : HasCuts K := by
  refine ⟨c,d,x,a,b,j,k',a,7/10,49/27,ordered.cycle.next.next,frame4,
    edgeJ,edgeK,right_mem_segment ℝ x a,pairAC,pairBD,?_⟩
  norm_num [twice,det,a,b,c,d,x]

theorem four_and_five : Published K 4 ∧ Published K 5 := ⟨cuts.published,result.2.2⟩

theorem only_three :
    (∀ n : ℕ, 3 ≤ n → Published K n) ↔ Published K 3 := by
  simp_rw [published_iff result.1,mix_all_iff]
  exact ⟨And.left,fun h => ⟨h,(published_iff result.1 4).mp four_and_five.1,
    (published_iff result.1 5).mp four_and_five.2⟩⟩

end PentMix.Table.Five.Sample
