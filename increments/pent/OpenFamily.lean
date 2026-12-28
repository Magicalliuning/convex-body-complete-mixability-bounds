import Join3
import Join4
import Join5

/- A single neighborhood works for all copy counts simultaneously. -/
noncomputable section
open Set Filter Topology
namespace PentMix.Table.Local

theorem near_all : ∀ᶠ p in 𝓝 point, IsPentagon (region p) ∧
    ∀ n : ℕ, 3 ≤ n → Published (region p) n := by
  filter_upwards [near_positive,P3.local_result,P4.local_result,P5.local_result] with p hp h3 h4 h5
  exact ⟨hp.isPentagon,fun n hn => (published_iff hp.isPentagon n).mpr
    ((mix_all_iff (region p)).mpr ⟨h3,h4,h5⟩ n hn)⟩

theorem open_family : ∃ ε : ℝ, 0 < ε ∧ ∀ p : Verts, dist p point < ε →
    IsPentagon (region p) ∧ ∀ n : ℕ, 3 ≤ n → Published (region p) n := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp near_all
  exact ⟨ε,hε,fun p hp => he hp⟩

theorem residual :
    ∃ ε : ℝ, 0 < ε ∧ (AllPentagons ↔
      ∀ (p : Verts), positive p → ε ≤ dist p point →
        Mix (region p) 3 ∧ (¬ Level.HasCuts (region p) → Mix (region p) 4) ∧
        (UncoveredFive (region p) → Mix (region p) 5)) := by
  obtain ⟨ε,hε,ht⟩ := open_family
  refine ⟨ε,hε,?_⟩
  rw [Level.reduced]
  constructor
  · exact fun h p hp _ => h _ hp.isPentagon
  intro h P hp
  obtain ⟨a,b,c,d,e,hc⟩ := exists_cycle hp
  let p : Verts := ![a,b,c,d,e]
  have hpos : positive p :=
    ⟨hc.abc,hc.abd,hc.abe,hc.acd,hc.ace,hc.ade,hc.bcd,hc.bce,hc.bde,hc.cde⟩
  have he : region p = P := by
    change convexHull ℝ {a,b,c,d,e} = P
    rw [← hc.vertices,hp.hull]
  rw [← he]
  rcases lt_or_ge (dist p point) ε with hi | hi
  · have hs := (ht p hi).2
    have hm (n : ℕ) (hn : 3 ≤ n) := (published_iff hpos.isPentagon n).mp (hs n hn)
    exact ⟨hm 3 le_rfl,fun _ => hm 4 (by decide),fun _ => hm 5 (by decide)⟩
  exact h p hpos hi

end PentMix.Table.Local
