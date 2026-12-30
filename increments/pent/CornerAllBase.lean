import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem sound : Sound geom := by constructor <;> decide +kernel
theorem fits : Fits geom sRange rRange := by constructor <;> decide +kernel
theorem positive : Bi.pp (packet.w packet.witness) = true := by decide +kernel
theorem nonneg : ∀ i, Bi.nn (packet.w i) = true := by decide +kernel
theorem okA : ∀ i, goodColumn (packet.A i) = true := by decide +kernel
theorem okB : ∀ i, goodColumn (packet.B i) = true := by decide +kernel
theorem okC : ∀ i, goodColumn (packet.C i) = true := by decide +kernel
theorem rows : ∀ i j, SkewFiveFast.isPerm3 (packet.T (packet.slot i j))
    (packet.A i j,packet.B i j,packet.C i j) = true := by decide +kernel
theorem goal_nn : Bi.nn packet.goal = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
