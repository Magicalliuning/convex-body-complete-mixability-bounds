import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_90 : Bi.eq (aggregate packet.w packet.key (.inl 90))
    (times (detP geom (packet.T 90)) (packet.charge 90)) = true := by decide +kernel
theorem amounts_91 : Bi.eq (aggregate packet.w packet.key (.inl 91))
    (times (detP geom (packet.T 91)) (packet.charge 91)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
