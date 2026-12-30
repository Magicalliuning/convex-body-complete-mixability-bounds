import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_50 : Bi.eq (aggregate packet.w packet.key (.inl 50))
    (times (detP geom (packet.T 50)) (packet.charge 50)) = true := by decide +kernel
theorem amounts_51 : Bi.eq (aggregate packet.w packet.key (.inl 51))
    (times (detP geom (packet.T 51)) (packet.charge 51)) = true := by decide +kernel
theorem amounts_52 : Bi.eq (aggregate packet.w packet.key (.inl 52))
    (times (detP geom (packet.T 52)) (packet.charge 52)) = true := by decide +kernel
theorem amounts_53 : Bi.eq (aggregate packet.w packet.key (.inl 53))
    (times (detP geom (packet.T 53)) (packet.charge 53)) = true := by decide +kernel
theorem amounts_54 : Bi.eq (aggregate packet.w packet.key (.inl 54))
    (times (detP geom (packet.T 54)) (packet.charge 54)) = true := by decide +kernel
theorem amounts_55 : Bi.eq (aggregate packet.w packet.key (.inl 55))
    (times (detP geom (packet.T 55)) (packet.charge 55)) = true := by decide +kernel
theorem amounts_56 : Bi.eq (aggregate packet.w packet.key (.inl 56))
    (times (detP geom (packet.T 56)) (packet.charge 56)) = true := by decide +kernel
theorem amounts_57 : Bi.eq (aggregate packet.w packet.key (.inl 57))
    (times (detP geom (packet.T 57)) (packet.charge 57)) = true := by decide +kernel
theorem amounts_58 : Bi.eq (aggregate packet.w packet.key (.inl 58))
    (times (detP geom (packet.T 58)) (packet.charge 58)) = true := by decide +kernel
theorem amounts_59 : Bi.eq (aggregate packet.w packet.key (.inl 59))
    (times (detP geom (packet.T 59)) (packet.charge 59)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
