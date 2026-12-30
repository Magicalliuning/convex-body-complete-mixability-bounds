import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_80 : Bi.eq (aggregate packet.w packet.key (.inl 80))
    (times (detP geom (packet.T 80)) (packet.charge 80)) = true := by decide +kernel
theorem amounts_81 : Bi.eq (aggregate packet.w packet.key (.inl 81))
    (times (detP geom (packet.T 81)) (packet.charge 81)) = true := by decide +kernel
theorem amounts_82 : Bi.eq (aggregate packet.w packet.key (.inl 82))
    (times (detP geom (packet.T 82)) (packet.charge 82)) = true := by decide +kernel
theorem amounts_83 : Bi.eq (aggregate packet.w packet.key (.inl 83))
    (times (detP geom (packet.T 83)) (packet.charge 83)) = true := by decide +kernel
theorem amounts_84 : Bi.eq (aggregate packet.w packet.key (.inl 84))
    (times (detP geom (packet.T 84)) (packet.charge 84)) = true := by decide +kernel
theorem amounts_85 : Bi.eq (aggregate packet.w packet.key (.inl 85))
    (times (detP geom (packet.T 85)) (packet.charge 85)) = true := by decide +kernel
theorem amounts_86 : Bi.eq (aggregate packet.w packet.key (.inl 86))
    (times (detP geom (packet.T 86)) (packet.charge 86)) = true := by decide +kernel
theorem amounts_87 : Bi.eq (aggregate packet.w packet.key (.inl 87))
    (times (detP geom (packet.T 87)) (packet.charge 87)) = true := by decide +kernel
theorem amounts_88 : Bi.eq (aggregate packet.w packet.key (.inl 88))
    (times (detP geom (packet.T 88)) (packet.charge 88)) = true := by decide +kernel
theorem amounts_89 : Bi.eq (aggregate packet.w packet.key (.inl 89))
    (times (detP geom (packet.T 89)) (packet.charge 89)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
