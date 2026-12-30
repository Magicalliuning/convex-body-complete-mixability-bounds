import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_0 : Bi.eq (aggregate packet.w packet.key (.inl 0))
    (times (detP geom (packet.T 0)) (packet.charge 0)) = true := by decide +kernel
theorem amounts_1 : Bi.eq (aggregate packet.w packet.key (.inl 1))
    (times (detP geom (packet.T 1)) (packet.charge 1)) = true := by decide +kernel
theorem amounts_2 : Bi.eq (aggregate packet.w packet.key (.inl 2))
    (times (detP geom (packet.T 2)) (packet.charge 2)) = true := by decide +kernel
theorem amounts_3 : Bi.eq (aggregate packet.w packet.key (.inl 3))
    (times (detP geom (packet.T 3)) (packet.charge 3)) = true := by decide +kernel
theorem amounts_4 : Bi.eq (aggregate packet.w packet.key (.inl 4))
    (times (detP geom (packet.T 4)) (packet.charge 4)) = true := by decide +kernel
theorem amounts_5 : Bi.eq (aggregate packet.w packet.key (.inl 5))
    (times (detP geom (packet.T 5)) (packet.charge 5)) = true := by decide +kernel
theorem amounts_6 : Bi.eq (aggregate packet.w packet.key (.inl 6))
    (times (detP geom (packet.T 6)) (packet.charge 6)) = true := by decide +kernel
theorem amounts_7 : Bi.eq (aggregate packet.w packet.key (.inl 7))
    (times (detP geom (packet.T 7)) (packet.charge 7)) = true := by decide +kernel
theorem amounts_8 : Bi.eq (aggregate packet.w packet.key (.inl 8))
    (times (detP geom (packet.T 8)) (packet.charge 8)) = true := by decide +kernel
theorem amounts_9 : Bi.eq (aggregate packet.w packet.key (.inl 9))
    (times (detP geom (packet.T 9)) (packet.charge 9)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
