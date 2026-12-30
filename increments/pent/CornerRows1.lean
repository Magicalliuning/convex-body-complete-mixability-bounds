import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_10 : Bi.eq (aggregate packet.w packet.key (.inl 10))
    (times (detP geom (packet.T 10)) (packet.charge 10)) = true := by decide +kernel
theorem amounts_11 : Bi.eq (aggregate packet.w packet.key (.inl 11))
    (times (detP geom (packet.T 11)) (packet.charge 11)) = true := by decide +kernel
theorem amounts_12 : Bi.eq (aggregate packet.w packet.key (.inl 12))
    (times (detP geom (packet.T 12)) (packet.charge 12)) = true := by decide +kernel
theorem amounts_13 : Bi.eq (aggregate packet.w packet.key (.inl 13))
    (times (detP geom (packet.T 13)) (packet.charge 13)) = true := by decide +kernel
theorem amounts_14 : Bi.eq (aggregate packet.w packet.key (.inl 14))
    (times (detP geom (packet.T 14)) (packet.charge 14)) = true := by decide +kernel
theorem amounts_15 : Bi.eq (aggregate packet.w packet.key (.inl 15))
    (times (detP geom (packet.T 15)) (packet.charge 15)) = true := by decide +kernel
theorem amounts_16 : Bi.eq (aggregate packet.w packet.key (.inl 16))
    (times (detP geom (packet.T 16)) (packet.charge 16)) = true := by decide +kernel
theorem amounts_17 : Bi.eq (aggregate packet.w packet.key (.inl 17))
    (times (detP geom (packet.T 17)) (packet.charge 17)) = true := by decide +kernel
theorem amounts_18 : Bi.eq (aggregate packet.w packet.key (.inl 18))
    (times (detP geom (packet.T 18)) (packet.charge 18)) = true := by decide +kernel
theorem amounts_19 : Bi.eq (aggregate packet.w packet.key (.inl 19))
    (times (detP geom (packet.T 19)) (packet.charge 19)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
