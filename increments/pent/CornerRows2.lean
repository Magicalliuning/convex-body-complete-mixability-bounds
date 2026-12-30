import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_20 : Bi.eq (aggregate packet.w packet.key (.inl 20))
    (times (detP geom (packet.T 20)) (packet.charge 20)) = true := by decide +kernel
theorem amounts_21 : Bi.eq (aggregate packet.w packet.key (.inl 21))
    (times (detP geom (packet.T 21)) (packet.charge 21)) = true := by decide +kernel
theorem amounts_22 : Bi.eq (aggregate packet.w packet.key (.inl 22))
    (times (detP geom (packet.T 22)) (packet.charge 22)) = true := by decide +kernel
theorem amounts_23 : Bi.eq (aggregate packet.w packet.key (.inl 23))
    (times (detP geom (packet.T 23)) (packet.charge 23)) = true := by decide +kernel
theorem amounts_24 : Bi.eq (aggregate packet.w packet.key (.inl 24))
    (times (detP geom (packet.T 24)) (packet.charge 24)) = true := by decide +kernel
theorem amounts_25 : Bi.eq (aggregate packet.w packet.key (.inl 25))
    (times (detP geom (packet.T 25)) (packet.charge 25)) = true := by decide +kernel
theorem amounts_26 : Bi.eq (aggregate packet.w packet.key (.inl 26))
    (times (detP geom (packet.T 26)) (packet.charge 26)) = true := by decide +kernel
theorem amounts_27 : Bi.eq (aggregate packet.w packet.key (.inl 27))
    (times (detP geom (packet.T 27)) (packet.charge 27)) = true := by decide +kernel
theorem amounts_28 : Bi.eq (aggregate packet.w packet.key (.inl 28))
    (times (detP geom (packet.T 28)) (packet.charge 28)) = true := by decide +kernel
theorem amounts_29 : Bi.eq (aggregate packet.w packet.key (.inl 29))
    (times (detP geom (packet.T 29)) (packet.charge 29)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
