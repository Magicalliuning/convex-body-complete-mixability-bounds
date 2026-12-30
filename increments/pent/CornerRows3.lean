import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_30 : Bi.eq (aggregate packet.w packet.key (.inl 30))
    (times (detP geom (packet.T 30)) (packet.charge 30)) = true := by decide +kernel
theorem amounts_31 : Bi.eq (aggregate packet.w packet.key (.inl 31))
    (times (detP geom (packet.T 31)) (packet.charge 31)) = true := by decide +kernel
theorem amounts_32 : Bi.eq (aggregate packet.w packet.key (.inl 32))
    (times (detP geom (packet.T 32)) (packet.charge 32)) = true := by decide +kernel
theorem amounts_33 : Bi.eq (aggregate packet.w packet.key (.inl 33))
    (times (detP geom (packet.T 33)) (packet.charge 33)) = true := by decide +kernel
theorem amounts_34 : Bi.eq (aggregate packet.w packet.key (.inl 34))
    (times (detP geom (packet.T 34)) (packet.charge 34)) = true := by decide +kernel
theorem amounts_35 : Bi.eq (aggregate packet.w packet.key (.inl 35))
    (times (detP geom (packet.T 35)) (packet.charge 35)) = true := by decide +kernel
theorem amounts_36 : Bi.eq (aggregate packet.w packet.key (.inl 36))
    (times (detP geom (packet.T 36)) (packet.charge 36)) = true := by decide +kernel
theorem amounts_37 : Bi.eq (aggregate packet.w packet.key (.inl 37))
    (times (detP geom (packet.T 37)) (packet.charge 37)) = true := by decide +kernel
theorem amounts_38 : Bi.eq (aggregate packet.w packet.key (.inl 38))
    (times (detP geom (packet.T 38)) (packet.charge 38)) = true := by decide +kernel
theorem amounts_39 : Bi.eq (aggregate packet.w packet.key (.inl 39))
    (times (detP geom (packet.T 39)) (packet.charge 39)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
