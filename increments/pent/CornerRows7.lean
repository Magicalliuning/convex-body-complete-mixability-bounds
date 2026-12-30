import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_70 : Bi.eq (aggregate packet.w packet.key (.inl 70))
    (times (detP geom (packet.T 70)) (packet.charge 70)) = true := by decide +kernel
theorem amounts_71 : Bi.eq (aggregate packet.w packet.key (.inl 71))
    (times (detP geom (packet.T 71)) (packet.charge 71)) = true := by decide +kernel
theorem amounts_72 : Bi.eq (aggregate packet.w packet.key (.inl 72))
    (times (detP geom (packet.T 72)) (packet.charge 72)) = true := by decide +kernel
theorem amounts_73 : Bi.eq (aggregate packet.w packet.key (.inl 73))
    (times (detP geom (packet.T 73)) (packet.charge 73)) = true := by decide +kernel
theorem amounts_74 : Bi.eq (aggregate packet.w packet.key (.inl 74))
    (times (detP geom (packet.T 74)) (packet.charge 74)) = true := by decide +kernel
theorem amounts_75 : Bi.eq (aggregate packet.w packet.key (.inl 75))
    (times (detP geom (packet.T 75)) (packet.charge 75)) = true := by decide +kernel
theorem amounts_76 : Bi.eq (aggregate packet.w packet.key (.inl 76))
    (times (detP geom (packet.T 76)) (packet.charge 76)) = true := by decide +kernel
theorem amounts_77 : Bi.eq (aggregate packet.w packet.key (.inl 77))
    (times (detP geom (packet.T 77)) (packet.charge 77)) = true := by decide +kernel
theorem amounts_78 : Bi.eq (aggregate packet.w packet.key (.inl 78))
    (times (detP geom (packet.T 78)) (packet.charge 78)) = true := by decide +kernel
theorem amounts_79 : Bi.eq (aggregate packet.w packet.key (.inl 79))
    (times (detP geom (packet.T 79)) (packet.charge 79)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
