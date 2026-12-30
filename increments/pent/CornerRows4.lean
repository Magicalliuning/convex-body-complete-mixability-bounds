import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_40 : Bi.eq (aggregate packet.w packet.key (.inl 40))
    (times (detP geom (packet.T 40)) (packet.charge 40)) = true := by decide +kernel
theorem amounts_41 : Bi.eq (aggregate packet.w packet.key (.inl 41))
    (times (detP geom (packet.T 41)) (packet.charge 41)) = true := by decide +kernel
theorem amounts_42 : Bi.eq (aggregate packet.w packet.key (.inl 42))
    (times (detP geom (packet.T 42)) (packet.charge 42)) = true := by decide +kernel
theorem amounts_43 : Bi.eq (aggregate packet.w packet.key (.inl 43))
    (times (detP geom (packet.T 43)) (packet.charge 43)) = true := by decide +kernel
theorem amounts_44 : Bi.eq (aggregate packet.w packet.key (.inl 44))
    (times (detP geom (packet.T 44)) (packet.charge 44)) = true := by decide +kernel
theorem amounts_45 : Bi.eq (aggregate packet.w packet.key (.inl 45))
    (times (detP geom (packet.T 45)) (packet.charge 45)) = true := by decide +kernel
theorem amounts_46 : Bi.eq (aggregate packet.w packet.key (.inl 46))
    (times (detP geom (packet.T 46)) (packet.charge 46)) = true := by decide +kernel
theorem amounts_47 : Bi.eq (aggregate packet.w packet.key (.inl 47))
    (times (detP geom (packet.T 47)) (packet.charge 47)) = true := by decide +kernel
theorem amounts_48 : Bi.eq (aggregate packet.w packet.key (.inl 48))
    (times (detP geom (packet.T 48)) (packet.charge 48)) = true := by decide +kernel
theorem amounts_49 : Bi.eq (aggregate packet.w packet.key (.inl 49))
    (times (detP geom (packet.T 49)) (packet.charge 49)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
