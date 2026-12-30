import CornerAllData

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts_60 : Bi.eq (aggregate packet.w packet.key (.inl 60))
    (times (detP geom (packet.T 60)) (packet.charge 60)) = true := by decide +kernel
theorem amounts_61 : Bi.eq (aggregate packet.w packet.key (.inl 61))
    (times (detP geom (packet.T 61)) (packet.charge 61)) = true := by decide +kernel
theorem amounts_62 : Bi.eq (aggregate packet.w packet.key (.inl 62))
    (times (detP geom (packet.T 62)) (packet.charge 62)) = true := by decide +kernel
theorem amounts_63 : Bi.eq (aggregate packet.w packet.key (.inl 63))
    (times (detP geom (packet.T 63)) (packet.charge 63)) = true := by decide +kernel
theorem amounts_64 : Bi.eq (aggregate packet.w packet.key (.inl 64))
    (times (detP geom (packet.T 64)) (packet.charge 64)) = true := by decide +kernel
theorem amounts_65 : Bi.eq (aggregate packet.w packet.key (.inl 65))
    (times (detP geom (packet.T 65)) (packet.charge 65)) = true := by decide +kernel
theorem amounts_66 : Bi.eq (aggregate packet.w packet.key (.inl 66))
    (times (detP geom (packet.T 66)) (packet.charge 66)) = true := by decide +kernel
theorem amounts_67 : Bi.eq (aggregate packet.w packet.key (.inl 67))
    (times (detP geom (packet.T 67)) (packet.charge 67)) = true := by decide +kernel
theorem amounts_68 : Bi.eq (aggregate packet.w packet.key (.inl 68))
    (times (detP geom (packet.T 68)) (packet.charge 68)) = true := by decide +kernel
theorem amounts_69 : Bi.eq (aggregate packet.w packet.key (.inl 69))
    (times (detP geom (packet.T 69)) (packet.charge 69)) = true := by decide +kernel

end PentMix.Table.Param.Corner.CornerAll
