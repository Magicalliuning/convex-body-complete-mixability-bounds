import CornerRows0
import CornerRows1
import CornerRows2
import CornerRows3
import CornerRows4
import CornerRows5
import CornerRows6
import CornerRows7
import CornerRows8
import CornerRows9

noncomputable section
open Set MeasureTheory
namespace PentMix.Table.Param.Corner.CornerAll
open Vary Vary.Block Bi
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem amounts : ∀ t, Bi.eq (aggregate packet.w packet.key (.inl t))
    (times (detP geom (packet.T t)) (packet.charge t)) = true := by
  intro t
  fin_cases t
  · exact amounts_0
  · exact amounts_1
  · exact amounts_2
  · exact amounts_3
  · exact amounts_4
  · exact amounts_5
  · exact amounts_6
  · exact amounts_7
  · exact amounts_8
  · exact amounts_9
  · exact amounts_10
  · exact amounts_11
  · exact amounts_12
  · exact amounts_13
  · exact amounts_14
  · exact amounts_15
  · exact amounts_16
  · exact amounts_17
  · exact amounts_18
  · exact amounts_19
  · exact amounts_20
  · exact amounts_21
  · exact amounts_22
  · exact amounts_23
  · exact amounts_24
  · exact amounts_25
  · exact amounts_26
  · exact amounts_27
  · exact amounts_28
  · exact amounts_29
  · exact amounts_30
  · exact amounts_31
  · exact amounts_32
  · exact amounts_33
  · exact amounts_34
  · exact amounts_35
  · exact amounts_36
  · exact amounts_37
  · exact amounts_38
  · exact amounts_39
  · exact amounts_40
  · exact amounts_41
  · exact amounts_42
  · exact amounts_43
  · exact amounts_44
  · exact amounts_45
  · exact amounts_46
  · exact amounts_47
  · exact amounts_48
  · exact amounts_49
  · exact amounts_50
  · exact amounts_51
  · exact amounts_52
  · exact amounts_53
  · exact amounts_54
  · exact amounts_55
  · exact amounts_56
  · exact amounts_57
  · exact amounts_58
  · exact amounts_59
  · exact amounts_60
  · exact amounts_61
  · exact amounts_62
  · exact amounts_63
  · exact amounts_64
  · exact amounts_65
  · exact amounts_66
  · exact amounts_67
  · exact amounts_68
  · exact amounts_69
  · exact amounts_70
  · exact amounts_71
  · exact amounts_72
  · exact amounts_73
  · exact amounts_74
  · exact amounts_75
  · exact amounts_76
  · exact amounts_77
  · exact amounts_78
  · exact amounts_79
  · exact amounts_80
  · exact amounts_81
  · exact amounts_82
  · exact amounts_83
  · exact amounts_84
  · exact amounts_85
  · exact amounts_86
  · exact amounts_87
  · exact amounts_88
  · exact amounts_89
  · exact amounts_90
  · exact amounts_91

end PentMix.Table.Param.Corner.CornerAll
