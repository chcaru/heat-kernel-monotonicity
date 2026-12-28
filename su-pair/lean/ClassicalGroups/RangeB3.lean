/-
Closed-strip comparisons for sizes 16 through 19, part 3.
-/
import ClassicalGroups.RangeB2

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip

def strip16_7471 : Strip := ⟨16, 19, fixed 7471000, fixed 7769000⟩
def witness16_7471 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 236769, ⟨fixed 1761479, fixed 1609052, fixed 200079, fixed 2525220, fixed 45203, fixed 888174⟩⟩,
    ⟨fixed 420585, ⟨fixed 1625981, fixed 1508486, fixed 221246, fixed 2255778, fixed 62420, fixed 914166⟩⟩,
    ⟨fixed 532201, ⟨fixed 1509840, fixed 1419751, fixed 241776, fixed 2025713, fixed 82719, fixed 960257⟩⟩,
    ⟨fixed 601516, ⟨fixed 1409184, fixed 1340876, fixed 261618, fixed 1827406, fixed 105948, fixed 983478⟩⟩,
    ⟨fixed 650956, ⟨fixed 1321110, fixed 1270304, fixed 280748, fixed 1655160, fixed 131893, fixed 983162⟩⟩,
    ⟨fixed 678477, ⟨fixed 1255054, fixed 1195580, fixed 302530, fixed 1529354, fixed 169279, fixed 993970⟩⟩,
    ⟨fixed 697817, ⟨fixed 1195290, fixed 1129159, fixed 323307, fixed 1417883, fixed 210802, fixed 995695⟩⟩,
    ⟨fixed 711151, ⟨fixed 1140959, fixed 1069729, fixed 343103, fixed 1319146, fixed 255990, fixed 995984⟩⟩,
    ⟨fixed 718775, ⟨fixed 1091352, fixed 1016243, fixed 361954, fixed 1231787, fixed 304364, fixed 995816⟩⟩,
    ⟨fixed 720387, ⟨fixed 1045879, fixed 967850, fixed 379900, fixed 1154642, fixed 355458, fixed 994461⟩⟩,
    ⟨fixed 714021, ⟨fixed 1004044, fixed 923857, fixed 396986, fixed 1086692, fixed 408837, fixed 983230⟩⟩,
    ⟨fixed 683709, ⟨fixed 965427, fixed 883689, fixed 413257, fixed 1027032, fixed 464104, fixed 899968⟩⟩,
    ⟨fixed 516614, ⟨fixed 929670, fixed 846869, fixed 428757, fixed 974853, fixed 520893, fixed 661720⟩⟩], fixed 650956, fixed 601516, ⟨fixed 1321110, fixed 1270304, fixed 280748, fixed 1655160, fixed 131893, fixed 0⟩, ⟨fixed 1409184, fixed 1340876, fixed 261618, fixed 1827406, fixed 105948, fixed 0⟩⟩, ⟨fixed 625790, fixed 1646188, fixed 1195580, fixed 1838153, fixed 42007, fixed 422⟩, fixed 6, fixed 340949⟩
theorem result16_7471 : Covers 16 19 (fixed 7471000).value (fixed 7769000).value :=
  covered strip16_7471 witness16_7471 (by decide +kernel) (by decide)

def strip16_7769 : Strip := ⟨16, 19, fixed 7769000, fixed 7996000⟩
def witness16_7769 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 275955, ⟨fixed 1693913, fixed 1563372, fixed 209430, fixed 2390686, fixed 52193, fixed 847530⟩⟩,
    ⟨fixed 467761, ⟨fixed 1563612, fixed 1465661, fixed 230927, fixed 2131968, fixed 71264, fixed 906110⟩⟩,
    ⟨fixed 571732, ⟨fixed 1451926, fixed 1379446, fixed 251719, fixed 1911241, fixed 93504, fixed 964255⟩⟩,
    ⟨fixed 634832, ⟨fixed 1355131, fixed 1302810, fixed 271769, fixed 1721183, fixed 118717, fixed 986716⟩⟩,
    ⟨fixed 681068, ⟨fixed 1270435, fixed 1234241, fixed 291057, fixed 1556319, fixed 146640, fixed 984347⟩⟩,
    ⟨fixed 705984, ⟨fixed 1206914, fixed 1161638, fixed 312975, fixed 1436516, fixed 186675, fixed 994608⟩⟩,
    ⟨fixed 723289, ⟨fixed 1149442, fixed 1097103, fixed 333838, fixed 1330708, fixed 230798, fixed 995936⟩⟩,
    ⟨fixed 734717, ⟨fixed 1097194, fixed 1039360, fixed 353682, fixed 1237342, fixed 278500, fixed 996068⟩⟩,
    ⟨fixed 740370, ⟨fixed 1049490, fixed 987392, fixed 372549, fixed 1155100, fixed 329273, fixed 995809⟩⟩,
    ⟨fixed 739819, ⟨fixed 1005762, fixed 940373, fixed 390484, fixed 1082835, fixed 382628, fixed 994465⟩⟩,
    ⟨fixed 731080, ⟨fixed 965531, fixed 897629, fixed 407536, fixed 1019533, fixed 438116, fixed 983697⟩⟩,
    ⟨fixed 698505, ⟨fixed 928395, fixed 858602, fixed 423756, fixed 964304, fixed 495342, fixed 900447⟩⟩,
    ⟨fixed 526855, ⟨fixed 894010, fixed 822827, fixed 439190, fixed 916339, fixed 553939, fixed 662899⟩⟩], fixed 681068, fixed 634832, ⟨fixed 1270435, fixed 1234241, fixed 291057, fixed 1556319, fixed 146640, fixed 0⟩, ⟨fixed 1355131, fixed 1302810, fixed 271769, fixed 1721183, fixed 118717, fixed 0⟩⟩, ⟨fixed 601786, fixed 1708897, fixed 1161638, fixed 2042979, fixed 34277, fixed 336⟩, fixed 5, fixed 314976⟩
theorem result16_7769 : Covers 16 19 (fixed 7769000).value (fixed 7996000).value :=
  covered strip16_7769 witness16_7769 (by decide +kernel) (by decide)

def strip16_7996 : Strip := ⟨16, 19, fixed 7996000, fixed 8000000⟩
def witness16_7996 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 312677, ⟨fixed 1645824, fixed 1562590, fixed 209594, fixed 2294440, fixed 50871, fixed 815556⟩⟩,
    ⟨fixed 510012, ⟨fixed 1519223, fixed 1464928, fixed 231096, fixed 2043076, fixed 69444, fixed 902612⟩⟩,
    ⟨fixed 608010, ⟨fixed 1410707, fixed 1378756, fixed 251893, fixed 1828623, fixed 91102, fixed 968621⟩⟩,
    ⟨fixed 667852, ⟨fixed 1316660, fixed 1302158, fixed 271946, fixed 1643973, fixed 115649, fixed 989394⟩⟩,
    ⟨fixed 713529, ⟨fixed 1234369, fixed 1233624, fixed 291237, fixed 1483804, fixed 142832, fixed 985846⟩⟩,
    ⟨fixed 739010, ⟨fixed 1172650, fixed 1161057, fixed 313157, fixed 1367421, fixed 181802, fixed 995448⟩⟩,
    ⟨fixed 757765, ⟨fixed 1116810, fixed 1096554, fixed 334022, fixed 1264643, fixed 224747, fixed 996515⟩⟩,
    ⟨fixed 771240, ⟨fixed 1066046, fixed 1038841, fixed 353866, fixed 1173957, fixed 271167, fixed 996658⟩⟩,
    ⟨fixed 779563, ⟨fixed 1019696, fixed 986899, fixed 372732, fixed 1094080, fixed 320569, fixed 996550⟩⟩,
    ⟨fixed 782510, ⟨fixed 977209, fixed 939903, fixed 390667, fixed 1023899, fixed 372482, fixed 995938⟩⟩,
    ⟨fixed 779103, ⟨fixed 938121, fixed 897180, fixed 407719, fixed 962433, fixed 426469, fixed 989927⟩⟩,
    ⟨fixed 760002, ⟨fixed 902039, fixed 858172, fixed 423938, fixed 908809, fixed 482142, fixed 917624⟩⟩,
    ⟨fixed 615692, ⟨fixed 868630, fixed 822415, fixed 439371, fixed 862245, fixed 539145, fixed 617192⟩⟩], fixed 713529, fixed 667852, ⟨fixed 1234369, fixed 1233624, fixed 291237, fixed 1483804, fixed 142832, fixed 0⟩, ⟨fixed 1316660, fixed 1302158, fixed 271946, fixed 1643973, fixed 115649, fixed 0⟩⟩, ⟨fixed 584703, fixed 1710001, fixed 1161057, fixed 2386338, fixed 36543, fixed 335⟩, fixed 6, fixed 244271⟩
theorem result16_7996 : Covers 16 19 (fixed 7996000).value (fixed 8000000).value :=
  covered strip16_7996 witness16_7996 (by decide +kernel) (by decide)

theorem gatesB : Covers 16 19 4.4 8 := by
  have h : Covers 16 19 (fixed 4400000).value (fixed 8000000).value := (Covers.join (Covers.join (Covers.join result16_4400
      (Covers.join result16_4889
      result16_5214))
      (Covers.join (Covers.join result16_5447
      result16_5599)
      (Covers.join result16_5710
      result16_5838)))
      (Covers.join (Covers.join (Covers.join result16_5997
      result16_6222)
      (Covers.join result16_6499
      result16_6815))
      (Covers.join (Covers.join result16_7147
      result16_7471)
      (Covers.join result16_7769
      result16_7996))))
  rw [fixed_eq,fixed_eq] at h
  norm_num at h ⊢
  exact @h

end Strip
end
end HeatKernel.FirstFoot.Ensemble
