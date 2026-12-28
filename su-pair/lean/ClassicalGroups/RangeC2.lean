/-
Closed-strip comparisons for sizes 20 through 31, part 2.
-/
import ClassicalGroups.RangeC1

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip

def strip20_6792 : Strip := ⟨20, 31, fixed 6792000, fixed 7254000⟩
def witness20_6792 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 178839, ⟨fixed 1816477, fixed 1562043, fixed 209709, fixed 2636046, fixed 56269, fixed 934585⟩⟩,
    ⟨fixed 334281, ⟨fixed 1709625, fixed 1506256, fixed 221740, fixed 2423316, fixed 66220, fixed 932136⟩⟩,
    ⟨fixed 444353, ⟨fixed 1614646, fixed 1454316, fixed 233562, fixed 2234536, fixed 77014, fixed 958437⟩⟩,
    ⟨fixed 517489, ⟨fixed 1529665, fixed 1405839, fixed 245163, fixed 2065974, fixed 88614, fixed 977687⟩⟩,
    ⟨fixed 567533, ⟨fixed 1453182, fixed 1360489, fixed 256537, fixed 1914650, fixed 100984, fixed 973819⟩⟩,
    ⟨fixed 587862, ⟨fixed 1407770, fixed 1295704, fixed 273707, fixed 1827379, fixed 126901, fixed 992157⟩⟩,
    ⟨fixed 598972, ⟨fixed 1365110, fixed 1236808, fixed 290311, fixed 1746566, fixed 155948, fixed 995805⟩⟩,
    ⟨fixed 605058, ⟨fixed 1324960, fixed 1183034, fixed 306349, fixed 1671826, fixed 187980, fixed 996297⟩⟩,
    ⟨fixed 606665, ⟨fixed 1287104, fixed 1133741, fixed 321829, fixed 1602811, fixed 222828, fixed 995600⟩⟩,
    ⟨fixed 602935, ⟨fixed 1251351, fixed 1088391, fixed 336759, fixed 1539206, fixed 260289, fixed 991512⟩⟩,
    ⟨fixed 588971, ⟨fixed 1217531, fixed 1046530, fixed 351156, fixed 1480721, fixed 300166, fixed 970587⟩⟩,
    ⟨fixed 540362, ⟨fixed 1185491, fixed 1007769, fixed 365034, fixed 1427079, fixed 342243, fixed 887582⟩⟩,
    ⟨fixed 370262, ⟨fixed 1155093, fixed 971778, fixed 378411, fixed 1378019, fixed 386311, fixed 729701⟩⟩], fixed 567533, fixed 517489, ⟨fixed 1453182, fixed 1360489, fixed 256537, fixed 1914650, fixed 100984, fixed 0⟩, ⟨fixed 1529665, fixed 1405839, fixed 245163, fixed 2065974, fixed 88614, fixed 0⟩⟩, ⟨fixed 703154, fixed 1480343, fixed 1295704, fixed 1371616, fixed 84578, fixed 707⟩, fixed 5, fixed 404500⟩
theorem result20_6792 : Covers 20 31 (fixed 6792000).value (fixed 7254000).value :=
  covered strip20_6792 witness20_6792 (by decide +kernel) (by decide)

def strip20_7254 : Strip := ⟨20, 31, fixed 7254000, fixed 7687000⟩
def witness20_7254 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 238396, ⟨fixed 1700787, fixed 1474055, fixed 228997, fixed 2406481, fixed 74952, fixed 866313⟩⟩,
    ⟨fixed 413052, ⟨fixed 1600741, fixed 1421410, fixed 241375, fixed 2207815, fixed 87118, fixed 911329⟩⟩,
    ⟨fixed 514458, ⟨fixed 1511811, fixed 1372396, fixed 253500, fixed 2031648, fixed 100155, fixed 961796⟩⟩,
    ⟨fixed 576557, ⟨fixed 1432242, fixed 1326650, fixed 265366, fixed 1874488, fixed 114012, fixed 983854⟩⟩,
    ⟨fixed 620040, ⟨fixed 1360630, fixed 1283854, fixed 276969, fixed 1733546, fixed 128634, fixed 976359⟩⟩,
    ⟨fixed 634208, ⟨fixed 1318110, fixed 1222718, fixed 294430, fixed 1653396, fixed 159367, fixed 993700⟩⟩,
    ⟨fixed 640387, ⟨fixed 1278168, fixed 1167140, fixed 311257, fixed 1579583, fixed 193352, fixed 996232⟩⟩,
    ⟨fixed 641742, ⟨fixed 1240575, fixed 1116395, fixed 327460, fixed 1511743, fixed 230382, fixed 996308⟩⟩,
    ⟨fixed 638360, ⟨fixed 1205130, fixed 1069878, fixed 343052, fixed 1449546, fixed 270224, fixed 995437⟩⟩,
    ⟨fixed 629154, ⟨fixed 1171654, fixed 1027083, fixed 358051, fixed 1392684, fixed 312639, fixed 991355⟩⟩,
    ⟨fixed 609072, ⟨fixed 1139988, fixed 987580, fixed 372478, fixed 1340866, fixed 357388, fixed 970495⟩⟩,
    ⟨fixed 553051, ⟨fixed 1109988, fixed 951003, fixed 386355, fixed 1293813, fixed 404235, fixed 887989⟩⟩,
    ⟨fixed 373136, ⟨fixed 1081527, fixed 917038, fixed 399703, fixed 1251260, fixed 452946, fixed 741084⟩⟩], fixed 620040, fixed 576557, ⟨fixed 1360630, fixed 1283854, fixed 276969, fixed 1733546, fixed 128634, fixed 0⟩, ⟨fixed 1432242, fixed 1326650, fixed 265366, fixed 1874488, fixed 114012, fixed 0⟩⟩, ⟨fixed 658371, fixed 1598552, fixed 1222718, fixed 1614725, fixed 57359, fixed 458⟩, fixed 4, fixed 378121⟩
theorem result20_7254 : Covers 20 31 (fixed 7254000).value (fixed 7687000).value :=
  covered strip20_7254 witness20_7254 (by decide +kernel) (by decide)

def strip20_7687 : Strip := ⟨20, 31, fixed 7687000, fixed 8066000⟩
def witness20_7687 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 292201, ⟨fixed 1604984, fixed 1404793, fixed 245419, fixed 2216983, fixed 93368, fixed 815702⟩⟩,
    ⟨fixed 476699, ⟨fixed 1510573, fixed 1354622, fixed 258046, fixed 2030067, fixed 107472, fixed 902499⟩⟩,
    ⟨fixed 568241, ⟨fixed 1426653, fixed 1307911, fixed 270386, fixed 1864457, fixed 122447, fixed 967352⟩⟩,
    ⟨fixed 622681, ⟨fixed 1351566, fixed 1264314, fixed 282434, fixed 1716854, fixed 138222, fixed 988200⟩⟩,
    ⟨fixed 662427, ⟨fixed 1283987, fixed 1223529, fixed 294192, fixed 1584624, fixed 154737, fixed 977430⟩⟩,
    ⟨fixed 672273, ⟨fixed 1243863, fixed 1165266, fixed 311841, fixed 1510605, fixed 189591, fixed 994514⟩⟩,
    ⟨fixed 674745, ⟨fixed 1206170, fixed 1112299, fixed 328804, fixed 1442825, fixed 227736, fixed 996362⟩⟩,
    ⟨fixed 672309, ⟨fixed 1170695, fixed 1063938, fixed 345096, fixed 1380938, fixed 268910, fixed 996163⟩⟩,
    ⟨fixed 664716, ⟨fixed 1137246, fixed 1019608, fixed 360738, fixed 1324616, fixed 312843, fixed 995102⟩⟩,
    ⟨fixed 650614, ⟨fixed 1105656, fixed 978823, fixed 375755, fixed 1273555, fixed 359268, fixed 990803⟩⟩,
    ⟨fixed 624547, ⟨fixed 1075774, fixed 941176, fixed 390170, fixed 1227455, fixed 407912, fixed 969365⟩⟩,
    ⟨fixed 560216, ⟨fixed 1047464, fixed 906318, fixed 404011, fixed 1186032, fixed 458528, fixed 887567⟩⟩,
    ⟨fixed 369913, ⟨fixed 1020606, fixed 873949, fixed 417302, fixed 1149007, fixed 510867, fixed 757225⟩⟩], fixed 662427, fixed 622681, ⟨fixed 1283987, fixed 1223529, fixed 294192, fixed 1584624, fixed 154737, fixed 0⟩, ⟨fixed 1351566, fixed 1264314, fixed 282434, fixed 1716854, fixed 138222, fixed 0⟩⟩, ⟨fixed 621286, fixed 1702019, fixed 1165266, fixed 1834193, fixed 40494, fixed 313⟩, fixed 4, fixed 357644⟩
theorem result20_7687 : Covers 20 31 (fixed 7687000).value (fixed 8066000).value :=
  covered strip20_7687 witness20_7687 (by decide +kernel) (by decide)

def strip20_8066 : Strip := ⟨20, 31, fixed 8066000, fixed 8384000⟩
def witness20_8066 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 336990, ⟨fixed 1529570, fixed 1351510, fixed 258851, fixed 2068344, fixed 110193, fixed 779301⟩⟩,
    ⟨fixed 525234, ⟨fixed 1439595, fixed 1303242, fixed 271651, fixed 1890762, fixed 125897, fixed 899957⟩⟩,
    ⟨fixed 608388, ⟨fixed 1359618, fixed 1258302, fixed 284138, fixed 1733547, fixed 142451, fixed 972391⟩⟩,
    ⟨fixed 657950, ⟨fixed 1288059, fixed 1216359, fixed 296309, fixed 1593555, fixed 159776, fixed 990970⟩⟩,
    ⟨fixed 695632, ⟨fixed 1223656, fixed 1177122, fixed 308166, fixed 1468274, fixed 177799, fixed 977737⟩⟩,
    ⟨fixed 702342, ⟨fixed 1185417, fixed 1121068, fixed 325933, fixed 1399259, fixed 216014, fixed 994958⟩⟩,
    ⟨fixed 701972, ⟨fixed 1149495, fixed 1070110, fixed 342972, fixed 1336410, fixed 257505, fixed 996352⟩⟩,
    ⟨fixed 696483, ⟨fixed 1115687, fixed 1023584, fixed 359306, fixed 1279389, fixed 301979, fixed 995949⟩⟩,
    ⟨fixed 685353, ⟨fixed 1083810, fixed 980934, fixed 374962, fixed 1227865, fixed 349139, fixed 994676⟩⟩,
    ⟨fixed 666927, ⟨fixed 1053704, fixed 941697, fixed 389967, fixed 1181526, fixed 398689, fixed 989931⟩⟩,
    ⟨fixed 635073, ⟨fixed 1025226, fixed 905478, fixed 404350, fixed 1140071, fixed 450351, fixed 967325⟩⟩,
    ⟨fixed 561719, ⟨fixed 998246, fixed 871942, fixed 418140, fixed 1103202, fixed 503856, fixed 886668⟩⟩,
    ⟨fixed 361045, ⟨fixed 972650, fixed 840801, fixed 431366, fixed 1070634, fixed 558962, fixed 777906⟩⟩], fixed 695632, fixed 657950, ⟨fixed 1223656, fixed 1177122, fixed 308166, fixed 1468274, fixed 177799, fixed 0⟩, ⟨fixed 1288059, fixed 1216359, fixed 296309, fixed 1593555, fixed 159776, fixed 0⟩⟩, ⟨fixed 592093, fixed 1788834, fixed 1121068, fixed 2026280, fixed 30044, fixed 228⟩, fixed 6, fixed 340965⟩
theorem result20_8066 : Covers 20 31 (fixed 8066000).value (fixed 8384000).value :=
  covered strip20_8066 witness20_8066 (by decide +kernel) (by decide)

def strip20_8384 : Strip := ⟨20, 31, fixed 8384000, fixed 8500000⟩
def witness20_8384 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 384147, ⟨fixed 1471554, fixed 1333066, fixed 263669, fixed 1952999, fixed 114161, fixed 746119⟩⟩,
    ⟨fixed 573240, ⟨fixed 1384993, fixed 1285456, fixed 276526, fixed 1782372, fixed 130097, fixed 900924⟩⟩,
    ⟨fixed 648746, ⟨fixed 1308049, fixed 1241130, fixed 289059, fixed 1631360, fixed 146852, fixed 977609⟩⟩,
    ⟨fixed 695202, ⟨fixed 1239204, fixed 1199759, fixed 301268, fixed 1496940, fixed 164348, fixed 993357⟩⟩,
    ⟨fixed 732424, ⟨fixed 1177244, fixed 1161057, fixed 313157, fixed 1376695, fixed 182514, fixed 978944⟩⟩,
    ⟨fixed 738805, ⟨fixed 1140455, fixed 1105769, fixed 330958, fixed 1310886, fixed 221097, fixed 995774⟩⟩,
    ⟨fixed 738944, ⟨fixed 1105896, fixed 1055507, fixed 348017, fixed 1251089, fixed 262873, fixed 996810⟩⟩,
    ⟨fixed 734371, ⟨fixed 1073370, fixed 1009615, fixed 364361, fixed 1196972, fixed 307550, fixed 996477⟩⟩,
    ⟨fixed 724626, ⟨fixed 1042702, fixed 967548, fixed 380015, fixed 1148211, fixed 354818, fixed 995600⟩⟩,
    ⟨fixed 708506, ⟨fixed 1013738, fixed 928846, fixed 395011, fixed 1104499, fixed 404392, fixed 992504⟩⟩,
    ⟨fixed 681766, ⟨fixed 986340, fixed 893121, fixed 409378, fixed 1065536, fixed 455988, fixed 974603⟩⟩,
    ⟨fixed 620398, ⟨fixed 960383, fixed 860042, fixed 423146, fixed 1031027, fixed 509344, fixed 889238⟩⟩,
    ⟨fixed 421599, ⟨fixed 935758, fixed 829326, fixed 436345, fixed 1000691, fixed 564219, fixed 735766⟩⟩], fixed 732424, fixed 695202, ⟨fixed 1177244, fixed 1161057, fixed 313157, fixed 1376695, fixed 182514, fixed 0⟩, ⟨fixed 1239204, fixed 1199759, fixed 301268, fixed 1496940, fixed 164348, fixed 0⟩⟩, ⟨fixed 569636, fixed 1820501, fixed 1105769, fixed 2384707, fixed 28255, fixed 203⟩, fixed 6, fixed 277621⟩
theorem result20_8384 : Covers 20 31 (fixed 8384000).value (fixed 8500000).value :=
  covered strip20_8384 witness20_8384 (by decide +kernel) (by decide)

theorem gatesC : Covers 20 31 4.8 8.5 := by
  have h : Covers 20 31 (fixed 4800000).value (fixed 8500000).value := (Covers.join (Covers.join (Covers.join result20_4800
      result20_5247)
      (Covers.join result20_5495
      (Covers.join result20_5691
      result20_5972)))
      (Covers.join (Covers.join result20_6348
      (Covers.join result20_6792
      result20_7254))
      (Covers.join result20_7687
      (Covers.join result20_8066
      result20_8384))))
  rw [fixed_eq,fixed_eq] at h
  norm_num at h ⊢
  exact @h

end Strip
end
end HeatKernel.FirstFoot.Ensemble
