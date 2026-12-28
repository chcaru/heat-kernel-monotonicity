/-
Closed-strip comparisons for sizes 32 through 48, part 2.
-/
import ClassicalGroups.RangeD1

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip

def strip32_7761 : Strip := ⟨32, 48, fixed 7761000, fixed 8349000⟩
def witness32_7761 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 364928, ⟨fixed 1453422, fixed 1289516, fixed 275406, fixed 1919530, fixed 134316, fixed 737188⟩⟩,
    ⟨fixed 538042, ⟨fixed 1403304, fixed 1260860, fixed 283412, fixed 1821154, fixed 145522, fixed 896005⟩⟩,
    ⟨fixed 599250, ⟨fixed 1356528, fixed 1233450, fixed 291287, fixed 1729630, fixed 157075, fixed 975181⟩⟩,
    ⟨fixed 630714, ⟨fixed 1312769, fixed 1207206, fixed 299033, fixed 1644312, fixed 168957, fixed 993255⟩⟩,
    ⟨fixed 653671, ⟨fixed 1271745, fixed 1182056, fixed 306649, fixed 1564640, fixed 181144, fixed 986291⟩⟩,
    ⟨fixed 658707, ⟨fixed 1245791, fixed 1146236, fixed 317832, fixed 1517267, fixed 205053, fixed 997049⟩⟩,
    ⟨fixed 659857, ⟨fixed 1220875, fixed 1112523, fixed 328730, fixed 1472565, fixed 230303, fixed 998320⟩⟩,
    ⟨fixed 658792, ⟨fixed 1196936, fixed 1080737, fixed 339347, fixed 1430430, fixed 256820, fixed 998349⟩⟩,
    ⟨fixed 655553, ⟨fixed 1173918, fixed 1050716, fixed 349689, fixed 1390767, fixed 284530, fixed 997935⟩⟩,
    ⟨fixed 649609, ⟨fixed 1151769, fixed 1022319, fixed 359761, fixed 1353483, fixed 313356, fixed 995458⟩⟩,
    ⟨fixed 637766, ⟨fixed 1130440, fixed 995416, fixed 369571, fixed 1318487, fixed 343228, fixed 979171⟩⟩,
    ⟨fixed 599357, ⟨fixed 1109887, fixed 969892, fixed 379125, fixed 1285693, fixed 374069, fixed 893960⟩⟩,
    ⟨fixed 433838, ⟨fixed 1090067, fixed 945645, fixed 388430, fixed 1255014, fixed 405809, fixed 690760⟩⟩], fixed 653671, fixed 630714, ⟨fixed 1271745, fixed 1182056, fixed 306649, fixed 1564640, fixed 181144, fixed 0⟩, ⟨fixed 1312769, fixed 1207206, fixed 299033, fixed 1644312, fixed 168957, fixed 0⟩⟩, ⟨fixed 622627, fixed 1738577, fixed 1146236, fixed 1748580, fixed 51541, fixed 236⟩, fixed 5, fixed 390085⟩
theorem result32_7761 : Covers 32 48 (fixed 7761000).value (fixed 8349000).value :=
  covered strip32_7761 witness32_7761 (by decide +kernel) (by decide)

def strip32_8349 : Strip := ⟨32, 48, fixed 8349000, fixed 8864000⟩
def witness32_8349 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 429765, ⟨fixed 1351062, fixed 1214595, fixed 296832, fixed 1720608, fixed 168786, fixed 697833⟩⟩,
    ⟨fixed 599810, ⟨fixed 1304473, fixed 1187604, fixed 304953, fixed 1629930, fixed 181696, fixed 900629⟩⟩,
    ⟨fixed 650649, ⟨fixed 1260991, fixed 1161786, fixed 312928, fixed 1545665, fixed 194921, fixed 981783⟩⟩,
    ⟨fixed 677784, ⟨fixed 1220314, fixed 1137067, fixed 320760, fixed 1467211, fixed 208443, fixed 995572⟩⟩,
    ⟨fixed 698919, ⟨fixed 1182179, fixed 1113378, fixed 328449, fixed 1394043, fixed 222233, fixed 986136⟩⟩,
    ⟨fixed 700677, ⟨fixed 1158053, fixed 1079640, fixed 339719, fixed 1351710, fixed 249583, fixed 997347⟩⟩,
    ⟨fixed 698720, ⟨fixed 1134892, fixed 1047886, fixed 350680, fixed 1311999, fixed 278254, fixed 998303⟩⟩,
    ⟨fixed 694393, ⟨fixed 1112639, fixed 1017946, fixed 361338, fixed 1274809, fixed 308154, fixed 998217⟩⟩,
    ⟨fixed 687592, ⟨fixed 1091242, fixed 989670, fixed 371701, fixed 1240045, fixed 339199, fixed 997784⟩⟩,
    ⟨fixed 677745, ⟨fixed 1070653, fixed 962922, fixed 381777, fixed 1207611, fixed 371302, fixed 995543⟩⟩,
    ⟨fixed 661859, ⟨fixed 1050826, fixed 937582, fixed 391575, fixed 1177415, fixed 404384, fixed 980095⟩⟩,
    ⟨fixed 619627, ⟨fixed 1031720, fixed 913541, fixed 401103, fixed 1149368, fixed 438364, fixed 894838⟩⟩,
    ⟨fixed 447075, ⟨fixed 1013297, fixed 890702, fixed 410369, fixed 1123382, fixed 473164, fixed 692977⟩⟩], fixed 698919, fixed 677784, ⟨fixed 1182179, fixed 1113378, fixed 328449, fixed 1394043, fixed 222233, fixed 0⟩, ⟨fixed 1220314, fixed 1137067, fixed 320760, fixed 1467211, fixed 208443, fixed 0⟩⟩, ⟨fixed 578777, fixed 1876662, fixed 1079640, fixed 1964154, fixed 31943, fixed 141⟩, fixed 6, fixed 379735⟩
theorem result32_8349 : Covers 32 48 (fixed 8349000).value (fixed 8864000).value :=
  covered strip32_8349 witness32_8349 (by decide +kernel) (by decide)

def strip32_8864 : Strip := ⟨32, 48, fixed 8864000, fixed 9000000⟩
def witness32_8864 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 513820, ⟨fixed 1272565, fixed 1196241, fixed 302330, fixed 1564567, fixed 171184, fixed 654883⟩⟩,
    ⟨fixed 672985, ⟨fixed 1228683, fixed 1169658, fixed 310475, fixed 1479378, fixed 183989, fixed 912132⟩⟩,
    ⟨fixed 713884, ⟨fixed 1187727, fixed 1144230, fixed 318471, fixed 1400239, fixed 197089, fixed 988861⟩⟩,
    ⟨fixed 738881, ⟨fixed 1149413, fixed 1119885, fixed 326319, fixed 1326584, fixed 210459, fixed 997617⟩⟩,
    ⟨fixed 760358, ⟨fixed 1113494, fixed 1096554, fixed 334022, fixed 1257919, fixed 224080, fixed 987366⟩⟩,
    ⟨fixed 762624, ⟨fixed 1090770, fixed 1063325, fixed 345307, fixed 1218524, fixed 251174, fixed 998121⟩⟩,
    ⟨fixed 762026, ⟨fixed 1068955, fixed 1032051, fixed 356277, fixed 1181635, fixed 279525, fixed 998702⟩⟩,
    ⟨fixed 759452, ⟨fixed 1047995, fixed 1002564, fixed 366939, fixed 1147154, fixed 309044, fixed 998638⟩⟩,
    ⟨fixed 754812, ⟨fixed 1027841, fixed 974715, fixed 377301, fixed 1114987, fixed 339643, fixed 998456⟩⟩,
    ⟨fixed 747843, ⟨fixed 1008448, fixed 948371, fixed 387373, fixed 1085047, fixed 371246, fixed 997658⟩⟩,
    ⟨fixed 737374, ⟨fixed 989773, fixed 923414, fixed 397162, fixed 1057239, fixed 403763, fixed 989432⟩⟩,
    ⟨fixed 711322, ⟨fixed 971777, fixed 899736, fixed 406679, fixed 1031479, fixed 437127, fixed 912057⟩⟩,
    ⟨fixed 560161, ⟨fixed 954424, fixed 877243, fixed 415930, fixed 1007680, fixed 471252, fixed 634925⟩⟩], fixed 760358, fixed 738881, ⟨fixed 1113494, fixed 1096554, fixed 334022, fixed 1257919, fixed 224080, fixed 0⟩, ⟨fixed 1149413, fixed 1119885, fixed 326319, fixed 1326584, fixed 210459, fixed 0⟩⟩, ⟨fixed 545150, fixed 1913126, fixed 1063325, fixed 2660681, fixed 30197, fixed 123⟩, fixed 6, fixed 252600⟩
theorem result32_8864 : Covers 32 48 (fixed 8864000).value (fixed 9000000).value :=
  covered strip32_8864 witness32_8864 (by decide +kernel) (by decide)

theorem gatesD : Covers 32 48 5.3 9 := by
  have h : Covers 32 48 (fixed 5300000).value (fixed 9000000).value := (Covers.join (Covers.join (Covers.join result32_5300
      result32_5496)
      (Covers.join result32_5811
      result32_5997))
      (Covers.join (Covers.join result32_6585
      result32_7173)
      (Covers.join result32_7761
      (Covers.join result32_8349
      result32_8864))))
  rw [fixed_eq,fixed_eq] at h
  norm_num at h ⊢
  exact @h

end Strip
end
end HeatKernel.FirstFoot.Ensemble
