/-
Closed-strip comparisons for sizes 14 through 15, part 2.
-/
import ClassicalGroups.RangeA1

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip

def strip14_5562 : Strip := ⟨14, 15, fixed 5562000, fixed 5652000⟩
def witness14_5562 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 21418, ⟨fixed 2484360, fixed 2381054, fixed 92455, fixed 3968753, fixed 2906, fixed 1490194⟩⟩,
    ⟨fixed 63834, ⟨fixed 2258509, fixed 2182633, fixed 112746, fixed 3517112, fixed 5841, fixed 1268899⟩⟩,
    ⟨fixed 140580, ⟨fixed 2070300, fixed 2014738, fixed 133357, fixed 3140834, fixed 10479, fixed 1106041⟩⟩,
    ⟨fixed 247141, ⟨fixed 1911046, fixed 1870828, fixed 153998, fixed 2822603, fixed 17202, fixed 1011205⟩⟩,
    ⟨fixed 359241, ⟨fixed 1774543, fixed 1746106, fixed 174453, fixed 2550088, fixed 26310, fixed 972617⟩⟩,
    ⟨fixed 451668, ⟨fixed 1663634, fixed 1629699, fixed 195990, fixed 2329155, fixed 39305, fixed 974886⟩⟩,
    ⟨fixed 521410, ⟨fixed 1565773, fixed 1527843, fixed 217005, fixed 2134818, fixed 55624, fixed 984035⟩⟩,
    ⟨fixed 574505, ⟨fixed 1478786, fixed 1437969, fixed 237411, fixed 1962869, fixed 75310, fixed 990526⟩⟩,
    ⟨fixed 616716, ⟨fixed 1400955, fixed 1358082, fixed 257155, fixed 1810014, fixed 98299, fixed 993804⟩⟩,
    ⟨fixed 651287, ⟨fixed 1330908, fixed 1286604, fixed 276209, fixed 1673637, fixed 124442, fixed 994668⟩⟩,
    ⟨fixed 678914, ⟨fixed 1267531, fixed 1222274, fixed 294561, fixed 1551623, fixed 153527, fixed 987643⟩⟩,
    ⟨fixed 689764, ⟨fixed 1209916, fixed 1164070, fixed 312214, fixed 1442246, fixed 185309, fixed 913836⟩⟩,
    ⟨fixed 581750, ⟨fixed 1157311, fixed 1111158, fixed 329179, fixed 1344073, fixed 219522, fixed 592834⟩⟩], fixed 359241, fixed 247141, ⟨fixed 1774543, fixed 1746106, fixed 174453, fixed 2550088, fixed 26310, fixed 0⟩, ⟨fixed 1911046, fixed 1870828, fixed 153998, fixed 2822603, fixed 17202, fixed 0⟩⟩, ⟨fixed 828122, fixed 1074487, fixed 1629699, fixed 594110, fixed 297811, fixed 3509⟩, fixed 4, fixed 566077⟩
theorem result14_5562 : Covers 14 15 (fixed 5562000).value (fixed 5652000).value :=
  covered strip14_5562 witness14_5562 (by decide +kernel) (by decide)

def strip14_5652 : Strip := ⟨14, 15, fixed 5652000, fixed 5699000⟩
def witness14_5652 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 26218, ⟨fixed 2444800, fixed 2361418, fixed 94288, fixed 3889636, fixed 3093, fixed 1450872⟩⟩,
    ⟨fixed 76078, ⟨fixed 2222545, fixed 2164633, fixed 114794, fixed 3445193, fixed 6177, fixed 1233312⟩⟩,
    ⟨fixed 161438, ⟨fixed 2037333, fixed 1998122, fixed 135591, fixed 3074921, fixed 11021, fixed 1082470⟩⟩,
    ⟨fixed 273426, ⟨fixed 1880616, fixed 1855399, fixed 156392, fixed 2761784, fixed 18006, fixed 999355⟩⟩,
    ⟨fixed 385062, ⟨fixed 1746286, fixed 1731706, fixed 176984, fixed 2493647, fixed 27427, fixed 970120⟩⟩,
    ⟨fixed 473688, ⟨fixed 1637143, fixed 1616259, fixed 198642, fixed 2276299, fixed 40817, fixed 976382⟩⟩,
    ⟨fixed 539940, ⟨fixed 1540841, fixed 1515242, fixed 219757, fixed 2085154, fixed 57573, fixed 985763⟩⟩,
    ⟨fixed 590819, ⟨fixed 1455239, fixed 1426110, fixed 240243, fixed 1916075, fixed 77720, fixed 991564⟩⟩,
    ⟨fixed 631731, ⟨fixed 1378647, fixed 1346882, fixed 260051, fixed 1765823, fixed 101182, fixed 994377⟩⟩,
    ⟨fixed 665541, ⟨fixed 1309715, fixed 1275993, fixed 279155, fixed 1631827, fixed 127797, fixed 995169⟩⟩,
    ⟨fixed 692923, ⟨fixed 1247348, fixed 1212194, fixed 297545, fixed 1512009, fixed 157343, fixed 989062⟩⟩,
    ⟨fixed 705149, ⟨fixed 1190650, fixed 1154470, fixed 315226, fixed 1404665, fixed 189567, fixed 918163⟩⟩,
    ⟨fixed 601962, ⟨fixed 1138883, fixed 1101994, fixed 332210, fixed 1308386, fixed 224194, fixed 585707⟩⟩], fixed 385062, fixed 273426, ⟨fixed 1746286, fixed 1731706, fixed 176984, fixed 2493647, fixed 27427, fixed 0⟩, ⟨fixed 1880616, fixed 1855399, fixed 156392, fixed 2761784, fixed 18006, fixed 0⟩⟩, ⟨fixed 814935, fixed 1087580, fixed 1616259, fixed 676832, fixed 256548, fixed 3348⟩, fixed 5, fixed 529688⟩
theorem result14_5652 : Covers 14 15 (fixed 5652000).value (fixed 5699000).value :=
  covered strip14_5652 witness14_5652 (by decide +kernel) (by decide)

def strip14_5699 : Strip := ⟨14, 15, fixed 5699000, fixed 5722000⟩
def witness14_5699 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 29015, ⟨fixed 2424637, fixed 2351926, fixed 95187, fixed 3849312, fixed 3186, fixed 1430827⟩⟩,
    ⟨fixed 83031, ⟨fixed 2204216, fixed 2155932, fixed 115797, fixed 3408540, fixed 6343, fixed 1215159⟩⟩,
    ⟨fixed 172777, ⟨fixed 2020531, fixed 1990091, fixed 136684, fixed 3041327, fixed 11287, fixed 1071186⟩⟩,
    ⟨fixed 287122, ⟨fixed 1865106, fixed 1847941, fixed 157563, fixed 2730784, fixed 18398, fixed 994144⟩⟩,
    ⟨fixed 398105, ⟨fixed 1731884, fixed 1724745, fixed 178220, fixed 2464879, fixed 27969, fixed 969373⟩⟩,
    ⟨fixed 484704, ⟨fixed 1623642, fixed 1609762, fixed 199937, fixed 2249360, fixed 41548, fixed 977282⟩⟩,
    ⟨fixed 549281, ⟨fixed 1528133, fixed 1509152, fixed 221099, fixed 2059838, fixed 58508, fixed 986601⟩⟩,
    ⟨fixed 599140, ⟨fixed 1443237, fixed 1420378, fixed 241624, fixed 1892219, fixed 78871, fixed 992040⟩⟩,
    ⟨fixed 639462, ⟨fixed 1367277, fixed 1341468, fixed 261463, fixed 1743292, fixed 102553, fixed 994640⟩⟩,
    ⟨fixed 672931, ⟨fixed 1298914, fixed 1270864, fixed 280591, fixed 1610508, fixed 129385, fixed 995404⟩⟩,
    ⟨fixed 700217, ⟨fixed 1237061, fixed 1207321, fixed 298999, fixed 1491802, fixed 159141, fixed 989757⟩⟩,
    ⟨fixed 713161, ⟨fixed 1180831, fixed 1149830, fixed 316692, fixed 1385489, fixed 191560, fixed 920483⟩⟩,
    ⟨fixed 612691, ⟨fixed 1129490, fixed 1097565, fixed 333684, fixed 1290165, fixed 226368, fixed 581989⟩⟩], fixed 398105, fixed 287122, ⟨fixed 1731884, fixed 1724745, fixed 178220, fixed 2464879, fixed 27969, fixed 0⟩, ⟨fixed 1865106, fixed 1847941, fixed 157563, fixed 2730784, fixed 18398, fixed 0⟩⟩, ⟨fixed 808214, fixed 1093987, fixed 1609762, fixed 722181, fixed 236477, fixed 3271⟩, fixed 4, fixed 510744⟩
theorem result14_5699 : Covers 14 15 (fixed 5699000).value (fixed 5722000).value :=
  covered strip14_5699 witness14_5699 (by decide +kernel) (by decide)

def strip14_5722 : Strip := ⟨14, 15, fixed 5722000, fixed 5750000⟩
def witness14_5722 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 30344, ⟨fixed 2414891, fixed 2340473, fixed 96284, fixed 3829822, fixed 3322, fixed 1421334⟩⟩,
    ⟨fixed 86258, ⟨fixed 2195356, fixed 2145433, fixed 117019, fixed 3390826, fixed 6588, fixed 1207359⟩⟩,
    ⟨fixed 177945, ⟨fixed 2012410, fixed 1980400, fixed 138016, fixed 3025100, fixed 11686, fixed 1066109⟩⟩,
    ⟨fixed 293160, ⟨fixed 1857609, fixed 1838943, fixed 158987, fixed 2715820, fixed 18996, fixed 991912⟩⟩,
    ⟨fixed 403634, ⟨fixed 1724923, fixed 1716346, fixed 179723, fixed 2451010, fixed 28809, fixed 969102⟩⟩,
    ⟨fixed 489166, ⟨fixed 1617115, fixed 1601923, fixed 201510, fixed 2236397, fixed 42700, fixed 977672⟩⟩,
    ⟨fixed 552855, ⟨fixed 1521991, fixed 1501803, fixed 222730, fixed 2047700, fixed 60014, fixed 986937⟩⟩,
    ⟨fixed 602102, ⟨fixed 1437436, fixed 1413461, fixed 243301, fixed 1880837, fixed 80764, fixed 992216⟩⟩,
    ⟨fixed 641977, ⟨fixed 1361782, fixed 1334936, fixed 263177, fixed 1732615, fixed 104856, fixed 994725⟩⟩,
    ⟨fixed 675081, ⟨fixed 1293693, fixed 1264676, fixed 282332, fixed 1600492, fixed 132111, fixed 995458⟩⟩,
    ⟨fixed 702054, ⟨fixed 1232088, fixed 1201442, fixed 300762, fixed 1482417, fixed 162301, fixed 989880⟩⟩,
    ⟨fixed 714819, ⟨fixed 1176084, fixed 1144230, fixed 318471, fixed 1376710, fixed 195157, fixed 920875⟩⟩,
    ⟨fixed 614466, ⟨fixed 1124950, fixed 1092220, fixed 335472, fixed 1281972, fixed 230393, fixed 581657⟩⟩], fixed 403634, fixed 293160, ⟨fixed 1724923, fixed 1716346, fixed 179723, fixed 2451010, fixed 28809, fixed 0⟩, ⟨fixed 1857609, fixed 1838943, fixed 158987, fixed 2715820, fixed 18996, fixed 0⟩⟩, ⟨fixed 804966, fixed 1101787, fixed 1601923, fixed 739760, fixed 228560, fixed 3181⟩, fixed 4, fixed 504881⟩
theorem result14_5722 : Covers 14 15 (fixed 5722000).value (fixed 5750000).value :=
  covered strip14_5722 witness14_5722 (by decide +kernel) (by decide)

def strip14_5750 : Strip := ⟨14, 15, fixed 5750000, fixed 5789000⟩
def witness14_5750 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 31982, ⟨fixed 2403132, fixed 2324705, fixed 97814, fixed 3806308, fixed 3521, fixed 1409917⟩⟩,
    ⟨fixed 90184, ⟨fixed 2184666, fixed 2130980, fixed 118722, fixed 3369456, fixed 6946, fixed 1198238⟩⟩,
    ⟨fixed 184142, ⟨fixed 2002610, fixed 1967058, fixed 139869, fixed 3005521, fixed 12266, fixed 1060197⟩⟩,
    ⟨fixed 300270, ⟨fixed 1848563, fixed 1826554, fixed 160969, fixed 2697771, fixed 19864, fixed 989398⟩⟩,
    ⟨fixed 410032, ⟨fixed 1716523, fixed 1704783, fixed 181813, fixed 2434288, fixed 30027, fixed 968845⟩⟩,
    ⟨fixed 494246, ⟨fixed 1609241, fixed 1591131, fixed 203697, fixed 2220783, fixed 44369, fixed 978138⟩⟩,
    ⟨fixed 556851, ⟨fixed 1514580, fixed 1491685, fixed 224995, fixed 2033091, fixed 62193, fixed 987315⟩⟩,
    ⟨fixed 605330, ⟨fixed 1430436, fixed 1403939, fixed 245629, fixed 1867157, fixed 83500, fixed 992407⟩⟩,
    ⟨fixed 644618, ⟨fixed 1355150, fixed 1325942, fixed 265554, fixed 1719806, fixed 108182, fixed 994809⟩⟩,
    ⟨fixed 677215, ⟨fixed 1287393, fixed 1256156, fixed 284748, fixed 1588512, fixed 136052, fixed 995505⟩⟩,
    ⟨fixed 703726, ⟨fixed 1226088, fixed 1193348, fixed 303206, fixed 1471231, fixed 166867, fixed 989963⟩⟩,
    ⟨fixed 716113, ⟨fixed 1170357, fixed 1136522, fixed 320935, fixed 1366293, fixed 200351, fixed 921100⟩⟩,
    ⟨fixed 615500, ⟨fixed 1119472, fixed 1084862, fixed 337950, fixed 1272300, fixed 236214, fixed 581731⟩⟩], fixed 410032, fixed 300270, ⟨fixed 1716523, fixed 1704783, fixed 181813, fixed 2434288, fixed 30027, fixed 0⟩, ⟨fixed 1848563, fixed 1826554, fixed 160969, fixed 2697771, fixed 19864, fixed 0⟩⟩, ⟨fixed 801046, fixed 1112651, fixed 1591131, fixed 759688, fixed 220724, fixed 3059⟩, fixed 4, fixed 499456⟩
theorem result14_5750 : Covers 14 15 (fixed 5750000).value (fixed 5789000).value :=
  covered strip14_5750 witness14_5750 (by decide +kernel) (by decide)

def strip14_5789 : Strip := ⟨14, 15, fixed 5789000, fixed 5843000⟩
def witness14_5789 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 34354, ⟨fixed 2386942, fixed 2303221, fixed 99938, fixed 3773933, fixed 3811, fixed 1394203⟩⟩,
    ⟨fixed 95793, ⟨fixed 2169948, fixed 2111286, fixed 121084, fixed 3340034, fixed 7465, fixed 1185858⟩⟩,
    ⟨fixed 192840, ⟨fixed 1989119, fixed 1948879, fixed 142435, fixed 2978572, fixed 13103, fixed 1052335⟩⟩,
    ⟨fixed 310072, ⟨fixed 1836110, fixed 1809673, fixed 163709, fixed 2672928, fixed 21109, fixed 986195⟩⟩,
    ⟨fixed 418744, ⟨fixed 1704959, fixed 1689028, fixed 184700, fixed 2411273, fixed 31765, fixed 968618⟩⟩,
    ⟨fixed 501135, ⟨fixed 1598399, fixed 1576426, fixed 206714, fixed 2199294, fixed 46742, fixed 978796⟩⟩,
    ⟨fixed 562275, ⟨fixed 1504376, fixed 1477899, fixed 228118, fixed 2012993, fixed 65282, fixed 987816⟩⟩,
    ⟨fixed 609715, ⟨fixed 1420800, fixed 1390964, fixed 248837, fixed 1848348, fixed 87368, fixed 992654⟩⟩,
    ⟨fixed 648199, ⟨fixed 1346021, fixed 1313688, fixed 268828, fixed 1702204, fixed 112875, fixed 994919⟩⟩,
    ⟨fixed 680098, ⟨fixed 1278720, fixed 1244547, fixed 288073, fixed 1572057, fixed 141599, fixed 995565⟩⟩,
    ⟨fixed 705966, ⟨fixed 1217828, fixed 1182319, fixed 306568, fixed 1455877, fixed 173279, fixed 990064⟩⟩,
    ⟨fixed 717807, ⟨fixed 1162473, fixed 1126018, fixed 324324, fixed 1352005, fixed 207635, fixed 921381⟩⟩,
    ⟨fixed 616784, ⟨fixed 1111930, fixed 1074836, fixed 341355, fixed 1259045, fixed 244359, fixed 581893⟩⟩], fixed 418744, fixed 310072, ⟨fixed 1704959, fixed 1689028, fixed 184700, fixed 2411273, fixed 31765, fixed 0⟩, ⟨fixed 1836110, fixed 1809673, fixed 163709, fixed 2672928, fixed 21109, fixed 0⟩⟩, ⟨fixed 795649, fixed 1127694, fixed 1576426, fixed 787461, fixed 210399, fixed 2899⟩, fixed 5, fixed 492227⟩
theorem result14_5789 : Covers 14 15 (fixed 5789000).value (fixed 5843000).value :=
  covered strip14_5789 witness14_5789 (by decide +kernel) (by decide)

end Strip
end
end HeatKernel.FirstFoot.Ensemble
