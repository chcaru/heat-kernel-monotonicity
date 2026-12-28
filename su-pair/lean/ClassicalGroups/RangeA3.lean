/-
Closed-strip comparisons for sizes 14 through 15, part 3.
-/
import ClassicalGroups.RangeA2

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip

def strip14_5843 : Strip := ⟨14, 15, fixed 5843000, fixed 5916000⟩
def witness14_5843 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 37818, ⟨fixed 2364883, fixed 2274800, fixed 102819, fixed 3729823, fixed 4230, fixed 1372850⟩⟩,
    ⟨fixed 103837, ⟨fixed 2149893, fixed 2085233, fixed 124280, fixed 3299946, fixed 8208, fixed 1169312⟩⟩,
    ⟨fixed 205018, ⟨fixed 1970736, fixed 1924831, fixed 145902, fixed 2941854, fixed 14293, fixed 1042119⟩⟩,
    ⟨fixed 323470, ⟨fixed 1819141, fixed 1787343, fixed 167406, fixed 2639084, fixed 22869, fixed 982298⟩⟩,
    ⟨fixed 430471, ⟨fixed 1689202, fixed 1668186, fixed 188590, fixed 2379925, fixed 34210, fixed 968533⟩⟩,
    ⟨fixed 510382, ⟨fixed 1583627, fixed 1556974, fixed 210774, fixed 2170033, fixed 50062, fixed 979714⟩⟩,
    ⟨fixed 569587, ⟨fixed 1490473, fixed 1459663, fixed 232316, fixed 1985634, fixed 69583, fixed 988467⟩⟩,
    ⟨fixed 615656, ⟨fixed 1407669, fixed 1373800, fixed 253145, fixed 1822748, fixed 92733, fixed 992969⟩⟩,
    ⟨fixed 653070, ⟨fixed 1333581, fixed 1297478, fixed 273221, fixed 1678259, fixed 119358, fixed 995056⟩⟩,
    ⟨fixed 684029, ⟨fixed 1266902, fixed 1229190, fixed 292531, fixed 1549684, fixed 149236, fixed 995638⟩⟩,
    ⟨fixed 709023, ⟨fixed 1206573, fixed 1167730, fixed 311074, fixed 1435013, fixed 182089, fixed 990201⟩⟩,
    ⟨fixed 720123, ⟨fixed 1151729, fixed 1112124, fixed 328861, fixed 1332597, fixed 217610, fixed 921746⟩⟩,
    ⟨fixed 618520, ⟨fixed 1101654, fixed 1061573, fixed 345913, fixed 1241056, fixed 255493, fixed 582132⟩⟩], fixed 430471, fixed 323470, ⟨fixed 1689202, fixed 1668186, fixed 188590, fixed 2379925, fixed 34210, fixed 0⟩, ⟨fixed 1819141, fixed 1787343, fixed 167406, fixed 2639084, fixed 22869, fixed 0⟩⟩, ⟨fixed 788296, fixed 1148030, fixed 1556974, fixed 826246, fixed 197160, fixed 2695⟩, fixed 5, fixed 482637⟩
theorem result14_5843 : Covers 14 15 (fixed 5843000).value (fixed 5916000).value :=
  covered strip14_5843 witness14_5843 (by decide +kernel) (by decide)

def strip14_5916 : Strip := ⟨14, 15, fixed 5916000, fixed 5999000⟩
def witness14_5916 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 42927, ⟨fixed 2335701, fixed 2243327, fixed 106106, fixed 3671470, fixed 4739, fixed 1344502⟩⟩,
    ⟨fixed 115431, ⟨fixed 2123365, fixed 2056383, fixed 127917, fixed 3246918, fixed 9098, fixed 1147831⟩⟩,
    ⟨fixed 222064, ⟨fixed 1946418, fixed 1898199, fixed 149840, fixed 2893278, fixed 15703, fixed 1029371⟩⟩,
    ⟨fixed 341742, ⟨fixed 1796694, fixed 1762614, fixed 171597, fixed 2594307, fixed 24936, fixed 977893⟩⟩,
    ⟨fixed 446311, ⟨fixed 1668358, fixed 1645106, fixed 192994, fixed 2338442, fixed 37059, fixed 968806⟩⟩,
    ⟨fixed 523037, ⟨fixed 1564086, fixed 1535432, fixed 215364, fixed 2131295, fixed 53900, fixed 980999⟩⟩,
    ⟨fixed 579888, ⟨fixed 1472081, fixed 1439468, fixed 237055, fixed 1949388, fixed 74519, fixed 989312⟩⟩,
    ⟨fixed 624345, ⟨fixed 1390299, fixed 1354793, fixed 258002, fixed 1788801, fixed 98848, fixed 993379⟩⟩,
    ⟨fixed 660536, ⟨fixed 1317125, fixed 1279527, fixed 278170, fixed 1646456, fixed 126706, fixed 995248⟩⟩,
    ⟨fixed 690451, ⟨fixed 1251269, fixed 1212183, fixed 297549, fixed 1519907, fixed 157846, fixed 995770⟩⟩,
    ⟨fixed 714527, ⟨fixed 1191685, fixed 1151574, fixed 316140, fixed 1407166, fixed 191963, fixed 990532⟩⟩,
    ⟨fixed 725075, ⟨fixed 1137518, fixed 1096737, fixed 333961, fixed 1306599, fixed 228745, fixed 922862⟩⟩,
    ⟨fixed 623764, ⟨fixed 1088060, fixed 1046885, fixed 351031, fixed 1216837, fixed 267859, fixed 581208⟩⟩], fixed 446311, fixed 341742, ⟨fixed 1668358, fixed 1645106, fixed 192994, fixed 2338442, fixed 37059, fixed 0⟩, ⟨fixed 1796694, fixed 1762614, fixed 171597, fixed 2594307, fixed 24936, fixed 0⟩⟩, ⟨fixed 778569, fixed 1171151, fixed 1535432, fixed 883670, fixed 183586, fixed 2480⟩, fixed 5, fixed 469580⟩
theorem result14_5916 : Covers 14 15 (fixed 5916000).value (fixed 5999000).value :=
  covered strip14_5916 witness14_5916 (by decide +kernel) (by decide)

def strip14_5999 : Strip := ⟨14, 15, fixed 5999000, fixed 6120000⟩
def witness14_5999 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 48980, ⟨fixed 2303385, fixed 2198974, fixed 110918, fixed 3606857, fixed 5580, fixed 1313555⟩⟩,
    ⟨fixed 128676, ⟨fixed 2093987, fixed 2015726, fixed 133225, fixed 3188210, fixed 10557, fixed 1125372⟩⟩,
    ⟨fixed 240637, ⟨fixed 1919488, fixed 1860670, fixed 155570, fixed 2839522, fixed 17995, fixed 1016827⟩⟩,
    ⟨fixed 360697, ⟨fixed 1771835, fixed 1727765, fixed 177683, fixed 2544787, fixed 28271, fixed 974122⟩⟩,
    ⟨fixed 462090, ⟨fixed 1645276, fixed 1612580, fixed 199374, fixed 2292620, fixed 41628, fixed 969399⟩⟩,
    ⟨fixed 535204, ⟨fixed 1542446, fixed 1505075, fixed 222002, fixed 2088587, fixed 60028, fixed 982293⟩⟩,
    ⟨fixed 589366, ⟨fixed 1451714, fixed 1411007, fixed 243899, fixed 1909541, fixed 82373, fixed 990075⟩⟩,
    ⟨fixed 631831, ⟨fixed 1371063, fixed 1328007, fixed 265006, fixed 1751625, fixed 108548, fixed 993709⟩⟩,
    ⟨fixed 666348, ⟨fixed 1298902, fixed 1254229, fixed 285297, fixed 1611814, fixed 138337, fixed 995375⟩⟩,
    ⟨fixed 694703, ⟨fixed 1233957, fixed 1188217, fixed 304766, fixed 1487691, fixed 171449, fixed 995800⟩⟩,
    ⟨fixed 717225, ⟨fixed 1175197, fixed 1128806, fixed 323421, fixed 1377295, fixed 207554, fixed 990494⟩⟩,
    ⟨fixed 726113, ⟨fixed 1121779, fixed 1075053, fixed 341281, fixed 1279009, fixed 246307, fixed 922528⟩⟩,
    ⟨fixed 622496, ⟨fixed 1073006, fixed 1026187, fixed 358372, fixed 1191474, fixed 287364, fixed 583226⟩⟩], fixed 462090, fixed 360697, ⟨fixed 1645276, fixed 1612580, fixed 199374, fixed 2292620, fixed 41628, fixed 0⟩, ⟨fixed 1771835, fixed 1727765, fixed 177683, fixed 2544787, fixed 28271, fixed 0⟩⟩, ⟨fixed 767797, fixed 1204859, fixed 1505075, fixed 938563, fixed 164343, fixed 2197⟩, fixed 5, fixed 457623⟩
theorem result14_5999 : Covers 14 15 (fixed 5999000).value (fixed 6120000).value :=
  covered strip14_5999 witness14_5999 (by decide +kernel) (by decide)

def strip14_6120 : Strip := ⟨14, 15, fixed 6120000, fixed 6273000⟩
def witness14_6120 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 58789, ⟨fixed 2257845, fixed 2145340, fixed 117030, fixed 3515808, fixed 6778, fixed 1269904⟩⟩,
    ⟨fixed 149313, ⟨fixed 2052586, fixed 1966562, fixed 139939, fixed 3105482, fixed 12598, fixed 1095141⟩⟩,
    ⟨fixed 268249, ⟨fixed 1881537, fixed 1815287, fixed 162793, fixed 2763776, fixed 21151, fixed 1001177⟩⟩,
    ⟨fixed 387817, ⟨fixed 1736804, fixed 1685624, fixed 185330, fixed 2475017, fixed 32803, fixed 970372⟩⟩,
    ⟨fixed 484406, ⟨fixed 1612747, fixed 1573249, fixed 207372, fixed 2228061, fixed 47766, fixed 970798⟩⟩,
    ⟨fixed 552705, ⟨fixed 1511950, fixed 1468366, fixed 230303, fixed 2028413, fixed 68166, fixed 984114⟩⟩,
    ⟨fixed 603445, ⟨fixed 1423012, fixed 1376593, fixed 252439, fixed 1853391, fixed 92699, fixed 991067⟩⟩,
    ⟨fixed 643406, ⟨fixed 1343956, fixed 1295617, fixed 273730, fixed 1699221, fixed 121190, fixed 994143⟩⟩,
    ⟨fixed 675832, ⟨fixed 1273221, fixed 1223638, fixed 294160, fixed 1562942, fixed 153372, fixed 995552⟩⟩,
    ⟨fixed 702248, ⟨fixed 1209560, fixed 1159236, fixed 313727, fixed 1442187, fixed 188906, fixed 995874⟩⟩,
    ⟨fixed 722871, ⟨fixed 1151962, fixed 1101274, fixed 332449, fixed 1335030, fixed 227430, fixed 990621⟩⟩,
    ⟨fixed 729936, ⟨fixed 1099600, fixed 1048832, fixed 350348, fixed 1239870, fixed 268565, fixed 922796⟩⟩,
    ⟨fixed 624295, ⟨fixed 1051792, fixed 1001158, fixed 367455, fixed 1155368, fixed 311948, fixed 584607⟩⟩], fixed 484406, fixed 387817, ⟨fixed 1612747, fixed 1573249, fixed 207372, fixed 2228061, fixed 47766, fixed 0⟩, ⟨fixed 1736804, fixed 1685624, fixed 185330, fixed 2475017, fixed 32803, fixed 0⟩⟩, ⟨fixed 752617, fixed 1247480, fixed 1468366, fixed 1024645, fixed 143399, fixed 1886⟩, fixed 5, fixed 440792⟩
theorem result14_6120 : Covers 14 15 (fixed 6120000).value (fixed 6273000).value :=
  covered strip14_6120 witness14_6120 (by decide +kernel) (by decide)

def strip14_6273 : Strip := ⟨14, 15, fixed 6273000, fixed 6460000⟩
def witness14_6273 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 72579, ⟨fixed 2202775, fixed 2083238, fixed 124528, fixed 3405716, fixed 8477, fixed 1217424⟩⟩,
    ⟨fixed 176719, ⟨fixed 2002523, fixed 1909635, fixed 148136, fixed 3005471, fixed 15433, fixed 1061480⟩⟩,
    ⟨fixed 302589, ⟨fixed 1835646, fixed 1762740, fixed 171576, fixed 2672230, fixed 25464, fixed 985708⟩⟩,
    ⟨fixed 419811, ⟨fixed 1694443, fixed 1636830, fixed 194597, fixed 2390728, fixed 38906, fixed 968045⟩⟩,
    ⟨fixed 510204, ⟨fixed 1573411, fixed 1527707, fixed 217034, fixed 2150112, fixed 55925, fixed 972988⟩⟩,
    ⟨fixed 573035, ⟨fixed 1475073, fixed 1425860, fixed 240303, fixed 1955828, fixed 78858, fixed 986125⟩⟩,
    ⟨fixed 619966, ⟨fixed 1388304, fixed 1336744, fixed 262701, fixed 1785736, fixed 106124, fixed 992059⟩⟩,
    ⟨fixed 657053, ⟨fixed 1311176, fixed 1258112, fixed 284192, fixed 1636169, fixed 137481, fixed 994561⟩⟩,
    ⟨fixed 686994, ⟨fixed 1242167, fixed 1188217, fixed 304766, fixed 1504243, fixed 172590, fixed 995710⟩⟩,
    ⟨fixed 711043, ⟨fixed 1180059, fixed 1125679, fixed 324434, fixed 1387642, fixed 211066, fixed 995921⟩⟩,
    ⟨fixed 729294, ⟨fixed 1123866, fixed 1069395, fixed 343218, fixed 1284476, fixed 252498, fixed 990672⟩⟩,
    ⟨fixed 733942, ⟨fixed 1072781, fixed 1018471, fixed 361148, fixed 1193168, fixed 296479, fixed 922775⟩⟩,
    ⟨fixed 625235, ⟨fixed 1026138, fixed 972177, fixed 378260, fixed 1112392, fixed 342623, fixed 586931⟩⟩], fixed 510204, fixed 419811, ⟨fixed 1573411, fixed 1527707, fixed 217034, fixed 2150112, fixed 55925, fixed 0⟩, ⟨fixed 1694443, fixed 1636830, fixed 194597, fixed 2390728, fixed 38906, fixed 0⟩⟩, ⟨fixed 734260, fixed 1299573, fixed 1425860, fixed 1131388, fixed 121234, fixed 1564⟩, fixed 5, fixed 422111⟩
theorem result14_6273 : Covers 14 15 (fixed 6273000).value (fixed 6460000).value :=
  covered strip14_6273 witness14_6273 (by decide +kernel) (by decide)

def strip14_6460 : Strip := ⟨14, 15, fixed 6460000, fixed 6676000⟩
def witness14_6460 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 91112, ⟨fixed 2139011, fixed 2015835, fixed 133211, fixed 3278263, fixed 10780, fixed 1160460⟩⟩,
    ⟨fixed 211464, ⟨fixed 1944555, fixed 1847849, fixed 157577, fixed 2889707, fixed 19189, fixed 1026618⟩⟩,
    ⟨fixed 343074, ⟨fixed 1782509, fixed 1705707, fixed 181645, fixed 2566300, fixed 31066, fixed 972230⟩⟩,
    ⟨fixed 455631, ⟨fixed 1645393, fixed 1583870, fixed 205181, fixed 2293243, fixed 46703, fixed 967714⟩⟩,
    ⟨fixed 538768, ⟨fixed 1527865, fixed 1478279, fixed 228031, fixed 2060028, fixed 66200, fixed 975823⟩⟩,
    ⟨fixed 595855, ⟨fixed 1432374, fixed 1379727, fixed 251649, fixed 1872025, fixed 92142, fixed 988139⟩⟩,
    ⟨fixed 638809, ⟨fixed 1348117, fixed 1293494, fixed 274312, fixed 1707723, fixed 122607, fixed 992978⟩⟩,
    ⟨fixed 672793, ⟨fixed 1273221, fixed 1217406, fixed 295998, fixed 1563570, fixed 157269, fixed 994931⟩⟩,
    ⟨fixed 699958, ⟨fixed 1206210, fixed 1149772, fixed 316710, fixed 1436767, fixed 195722, fixed 995836⟩⟩,
    ⟨fixed 721296, ⟨fixed 1145899, fixed 1089258, fixed 336468, fixed 1325053, fixed 237521, fixed 995929⟩⟩,
    ⟨fixed 736763, ⟨fixed 1091333, fixed 1034795, fixed 355301, fixed 1226578, fixed 282208, fixed 990655⟩⟩,
    ⟨fixed 738462, ⟨fixed 1041727, fixed 985519, fixed 373247, fixed 1139788, fixed 329349, fixed 922496⟩⟩,
    ⟨fixed 625695, ⟨fixed 996434, fixed 940722, fixed 390347, fixed 1063369, fixed 378533, fixed 590112⟩⟩], fixed 538768, fixed 455631, ⟨fixed 1527865, fixed 1478279, fixed 228031, fixed 2060028, fixed 66200, fixed 0⟩, ⟨fixed 1645393, fixed 1583870, fixed 205181, fixed 2293243, fixed 46703, fixed 0⟩⟩, ⟨fixed 713005, fixed 1359744, fixed 1379727, fixed 1259433, fixed 99846, fixed 1260⟩, fixed 4, fixed 402195⟩
theorem result14_6460 : Covers 14 15 (fixed 6460000).value (fixed 6676000).value :=
  covered strip14_6460 witness14_6460 (by decide +kernel) (by decide)

end Strip
end
end HeatKernel.FirstFoot.Ensemble
