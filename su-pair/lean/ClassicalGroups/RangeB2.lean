/-
Closed-strip comparisons for sizes 16 through 19, part 2.
-/
import ClassicalGroups.RangeB1

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip

def strip16_5838 : Strip := ⟨16, 19, fixed 5838000, fixed 5997000⟩
def witness16_5838 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 47318, ⟨fixed 2254198, fixed 2084496, fixed 124371, fixed 3508564, fixed 8632, fixed 1269568⟩⟩,
    ⟨fixed 120147, ⟨fixed 2080798, fixed 1954215, fixed 141677, fixed 3161934, fixed 13417, fixed 1114596⟩⟩,
    ⟨fixed 220513, ⟨fixed 1932170, fixed 1839261, fixed 158936, fixed 2864964, fixed 19733, fixed 1019993⟩⟩,
    ⟨fixed 329697, ⟨fixed 1803359, fixed 1737080, fixed 176035, fixed 2607793, fixed 27721, fixed 977808⟩⟩,
    ⟨fixed 424249, ⟨fixed 1690649, fixed 1645655, fixed 192888, fixed 2383041, fixed 37472, fixed 966838⟩⟩,
    ⟨fixed 490664, ⟨fixed 1606117, fixed 1548851, fixed 212493, fixed 2215193, fixed 52452, fixed 981573⟩⟩,
    ⟨fixed 538998, ⟨fixed 1529635, fixed 1462804, fixed 231587, fixed 2063991, fixed 70517, fixed 989924⟩⟩,
    ⟨fixed 576472, ⟨fixed 1460106, fixed 1385814, fixed 250122, fixed 1927364, fixed 91660, fixed 993724⟩⟩,
    ⟨fixed 606712, ⟨fixed 1396623, fixed 1316523, fixed 268067, fixed 1803613, fixed 115792, fixed 995268⟩⟩,
    ⟨fixed 631212, ⟨fixed 1338431, fixed 1253832, fixed 285411, fixed 1691333, fixed 142776, fixed 994736⟩⟩,
    ⟨fixed 649068, ⟨fixed 1284894, fixed 1196839, fixed 302149, fixed 1589343, fixed 172425, fixed 983907⟩⟩,
    ⟨fixed 646035, ⟨fixed 1235475, fixed 1144803, fixed 318288, fixed 1496643, fixed 204536, fixed 902642⟩⟩,
    ⟨fixed 517210, ⟨fixed 1189716, fixed 1097103, fixed 333838, fixed 1412371, fixed 238884, fixed 624537⟩⟩], fixed 424249, fixed 329697, ⟨fixed 1690649, fixed 1645655, fixed 192888, fixed 2383041, fixed 37472, fixed 0⟩, ⟨fixed 1803359, fixed 1737080, fixed 176035, fixed 2607793, fixed 27721, fixed 0⟩⟩, ⟨fixed 800835, fixed 1156673, fixed 1548851, fixed 819865, fixed 208758, fixed 2485⟩, fixed 4, fixed 489375⟩
theorem result16_5838 : Covers 16 19 (fixed 5838000).value (fixed 5997000).value :=
  covered strip16_5838 witness16_5838 (by decide +kernel) (by decide)

def strip16_5997 : Strip := ⟨16, 19, fixed 5997000, fixed 6222000⟩
def witness16_5997 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 61098, ⟨fixed 2194432, fixed 2009117, fixed 134109, fixed 3389121, fixed 11360, fixed 1214040⟩⟩,
    ⟨fixed 148351, ⟨fixed 2025630, fixed 1883547, fixed 152051, fixed 3051762, fixed 17329, fixed 1075657⟩⟩,
    ⟨fixed 258052, ⟨fixed 1880942, fixed 1772750, fixed 169867, fixed 2762789, fixed 25067, fixed 999047⟩⟩,
    ⟨fixed 367262, ⟨fixed 1755546, fixed 1674264, fixed 187448, fixed 2512617, fixed 34700, fixed 972074⟩⟩,
    ⟨fixed 455961, ⟨fixed 1645824, fixed 1586144, fixed 204715, fixed 2294072, fixed 46292, fixed 968178⟩⟩,
    ⟨fixed 515642, ⟨fixed 1563533, fixed 1492842, fixed 224735, fixed 2131096, fixed 63906, fixed 984044⟩⟩,
    ⟨fixed 558869, ⟨fixed 1489079, fixed 1409906, fixed 244168, fixed 1984470, fixed 84868, fixed 991401⟩⟩,
    ⟨fixed 592486, ⟨fixed 1421394, fixed 1335700, fixed 262976, fixed 1852192, fixed 109111, fixed 994403⟩⟩,
    ⟨fixed 619472, ⟨fixed 1359594, fixed 1268915, fixed 281138, fixed 1732616, fixed 136494, fixed 995561⟩⟩,
    ⟨fixed 640960, ⟨fixed 1302945, fixed 1208491, fixed 298649, fixed 1624381, fixed 166827, fixed 994885⟩⟩,
    ⟨fixed 655893, ⟨fixed 1250827, fixed 1153559, fixed 315513, fixed 1526335, fixed 199881, fixed 984092⟩⟩,
    ⟨fixed 649960, ⟨fixed 1202718, fixed 1103404, fixed 331741, fixed 1437499, fixed 235409, fixed 902893⟩⟩,
    ⟨fixed 517798, ⟨fixed 1158173, fixed 1057429, fixed 347349, fixed 1357029, fixed 273159, fixed 627618⟩⟩], fixed 455961, fixed 367262, ⟨fixed 1645824, fixed 1586144, fixed 204715, fixed 2294072, fixed 46292, fixed 0⟩, ⟨fixed 1755546, fixed 1674264, fixed 187448, fixed 2512617, fixed 34700, fixed 0⟩⟩, ⟨fixed 779602, fixed 1218829, fixed 1492842, fixed 927026, fixed 170296, fixed 1984⟩, fixed 5, fixed 464559⟩
theorem result16_5997 : Covers 16 19 (fixed 5997000).value (fixed 6222000).value :=
  covered strip16_5997 witness16_5997 (by decide +kernel) (by decide)

def strip16_6222 : Strip := ⟨16, 19, fixed 6222000, fixed 6499000⟩
def witness16_6222 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 83688, ⟨fixed 2115077, fixed 1923484, fixed 146099, fixed 3230567, fixed 15422, fixed 1143436⟩⟩,
    ⟨fixed 191384, ⟨fixed 1952379, fixed 1803266, fixed 164761, fixed 2905541, fixed 23028, fixed 1029823⟩⟩,
    ⟨fixed 310496, ⟨fixed 1812923, fixed 1697192, fixed 183199, fixed 2627218, fixed 32692, fixed 978406⟩⟩,
    ⟨fixed 416199, ⟨fixed 1692062, fixed 1602903, fixed 201313, fixed 2386378, fixed 44504, fixed 969237⟩⟩,
    ⟨fixed 496296, ⟨fixed 1586308, fixed 1518540, fixed 219033, fixed 2176121, fixed 58493, fixed 971296⟩⟩,
    ⟨fixed 547903, ⟨fixed 1506993, fixed 1429214, fixed 239499, fixed 2019676, fixed 79489, fixed 987064⟩⟩,
    ⟨fixed 585336, ⟨fixed 1435231, fixed 1349813, fixed 259290, fixed 1879187, fixed 104103, fixed 992946⟩⟩,
    ⟨fixed 614513, ⟨fixed 1369994, fixed 1278770, fixed 278381, fixed 1752742, fixed 132194, fixed 995078⟩⟩,
    ⟨fixed 637643, ⟨fixed 1310429, fixed 1214832, fixed 296761, fixed 1638761, fixed 163552, fixed 995850⟩⟩,
    ⟨fixed 655483, ⟨fixed 1255828, fixed 1156982, fixed 314435, fixed 1535932, fixed 197925, fixed 995069⟩⟩,
    ⟨fixed 666860, ⟨fixed 1205595, fixed 1104392, fixed 331414, fixed 1443140, fixed 235032, fixed 984504⟩⟩,
    ⟨fixed 657572, ⟨fixed 1159226, fixed 1056375, fixed 347715, fixed 1359430, fixed 274580, fixed 903612⟩⟩,
    ⟨fixed 521522, ⟨fixed 1116291, fixed 1012359, fixed 363362, fixed 1283969, fixed 316287, fixed 630434⟩⟩], fixed 496296, fixed 416199, ⟨fixed 1586308, fixed 1518540, fixed 219033, fixed 2176121, fixed 58493, fixed 0⟩, ⟨fixed 1692062, fixed 1602903, fixed 201313, fixed 2386378, fixed 44504, fixed 0⟩⟩, ⟨fixed 751411, fixed 1295350, fixed 1429214, fixed 1082360, fixed 133043, fixed 1504⟩, fixed 4, fixed 435057⟩
theorem result16_6222 : Covers 16 19 (fixed 6222000).value (fixed 6499000).value :=
  covered strip16_6222 witness16_6222 (by decide +kernel) (by decide)

def strip16_6499 : Strip := ⟨16, 19, fixed 6499000, fixed 6815000⟩
def witness16_6499 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 114796, ⟨fixed 2024928, fixed 1834295, fixed 159728, fixed 3050530, fixed 21096, fixed 1070419⟩⟩,
    ⟨fixed 245760, ⟨fixed 1869165, fixed 1719652, fixed 179130, fixed 2739567, fixed 30808, fixed 986915⟩⟩,
    ⟨fixed 370293, ⟨fixed 1735653, fixed 1618496, fixed 198198, fixed 2473412, fixed 42887, fixed 964171⟩⟩,
    ⟨fixed 468293, ⟨fixed 1619943, fixed 1528579, fixed 216845, fixed 2243256, fixed 57378, fixed 970554⟩⟩,
    ⟨fixed 538716, ⟨fixed 1518697, fixed 1448128, fixed 235011, fixed 2042513, fixed 74256, fixed 975237⟩⟩,
    ⟨fixed 582460, ⟨fixed 1442762, fixed 1362944, fixed 255908, fixed 1893630, fixed 99277, fixed 989770⟩⟩,
    ⟨fixed 614289, ⟨fixed 1374059, fixed 1287224, fixed 276037, fixed 1760277, fixed 128155, fixed 994146⟩⟩,
    ⟨fixed 638928, ⟨fixed 1311602, fixed 1219476, fixed 295386, fixed 1640630, fixed 160665, fixed 995560⟩⟩,
    ⟨fixed 657895, ⟨fixed 1254576, fixed 1158502, fixed 313958, fixed 1533184, fixed 196520, fixed 996019⟩⟩,
    ⟨fixed 671626, ⟨fixed 1202302, fixed 1103335, fixed 331764, fixed 1436670, fixed 235394, fixed 995126⟩⟩,
    ⟨fixed 678812, ⟨fixed 1154210, fixed 1053183, fixed 348827, fixed 1350010, fixed 276961, fixed 984671⟩⟩,
    ⟨fixed 665189, ⟨fixed 1109817, fixed 1007393, fixed 365171, fixed 1272269, fixed 320887, fixed 903802⟩⟩,
    ⟨fixed 523588, ⟨fixed 1068713, fixed 965418, fixed 380825, fixed 1202627, fixed 366856, fixed 635220⟩⟩], fixed 538716, fixed 468293, ⟨fixed 1518697, fixed 1448128, fixed 235011, fixed 2042513, fixed 74256, fixed 0⟩, ⟨fixed 1619943, fixed 1528579, fixed 216845, fixed 2243256, fixed 57378, fixed 0⟩⟩, ⟨fixed 719384, fixed 1382645, fixed 1362944, fixed 1263626, fixed 100256, fixed 1096⟩, fixed 4, fixed 406691⟩
theorem result16_6499 : Covers 16 19 (fixed 6499000).value (fixed 6815000).value :=
  covered strip16_6499 witness16_6499 (by decide +kernel) (by decide)

def strip16_6815 : Strip := ⟨16, 19, fixed 6815000, fixed 7147000⟩
def witness16_6815 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 153296, ⟨fixed 1931036, fixed 1749087, fixed 173934, fixed 2863143, fixed 28291, fixed 1000126⟩⟩,
    ⟨fixed 306631, ⟨fixed 1782495, fixed 1639769, fixed 194026, fixed 2566894, fixed 40449, fixed 952477⟩⟩,
    ⟨fixed 430823, ⟨fixed 1655174, fixed 1543312, fixed 213674, fixed 2313500, fixed 55267, fixed 957764⟩⟩,
    ⟨fixed 518624, ⟨fixed 1544829, fixed 1457572, fixed 232802, fixed 2094578, fixed 72727, fixed 974648⟩⟩,
    ⟨fixed 580130, ⟨fixed 1448277, fixed 1380858, fixed 251364, fixed 1903862, fixed 92743, fixed 978854⟩⟩,
    ⟨fixed 617103, ⟨fixed 1375864, fixed 1299631, fixed 272634, fixed 1763030, fixed 122082, fixed 991796⟩⟩,
    ⟨fixed 643953, ⟨fixed 1310346, fixed 1227429, fixed 293047, fixed 1637291, fixed 155453, fixed 994953⟩⟩,
    ⟨fixed 664305, ⟨fixed 1250785, fixed 1162827, fixed 312603, fixed 1524915, fixed 192534, fixed 995844⟩⟩,
    ⟨fixed 679137, ⟨fixed 1196403, fixed 1104686, fixed 331316, fixed 1424457, fixed 232961, fixed 996052⟩⟩,
    ⟨fixed 688609, ⟨fixed 1146553, fixed 1052082, fixed 349211, fixed 1334694, fixed 276357, fixed 995041⟩⟩,
    ⟨fixed 691253, ⟨fixed 1100691, fixed 1004260, fixed 366317, fixed 1254574, fixed 322343, fixed 984541⟩⟩,
    ⟨fixed 672527, ⟨fixed 1058357, fixed 960596, fixed 382666, fixed 1183179, fixed 370555, fixed 903321⟩⟩,
    ⟨fixed 523764, ⟨fixed 1019159, fixed 920571, fixed 398293, fixed 1119694, fixed 420652, fixed 642012⟩⟩], fixed 580130, fixed 518624, ⟨fixed 1448277, fixed 1380858, fixed 251364, fixed 1903862, fixed 92743, fixed 0⟩, ⟨fixed 1544829, fixed 1457572, fixed 232802, fixed 2094578, fixed 72727, fixed 0⟩⟩, ⟨fixed 686027, fixed 1474360, fixed 1299631, fixed 1458451, fixed 74448, fixed 787⟩, fixed 5, fixed 381392⟩
theorem result16_6815 : Covers 16 19 (fixed 6815000).value (fixed 7147000).value :=
  covered strip16_6815 witness16_6815 (by decide +kernel) (by decide)

def strip16_7147 : Strip := ⟨16, 19, fixed 7147000, fixed 7471000⟩
def witness16_7147 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 195389, ⟨fixed 1841334, fixed 1673233, fixed 187641, fixed 2684277, fixed 36545, fixed 938547⟩⟩,
    ⟨fixed 366764, ⟨fixed 1699693, fixed 1568656, fixed 208326, fixed 2402166, fixed 51275, fixed 928676⟩⟩,
    ⟨fixed 485822, ⟨fixed 1578286, fixed 1476382, fixed 228464, fixed 2161062, fixed 68907, fixed 957434⟩⟩,
    ⟨fixed 563522, ⟨fixed 1473067, fixed 1394360, fixed 247993, fixed 1952989, fixed 89356, fixed 979396⟩⟩,
    ⟨fixed 618002, ⟨fixed 1381001, fixed 1320973, fixed 266877, fixed 1771983, fixed 112469, fixed 981495⟩⟩,
    ⟨fixed 649611, ⟨fixed 1311951, fixed 1243269, fixed 288441, fixed 1639014, fixed 146027, fixed 993136⟩⟩,
    ⟨fixed 672304, ⟨fixed 1249477, fixed 1174198, fixed 309068, fixed 1520737, fixed 183704, fixed 995432⟩⟩,
    ⟨fixed 688857, ⟨fixed 1192682, fixed 1112398, fixed 328771, fixed 1415490, fixed 225098, fixed 995966⟩⟩,
    ⟨fixed 699855, ⟨fixed 1140827, fixed 1056778, fixed 347575, fixed 1321885, fixed 269780, fixed 995976⟩⟩,
    ⟨fixed 705223, ⟨fixed 1093292, fixed 1006455, fixed 365514, fixed 1238728, fixed 317322, fixed 994811⟩⟩,
    ⟨fixed 703274, ⟨fixed 1049561, fixed 960707, fixed 382624, fixed 1164991, fixed 367310, fixed 984069⟩⟩,
    ⟨fixed 678920, ⟨fixed 1009193, fixed 918937, fixed 398944, fixed 1099760, fixed 419352, fixed 902043⟩⟩,
    ⟨fixed 521558, ⟨fixed 971816, fixed 880648, fixed 414516, fixed 1042230, fixed 473106, fixed 650856⟩⟩], fixed 618002, fixed 563522, ⟨fixed 1381001, fixed 1320973, fixed 266877, fixed 1771983, fixed 112469, fixed 0⟩, ⟨fixed 1473067, fixed 1394360, fixed 247993, fixed 1952989, fixed 89356, fixed 0⟩⟩, ⟨fixed 654160, fixed 1563865, fixed 1243269, fixed 1653171, fixed 55422, fixed 569⟩, fixed 5, fixed 359625⟩
theorem result16_7147 : Covers 16 19 (fixed 7147000).value (fixed 7471000).value :=
  covered strip16_7147 witness16_7147 (by decide +kernel) (by decide)

end Strip
end
end HeatKernel.FirstFoot.Ensemble
