/-
Closed-strip comparisons for sizes 32 through 48, part 1.
-/
import ClassicalGroups.StripLine

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip

def strip32_5300 : Strip := ⟨32, 48, fixed 5300000, fixed 5496000⟩
def witness32_5300 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 33013, ⟨fixed 2128303, fixed 1958911, fixed 141013, fixed 3256942, fixed 13468, fixed 1150712⟩⟩,
    ⟨fixed 75977, ⟨fixed 2054914, fixed 1915379, fixed 147288, fixed 3110249, fixed 15477, fixed 1083326⟩⟩,
    ⟨fixed 131603, ⟨fixed 1986417, fixed 1873741, fixed 153550, fixed 2973356, fixed 17673, fixed 1031951⟩⟩,
    ⟨fixed 195639, ⟨fixed 1922339, fixed 1833874, fixed 159795, fixed 2845320, fixed 20061, fixed 997136⟩⟩,
    ⟨fixed 258555, ⟨fixed 1862266, fixed 1795668, fixed 166018, fixed 2725313, fixed 22644, fixed 975948⟩⟩,
    ⟨fixed 309034, ⟨fixed 1824260, fixed 1741254, fixed 175302, fixed 2649580, fixed 27578, fixed 981954⟩⟩,
    ⟨fixed 348360, ⟨fixed 1787775, fixed 1690040, fixed 184514, fixed 2576962, fixed 33174, fixed 987543⟩⟩,
    ⟨fixed 379008, ⟨fixed 1752721, fixed 1641754, fixed 193642, fixed 2507292, fixed 39459, fixed 990694⟩⟩,
    ⟨fixed 402603, ⟨fixed 1719015, fixed 1596149, fixed 202677, fixed 2440415, fixed 46452, fixed 990025⟩⟩,
    ⟨fixed 418167, ⟨fixed 1686580, fixed 1553010, fixed 211612, fixed 2376190, fixed 54170, fixed 981537⟩⟩,
    ⟨fixed 418291, ⟨fixed 1655347, fixed 1512141, fixed 220439, fixed 2314494, fixed 62624, fixed 952719⟩⟩,
    ⟨fixed 378862, ⟨fixed 1625250, fixed 1473368, fixed 229154, fixed 2255208, fixed 71820, fixed 879393⟩⟩,
    ⟨fixed 248047, ⟨fixed 1596228, fixed 1436534, fixed 237752, fixed 2198223, fixed 81761, fixed 763688⟩⟩], fixed 258555, fixed 195639, ⟨fixed 1862266, fixed 1795668, fixed 166018, fixed 2725313, fixed 22644, fixed 0⟩, ⟨fixed 1922339, fixed 1833874, fixed 159795, fixed 2845320, fixed 20061, fixed 0⟩⟩, ⟨fixed 911736, fixed 1174534, fixed 1741254, fixed 423538, fixed 1003415, fixed 4101⟩, fixed 6, fixed 943045⟩
theorem result32_5300 : Covers 32 48 (fixed 5300000).value (fixed 5496000).value :=
  covered strip32_5300 witness32_5300 (by decide +kernel) (by decide)

def strip32_5496 : Strip := ⟨32, 48, fixed 5496000, fixed 5811000⟩
def witness32_5496 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 55461, ⟨fixed 2052403, fixed 1852723, fixed 156811, fixed 3105418, fixed 19862, fixed 1085356⟩⟩,
    ⟨fixed 120390, ⟨fixed 1981631, fixed 1811551, fixed 163402, fixed 2964018, fixed 22611, fixed 1031450⟩⟩,
    ⟨fixed 192892, ⟨fixed 1915576, fixed 1772170, fixed 169965, fixed 2832077, fixed 25588, fixed 997178⟩⟩,
    ⟨fixed 264306, ⟨fixed 1853784, fixed 1734464, fixed 176496, fixed 2708690, fixed 28796, fixed 980198⟩⟩,
    ⟨fixed 325253, ⟨fixed 1795853, fixed 1698329, fixed 182991, fixed 2593056, fixed 32237, fixed 971876⟩⟩,
    ⟨fixed 367906, ⟨fixed 1759203, fixed 1646865, fixed 192654, fixed 2520206, fixed 38802, fixed 984122⟩⟩,
    ⟨fixed 398877, ⟨fixed 1724019, fixed 1598427, fixed 202216, fixed 2450397, fixed 46164, fixed 991032⟩⟩,
    ⟨fixed 422695, ⟨fixed 1690215, fixed 1552758, fixed 211665, fixed 2383471, fixed 54341, fixed 993890⟩⟩,
    ⟨fixed 441349, ⟨fixed 1657711, fixed 1509626, fixed 220994, fixed 2319286, fixed 63348, fixed 993151⟩⟩,
    ⟨fixed 453959, ⟨fixed 1626433, fixed 1468825, fixed 230197, fixed 2257708, fixed 73192, fixed 985572⟩⟩,
    ⟨fixed 453471, ⟨fixed 1596314, fixed 1430172, fixed 239269, fixed 2198620, fixed 83877, fixed 957921⟩⟩,
    ⟨fixed 414821, ⟨fixed 1567290, fixed 1393501, fixed 248206, fixed 2141911, fixed 95400, fixed 880232⟩⟩,
    ⟨fixed 276808, ⟨fixed 1539303, fixed 1358663, fixed 257006, fixed 2087479, fixed 107755, fixed 749292⟩⟩], fixed 325253, fixed 264306, ⟨fixed 1795853, fixed 1698329, fixed 182991, fixed 2593056, fixed 32237, fixed 0⟩, ⟨fixed 1853784, fixed 1734464, fixed 176496, fixed 2708690, fixed 28796, fixed 0⟩⟩, ⟨fixed 879221, fixed 1272960, fixed 1646865, fixed 589155, fixed 366197, fixed 2993⟩, fixed 4, fixed 625572⟩
theorem result32_5496 : Covers 32 48 (fixed 5496000).value (fixed 5811000).value :=
  covered strip32_5496 witness32_5496 (by decide +kernel) (by decide)

def strip32_5811 : Strip := ⟨32, 48, fixed 5811000, fixed 5997000⟩
def witness32_5811 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 107111, ⟨fixed 1941148, fixed 1795260, fixed 166086, fixed 2883112, fixed 23642, fixed 989402⟩⟩,
    ⟨fixed 211952, ⟨fixed 1874212, fixed 1755365, fixed 172846, fixed 2749425, fixed 26777, fixed 966288⟩⟩,
    ⟨fixed 302503, ⟨fixed 1811738, fixed 1717205, fixed 179569, fixed 2624692, fixed 30155, fixed 966141⟩⟩,
    ⟨fixed 372570, ⟨fixed 1753295, fixed 1680669, fixed 186251, fixed 2508055, fixed 33778, fixed 974038⟩⟩,
    ⟨fixed 423293, ⟨fixed 1698504, fixed 1645655, fixed 192888, fixed 2398759, fixed 37646, fixed 976687⟩⟩,
    ⟨fixed 454281, ⟨fixed 1663841, fixed 1595786, fixed 202751, fixed 2329995, fixed 45027, fixed 990416⟩⟩,
    ⟨fixed 476563, ⟨fixed 1630564, fixed 1548851, fixed 212493, fixed 2264132, fixed 53250, fixed 995542⟩⟩,
    ⟨fixed 494597, ⟨fixed 1598592, fixed 1504598, fixed 222108, fixed 2201024, fixed 62332, fixed 997103⟩⟩,
    ⟨fixed 509767, ⟨fixed 1567850, fixed 1462804, fixed 231587, fixed 2140539, fixed 72279, fixed 996587⟩⟩,
    ⟨fixed 521459, ⟨fixed 1538268, fixed 1423269, fixed 240927, fixed 2082554, fixed 83096, fixed 991587⟩⟩,
    ⟨fixed 524379, ⟨fixed 1509782, fixed 1385814, fixed 250122, fixed 2026959, fixed 94779, fixed 968533⟩⟩,
    ⟨fixed 494299, ⟨fixed 1482331, fixed 1350280, fixed 259169, fixed 1973648, fixed 107318, fixed 883407⟩⟩,
    ⟨fixed 348957, ⟨fixed 1455861, fixed 1316523, fixed 268067, fixed 1922528, fixed 120703, fixed 708251⟩⟩], fixed 423293, fixed 372570, ⟨fixed 1698504, fixed 1645655, fixed 192888, fixed 2398759, fixed 37646, fixed 0⟩, ⟨fixed 1753295, fixed 1680669, fixed 186251, fixed 2508055, fixed 33778, fixed 0⟩⟩, ⟨fixed 831561, fixed 1107947, fixed 1595786, fixed 954179, fixed 429623, fixed 2485⟩, fixed 3, fixed 548253⟩
theorem result32_5811 : Covers 32 48 (fixed 5811000).value (fixed 5997000).value :=
  covered strip32_5811 witness32_5811 (by decide +kernel) (by decide)

def strip32_5997 : Strip := ⟨32, 48, fixed 5997000, fixed 6585000⟩
def witness32_5997 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 123081, ⟨fixed 1880942, fixed 1634954, fixed 194963, fixed 2763951, fixed 43514, fixed 962678⟩⟩,
    ⟨fixed 236975, ⟨fixed 1816082, fixed 1598622, fixed 202176, fixed 2634646, fixed 48591, fixed 951827⟩⟩,
    ⟨fixed 328038, ⟨fixed 1755546, fixed 1563869, fixed 209326, fixed 2514047, fixed 53985, fixed 961744⟩⟩,
    ⟨fixed 394003, ⟨fixed 1698915, fixed 1530595, fixed 216408, fixed 2401322, fixed 59691, fixed 974272⟩⟩,
    ⟨fixed 439695, ⟨fixed 1645824, fixed 1498708, fixed 223420, fixed 2295743, fixed 65706, fixed 976956⟩⟩,
    ⟨fixed 465124, ⟨fixed 1612236, fixed 1453292, fixed 233801, fixed 2229740, fixed 77215, fixed 991027⟩⟩,
    ⟨fixed 482207, ⟨fixed 1579991, fixed 1410548, fixed 244011, fixed 2166654, fixed 89817, fixed 995810⟩⟩,
    ⟨fixed 495251, ⟨fixed 1549011, fixed 1370247, fixed 254046, fixed 2106352, fixed 103509, fixed 997041⟩⟩,
    ⟨fixed 505366, ⟨fixed 1519223, fixed 1332184, fixed 263902, fixed 2048711, fixed 118278, fixed 996099⟩⟩,
    ⟨fixed 511540, ⟨fixed 1490558, fixed 1296179, fixed 273577, fixed 1993616, fixed 134107, fixed 990105⟩⟩,
    ⟨fixed 507592, ⟨fixed 1462955, fixed 1262069, fixed 283069, fixed 1940964, fixed 150971, fixed 965214⟩⟩,
    ⟨fixed 468331, ⟨fixed 1436356, fixed 1229709, fixed 292379, fixed 1890660, fixed 168843, fixed 883381⟩⟩,
    ⟨fixed 319839, ⟨fixed 1410707, fixed 1198966, fixed 301507, fixed 1842611, fixed 187692, fixed 732134⟩⟩], fixed 439695, fixed 394003, ⟨fixed 1645824, fixed 1498708, fixed 223420, fixed 2295743, fixed 65706, fixed 0⟩, ⟨fixed 1698915, fixed 1530595, fixed 216408, fixed 2401322, fixed 59691, fixed 0⟩⟩, ⟨fixed 805769, fixed 1265605, fixed 1453292, fixed 916055, fixed 243608, fixed 1380⟩, fixed 6, fixed 508807⟩
theorem result32_5997 : Covers 32 48 (fixed 5997000).value (fixed 6585000).value :=
  covered strip32_5997 witness32_5997 (by decide +kernel) (by decide)

def strip32_6585 : Strip := ⟨32, 48, fixed 6585000, fixed 7173000⟩
def witness32_6585 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 214398, ⟨fixed 1712986, fixed 1500930, fixed 222924, fixed 2430178, fixed 67781, fixed 857063⟩⟩,
    ⟨fixed 367506, ⟨fixed 1653917, fixed 1467576, fixed 230485, fixed 2312795, fixed 74803, fixed 909463⟩⟩,
    ⟨fixed 454069, ⟨fixed 1598787, fixed 1435672, fixed 237957, fixed 2203381, fixed 82175, fixed 959561⟩⟩,
    ⟨fixed 503909, ⟨fixed 1547213, fixed 1405126, fixed 245338, fixed 2101175, fixed 89888, fixed 983044⟩⟩,
    ⟨fixed 536662, ⟨fixed 1498863, fixed 1375852, fixed 252626, fixed 2005520, fixed 97930, fixed 983616⟩⟩,
    ⟨fixed 551831, ⟨fixed 1468274, fixed 1334160, fixed 263381, fixed 1946352, fixed 113408, fixed 995168⟩⟩,
    ⟨fixed 561669, ⟨fixed 1438908, fixed 1294920, fixed 273921, fixed 1889974, fixed 130116, fixed 997767⟩⟩,
    ⟨fixed 569000, ⟨fixed 1410694, fixed 1257922, fixed 284246, fixed 1836270, fixed 148028, fixed 998217⟩⟩,
    ⟨fixed 574304, ⟨fixed 1383566, fixed 1222980, fixed 294353, fixed 1785132, fixed 167105, fixed 997646⟩⟩,
    ⟨fixed 576906, ⟨fixed 1357461, fixed 1189926, fixed 304245, fixed 1736456, fixed 187312, fixed 993835⟩⟩,
    ⟨fixed 572397, ⟨fixed 1332322, fixed 1158612, fixed 313923, fixed 1690148, fixed 208604, fixed 973667⟩⟩,
    ⟨fixed 537744, ⟨fixed 1308098, fixed 1128904, fixed 323389, fixed 1646122, fixed 230934, fixed 888332⟩⟩,
    ⟨fixed 382995, ⟨fixed 1284740, fixed 1100682, fixed 332646, fixed 1604294, fixed 254253, fixed 702023⟩⟩], fixed 536662, fixed 503909, ⟨fixed 1498863, fixed 1375852, fixed 252626, fixed 2005520, fixed 97930, fixed 0⟩, ⟨fixed 1547213, fixed 1405126, fixed 245338, fixed 2101175, fixed 89888, fixed 0⟩⟩, ⟨fixed 733820, fixed 1423262, fixed 1334160, fixed 1291728, fixed 147637, fixed 766⟩, fixed 5, fixed 430631⟩
theorem result32_6585 : Covers 32 48 (fixed 6585000).value (fixed 7173000).value :=
  covered strip32_6585 witness32_6585 (by decide +kernel) (by decide)

def strip32_7173 : Strip := ⟨32, 48, fixed 7173000, fixed 7761000⟩
def witness32_7173 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 295893, ⟨fixed 1572565, fixed 1387214, fixed 249772, fixed 2152768, fixed 98167, fixed 786409⟩⟩,
    ⟨fixed 465387, ⟨fixed 1518339, fixed 1356387, fixed 257591, fixed 2045551, fixed 107262, fixed 896790⟩⟩,
    ⟨fixed 538817, ⟨fixed 1467728, fixed 1326901, fixed 265300, fixed 1945693, fixed 116720, fixed 967487⟩⟩,
    ⟨fixed 577212, ⟨fixed 1420382, fixed 1298669, fixed 272896, fixed 1852499, fixed 126520, fixed 989581⟩⟩,
    ⟨fixed 603581, ⟨fixed 1375995, fixed 1271613, fixed 280381, fixed 1765362, fixed 136651, fixed 985951⟩⟩,
    ⟨fixed 612992, ⟨fixed 1347913, fixed 1233079, fixed 291395, fixed 1712331, fixed 156311, fixed 996554⟩⟩,
    ⟨fixed 618180, ⟨fixed 1320955, fixed 1196812, fixed 302157, fixed 1662017, fixed 177283, fixed 998258⟩⟩,
    ⟨fixed 621216, ⟨fixed 1295054, fixed 1162617, fixed 312668, fixed 1614310, fixed 199516, fixed 998439⟩⟩,
    ⟨fixed 622315, ⟨fixed 1270149, fixed 1130322, fixed 322931, fixed 1569109, fixed 222953, fixed 998028⟩⟩,
    ⟨fixed 620961, ⟨fixed 1246184, fixed 1099773, fixed 332948, fixed 1526322, fixed 247531, fixed 995243⟩⟩,
    ⟨fixed 613701, ⟨fixed 1223107, fixed 1070832, fixed 342725, fixed 1485859, fixed 273196, fixed 977993⟩⟩,
    ⟨fixed 579432, ⟨fixed 1200868, fixed 1043374, fixed 352266, fixed 1447631, fixed 299882, fixed 892562⟩⟩,
    ⟨fixed 420659, ⟨fixed 1179424, fixed 1017290, fixed 361575, fixed 1411559, fixed 327525, fixed 688718⟩⟩], fixed 603581, fixed 577212, ⟨fixed 1375995, fixed 1271613, fixed 280381, fixed 1765362, fixed 136651, fixed 0⟩, ⟨fixed 1420382, fixed 1298669, fixed 272896, fixed 1852499, fixed 126520, fixed 0⟩⟩, ⟨fixed 673666, fixed 1580920, fixed 1233079, fixed 1560123, fixed 88066, fixed 425⟩, fixed 6, fixed 396348⟩
theorem result32_7173 : Covers 32 48 (fixed 7173000).value (fixed 7761000).value :=
  covered strip32_7173 witness32_7173 (by decide +kernel) (by decide)

end Strip
end
end HeatKernel.FirstFoot.Ensemble
