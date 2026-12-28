/-
Closed-strip comparisons for sizes 16 through 19, part 1.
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

def strip16_4400 : Strip := ⟨16, 19, fixed 4400000, fixed 4889000⟩
def witness16_4400 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 270, ⟨fixed 2990911, fixed 2556909, fixed 77546, fixed 4981837, fixed 1732, fixed 2001850⟩⟩,
    ⟨fixed 1081, ⟨fixed 2760841, fixed 2397102, fixed 90983, fixed 4521715, fixed 3028, fixed 1768269⟩⟩,
    ⟨fixed 3553, ⟨fixed 2563638, fixed 2256096, fixed 104760, fixed 4127345, fixed 4942, fixed 1574020⟩⟩,
    ⟨fixed 10104, ⟨fixed 2392729, fixed 2130757, fixed 118749, fixed 3785594, fixed 7615, fixed 1407411⟩⟩,
    ⟨fixed 24888, ⟨fixed 2243183, fixed 2018612, fixed 132841, fixed 3486614, fixed 11179, fixed 1263037⟩⟩,
    ⟨fixed 52765, ⟨fixed 2131024, fixed 1899870, fixed 149590, fixed 3262527, fixed 17078, fixed 1159612⟩⟩,
    ⟨fixed 97486, ⟨fixed 2029547, fixed 1794321, fixed 166242, fixed 3059952, fixed 24811, fixed 1076774⟩⟩,
    ⟨fixed 157176, ⟨fixed 1937295, fixed 1699883, fixed 182706, fixed 2876033, fixed 34559, fixed 1017345⟩⟩,
    ⟨fixed 222319, ⟨fixed 1853065, fixed 1614889, fixed 198914, fixed 2708427, fixed 46454, fixed 979391⟩⟩,
    ⟨fixed 278299, ⟨fixed 1775854, fixed 1537990, fixed 214814, fixed 2555199, fixed 60574, fixed 953599⟩⟩,
    ⟨fixed 308453, ⟨fixed 1704820, fixed 1468081, fixed 230369, fixed 2414738, fixed 76950, fixed 920795⟩⟩,
    ⟨fixed 289746, ⟨fixed 1639250, fixed 1404251, fixed 245552, fixed 2285688, fixed 95568, fixed 858107⟩⟩,
    ⟨fixed 188814, ⟨fixed 1578537, fixed 1345741, fixed 260348, fixed 2166907, fixed 116384, fixed 767277⟩⟩], fixed 24888, fixed 10104, ⟨fixed 2243183, fixed 2018612, fixed 132841, fixed 3486614, fixed 11179, fixed 0⟩, ⟨fixed 2392729, fixed 2130757, fixed 118749, fixed 3785594, fixed 7615, fixed 0⟩⟩, ⟨fixed 1062562, fixed 1055637, fixed 1899870, fixed 21528, fixed 1163520, fixed 7524⟩, fixed 94295, fixed 998095⟩
theorem result16_4400 : Covers 16 19 (fixed 4400000).value (fixed 4889000).value :=
  covered strip16_4400 witness16_4400 (by decide +kernel) (by decide)

def strip16_4889 : Strip := ⟨16, 19, fixed 4889000, fixed 5214000⟩
def witness16_4889 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 3341, ⟨fixed 2691759, fixed 2397531, fixed 90944, fixed 4383550, fixed 2948, fixed 1698592⟩⟩,
    ⟨fixed 11350, ⟨fixed 2484700, fixed 2247685, fixed 105645, fixed 3969471, fixed 4954, fixed 1494668⟩⟩,
    ⟨fixed 30588, ⟨fixed 2307222, fixed 2115468, fixed 120578, fixed 3614587, fixed 7805, fixed 1321530⟩⟩,
    ⟨fixed 69496, ⟨fixed 2153407, fixed 1997942, fixed 135616, fixed 3307083, fixed 11657, fixed 1173052⟩⟩,
    ⟨fixed 132457, ⟨fixed 2018819, fixed 1892787, fixed 150653, fixed 3038112, fixed 16644, fixed 1062558⟩⟩,
    ⟨fixed 211991, ⟨fixed 1917878, fixed 1781447, fixed 168396, fixed 2836632, fixed 24685, fixed 1008001⟩⟩,
    ⟨fixed 294918, ⟨fixed 1826551, fixed 1682477, fixed 185914, fixed 2654612, fixed 34935, fixed 983640⟩⟩,
    ⟨fixed 368196, ⟨fixed 1743526, fixed 1593926, fixed 203128, fixed 2489503, fixed 47535, fixed 979302⟩⟩,
    ⟨fixed 426233, ⟨fixed 1667721, fixed 1514229, fixed 219979, fixed 2339223, fixed 62566, fixed 982040⟩⟩,
    ⟨fixed 468961, ⟨fixed 1598232, fixed 1442123, fixed 236427, fixed 2202048, fixed 80049, fixed 980891⟩⟩,
    ⟨fixed 493768, ⟨fixed 1534303, fixed 1376572, fixed 252444, fixed 2076550, fixed 99956, fixed 959609⟩⟩,
    ⟨fixed 478689, ⟨fixed 1475291, fixed 1316721, fixed 268014, fixed 1961519, fixed 122217, fixed 874535⟩⟩,
    ⟨fixed 343494, ⟨fixed 1420651, fixed 1261858, fixed 283129, fixed 1855940, fixed 146730, fixed 696792⟩⟩], fixed 132457, fixed 69496, ⟨fixed 2018819, fixed 1892787, fixed 150653, fixed 3038112, fixed 16644, fixed 0⟩, ⟨fixed 2153407, fixed 1997942, fixed 135616, fixed 3307083, fixed 11657, fixed 0⟩⟩, ⟨fixed 956284, fixed 1139840, fixed 1781447, fixed 138847, fixed 799665, fixed 5437⟩, fixed 4, fixed 892359⟩
theorem result16_4889 : Covers 16 19 (fixed 4889000).value (fixed 5214000).value :=
  covered strip16_4889 witness16_4889 (by decide +kernel) (by decide)

def strip16_5214 : Strip := ⟨16, 19, fixed 5214000, fixed 5447000⟩
def witness16_5214 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 10609, ⟨fixed 2523975, fixed 2294974, fixed 100766, fixed 4048004, fixed 4165, fixed 1532612⟩⟩,
    ⟨fixed 32519, ⟨fixed 2329824, fixed 2151538, fixed 116307, fixed 3659765, fixed 6823, fixed 1342460⟩⟩,
    ⟨fixed 76702, ⟨fixed 2163408, fixed 2024977, fixed 131998, fixed 3327046, fixed 10511, fixed 1181591⟩⟩,
    ⟨fixed 148742, ⟨fixed 2019181, fixed 1912478, fixed 147715, fixed 3038783, fixed 15386, fixed 1066463⟩⟩,
    ⟨fixed 240554, ⟨fixed 1892982, fixed 1811822, fixed 163358, fixed 2786685, fixed 21577, fixed 994628⟩⟩,
    ⟨fixed 329782, ⟨fixed 1798333, fixed 1705244, fixed 181730, fixed 2597963, fixed 31400, fixed 977844⟩⟩,
    ⟨fixed 404398, ⟨fixed 1712698, fixed 1610508, fixed 199788, fixed 2427576, fixed 43696, fixed 979234⟩⟩,
    ⟨fixed 462220, ⟨fixed 1634848, fixed 1525744, fixed 217461, fixed 2273155, fixed 58568, fixed 985448⟩⟩,
    ⟨fixed 506591, ⟨fixed 1563768, fixed 1449457, fixed 234699, fixed 2132765, fixed 76053, fixed 989866⟩⟩,
    ⟨fixed 540696, ⟨fixed 1498611, fixed 1380435, fixed 251471, fixed 2004803, fixed 96130, fixed 989339⟩⟩,
    ⟨fixed 563274, ⟨fixed 1438667, fixed 1317688, fixed 267755, fixed 1887938, fixed 118721, fixed 972285⟩⟩,
    ⟨fixed 554631, ⟨fixed 1383333, fixed 1260397, fixed 283543, fixed 1781045, fixed 143718, fixed 885123⟩⟩,
    ⟨fixed 418561, ⟨fixed 1332099, fixed 1207881, fixed 298831, fixed 1683172, fixed 170979, fixed 662544⟩⟩], fixed 240554, fixed 148742, ⟨fixed 1892982, fixed 1811822, fixed 163358, fixed 2786685, fixed 21577, fixed 0⟩, ⟨fixed 2019181, fixed 1912478, fixed 147715, fixed 3038783, fixed 15386, fixed 0⟩⟩, ⟨fixed 896677, fixed 1208976, fixed 1705244, fixed 317439, fixed 551218, fixed 4307⟩, fixed 5, fixed 761010⟩
theorem result16_5214 : Covers 16 19 (fixed 5214000).value (fixed 5447000).value :=
  covered strip16_5214 witness16_5214 (by decide +kernel) (by decide)

def strip16_5447 : Strip := ⟨16, 19, fixed 5447000, fixed 5599000⟩
def witness16_5447 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 20557, ⟨fixed 2416010, fixed 2232671, fixed 107243, fixed 3832095, fixed 5115, fixed 1425912⟩⟩,
    ⟨fixed 58625, ⟨fixed 2230163, fixed 2093129, fixed 123302, fixed 3460484, fixed 8250, fixed 1244647⟩⟩,
    ⟨fixed 125378, ⟨fixed 2070866, fixed 1970004, fixed 139458, fixed 3142038, fixed 12536, fixed 1105001⟩⟩,
    ⟨fixed 218461, ⟨fixed 1932809, fixed 1860559, fixed 155587, fixed 2866168, fixed 18127, fixed 1017031⟩⟩,
    ⟨fixed 318986, ⟨fixed 1812008, fixed 1762635, fixed 171594, fixed 2624943, fixed 25146, fixed 973441⟩⟩,
    ⟨fixed 402568, ⟨fixed 1721408, fixed 1658950, fixed 190340, fixed 2444455, fixed 36175, fixed 975457⟩⟩,
    ⟨fixed 466391, ⟨fixed 1639436, fixed 1566786, fixed 208716, fixed 2281584, fixed 49829, fixed 983599⟩⟩,
    ⟨fixed 514917, ⟨fixed 1564916, fixed 1484324, fixed 226657, fixed 2134077, fixed 66183, fixed 989876⟩⟩,
    ⟨fixed 553018, ⟨fixed 1496877, fixed 1410107, fixed 244119, fixed 2000092, fixed 85243, fixed 993046⟩⟩,
    ⟨fixed 583429, ⟨fixed 1434507, fixed 1342959, fixed 261074, fixed 1878100, fixed 106954, fixed 992564⟩⟩,
    ⟨fixed 605165, ⟨fixed 1377127, fixed 1281916, fixed 277507, fixed 1766835, fixed 131213, fixed 978751⟩⟩,
    ⟨fixed 601184, ⟨fixed 1324160, fixed 1226180, fixed 293413, fixed 1665220, fixed 157883, fixed 893536⟩⟩,
    ⟨fixed 469196, ⟨fixed 1275117, fixed 1175089, fixed 308793, fixed 1572345, fixed 186802, fixed 640652⟩⟩], fixed 318986, fixed 218461, ⟨fixed 1812008, fixed 1762635, fixed 171594, fixed 2624943, fixed 25146, fixed 0⟩, ⟨fixed 1932809, fixed 1860559, fixed 155587, fixed 2866168, fixed 18127, fixed 0⟩⟩, ⟨fixed 858321, fixed 1258784, fixed 1658950, fixed 499414, fixed 394464, fixed 3700⟩, fixed 5, fixed 663659⟩
theorem result16_5447 : Covers 16 19 (fixed 5447000).value (fixed 5599000).value :=
  covered strip16_5447 witness16_5447 (by decide +kernel) (by decide)

def strip16_5599 : Strip := ⟨16, 19, fixed 5599000, fixed 5710000⟩
def witness16_5599 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 29710, ⟨fixed 2350421, fixed 2189269, fixed 112000, fixed 3700936, fixed 5919, fixed 1361510⟩⟩,
    ⟨fixed 80901, ⟨fixed 2169620, fixed 2052439, fixed 128423, fixed 3339436, fixed 9445, fixed 1186418⟩⟩,
    ⟨fixed 162255, ⟨fixed 2014647, fixed 1931708, fixed 144902, fixed 3029668, fixed 14215, fixed 1065392⟩⟩,
    ⟨fixed 264830, ⟨fixed 1880337, fixed 1824390, fixed 161318, fixed 2761338, fixed 20382, fixed 996192⟩⟩,
    ⟨fixed 365389, ⟨fixed 1762816, fixed 1728370, fixed 177575, fixed 2526739, fixed 28059, fixed 968113⟩⟩,
    ⟨fixed 442647, ⟨fixed 1674676, fixed 1626701, fixed 196579, fixed 2351286, fixed 40044, fixed 977456⟩⟩,
    ⟨fixed 499948, ⟨fixed 1594929, fixed 1536329, fixed 215171, fixed 2193025, fixed 54766, fixed 986579⟩⟩,
    ⟨fixed 543831, ⟨fixed 1522432, fixed 1455469, fixed 233292, fixed 2049774, fixed 72280, fixed 991891⟩⟩,
    ⟨fixed 578896, ⟨fixed 1456240, fixed 1382696, fixed 250903, fixed 1919748, fixed 92568, fixed 994296⟩⟩,
    ⟨fixed 607359, ⟨fixed 1395563, fixed 1316853, fixed 267979, fixed 1801464, fixed 115552, fixed 993867⟩⟩,
    ⟨fixed 628374, ⟨fixed 1339741, fixed 1256996, fixed 284509, fixed 1693695, fixed 141107, fixed 981876⟩⟩,
    ⟨fixed 626614, ⟨fixed 1288212, fixed 1202344, fixed 300491, fixed 1595393, fixed 169079, fixed 898794⟩⟩,
    ⟨fixed 498022, ⟨fixed 1240501, fixed 1152246, fixed 315928, fixed 1505673, fixed 199286, fixed 629101⟩⟩], fixed 365389, fixed 264830, ⟨fixed 1762816, fixed 1728370, fixed 177575, fixed 2526739, fixed 28059, fixed 0⟩, ⟨fixed 1880337, fixed 1824390, fixed 161318, fixed 2761338, fixed 20382, fixed 0⟩⟩, ⟨fixed 835020, fixed 1077389, fixed 1626701, fixed 633145, fixed 282556, fixed 3311⟩, fixed 4, fixed 546572⟩
theorem result16_5599 : Covers 16 19 (fixed 5599000).value (fixed 5710000).value :=
  covered strip16_5599 witness16_5599 (by decide +kernel) (by decide)

def strip16_5710 : Strip := ⟨16, 19, fixed 5710000, fixed 5838000⟩
def witness16_5710 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 37343, ⟨fixed 2304730, fixed 2141268, fixed 117507, fixed 3609583, fixed 7033, fixed 1317608⟩⟩,
    ⟨fixed 98407, ⟨fixed 2127443, fixed 2007439, fixed 134334, fixed 3255138, fixed 11087, fixed 1151085⟩⟩,
    ⟨fixed 189207, ⟨fixed 1975483, fixed 1889354, fixed 151171, fixed 2951439, fixed 16512, fixed 1042082⟩⟩,
    ⟨fixed 295932, ⟨fixed 1843784, fixed 1784390, fixed 167901, fixed 2688396, fixed 23454, fixed 985894⟩⟩,
    ⟨fixed 394309, ⟨fixed 1728548, fixed 1690475, fixed 184433, fixed 2458458, fixed 32019, fixed 966768⟩⟩,
    ⟨fixed 466480, ⟨fixed 1642121, fixed 1591035, fixed 203716, fixed 2286591, fixed 45292, fixed 979334⟩⟩,
    ⟨fixed 519372, ⟨fixed 1563924, fixed 1502644, fixed 222542, fixed 2131649, fixed 61459, fixed 988302⟩⟩,
    ⟨fixed 560114, ⟨fixed 1492837, fixed 1423557, fixed 240857, fixed 1991505, fixed 80548, fixed 992879⟩⟩,
    ⟨fixed 592881, ⟨fixed 1427931, fixed 1352379, fixed 258626, fixed 1864410, fixed 102512, fixed 994836⟩⟩,
    ⟨fixed 619526, ⟨fixed 1368434, fixed 1287980, fixed 275829, fixed 1748922, fixed 127244, fixed 994362⟩⟩,
    ⟨fixed 639187, ⟨fixed 1313697, fixed 1229436, fixed 292459, fixed 1643836, fixed 154595, fixed 983034⟩⟩,
    ⟨fixed 637161, ⟨fixed 1263170, fixed 1175982, fixed 308517, fixed 1548127, fixed 184385, fixed 900951⟩⟩,
    ⟨fixed 508916, ⟨fixed 1216386, fixed 1126983, fixed 324011, fixed 1460922, fixed 216418, fixed 625997⟩⟩], fixed 394309, fixed 295932, ⟨fixed 1728548, fixed 1690475, fixed 184433, fixed 2458458, fixed 32019, fixed 0⟩, ⟨fixed 1843784, fixed 1784390, fixed 167901, fixed 2688396, fixed 23454, fixed 0⟩⟩, ⟨fixed 818787, fixed 1112749, fixed 1591035, fixed 721626, fixed 239743, fixed 2913⟩, fixed 4, fixed 514534⟩
theorem result16_5710 : Covers 16 19 (fixed 5710000).value (fixed 5838000).value :=
  covered strip16_5710 witness16_5710 (by decide +kernel) (by decide)

end Strip
end
end HeatKernel.FirstFoot.Ensemble
