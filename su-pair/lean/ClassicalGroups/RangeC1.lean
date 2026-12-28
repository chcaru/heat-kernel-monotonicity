/-
Closed-strip comparisons for sizes 20 through 31, part 1.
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

def strip20_4800 : Strip := ⟨20, 31, fixed 4800000, fixed 5247000⟩
def witness20_4800 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 1741, ⟨fixed 2570314, fixed 2159532, fixed 115381, fixed 4140751, fixed 7290, fixed 1586156⟩⟩,
    ⟨fixed 5523, ⟨fixed 2419119, fixed 2082406, fixed 124632, fixed 3838421, fixed 9341, fixed 1437532⟩⟩,
    ⟨fixed 14138, ⟨fixed 2284724, fixed 2010599, fixed 133910, fixed 3569713, fixed 11757, fixed 1306124⟩⟩,
    ⟨fixed 31409, ⟨fixed 2164475, fixed 1943579, fixed 143192, fixed 3329325, fixed 14563, fixed 1189275⟩⟩,
    ⟨fixed 60570, ⟨fixed 2056251, fixed 1880883, fixed 152457, fixed 3113020, fixed 17779, fixed 1086361⟩⟩,
    ⟨fixed 100193, ⟨fixed 1991994, fixed 1791317, fixed 166742, fixed 2984846, fixed 24646, fixed 1039857⟩⟩,
    ⟨fixed 147803, ⟨fixed 1931630, fixed 1709893, fixed 180887, fixed 2864615, fixed 33106, fixed 1006020⟩⟩,
    ⟨fixed 197193, ⟨fixed 1874818, fixed 1635550, fixed 194847, fixed 2751689, fixed 43269, fixed 984067⟩⟩,
    ⟨fixed 240300, ⟨fixed 1821251, fixed 1567402, fixed 208588, fixed 2645504, fixed 55219, fixed 969507⟩⟩,
    ⟨fixed 268753, ⟨fixed 1770661, fixed 1504706, fixed 222084, fixed 2545572, fixed 69011, fixed 954029⟩⟩,
    ⟨fixed 272497, ⟨fixed 1722806, fixed 1446833, fixed 235316, fixed 2451464, fixed 84674, fixed 926847⟩⟩,
    ⟨fixed 236374, ⟨fixed 1677469, fixed 1393246, fixed 248270, fixed 2362796, fixed 102212, fixed 880155⟩⟩,
    ⟨fixed 143595, ⟨fixed 1634457, fixed 1343487, fixed 260936, fixed 2279234, fixed 121604, fixed 823056⟩⟩], fixed 60570, fixed 31409, ⟨fixed 2056251, fixed 1880883, fixed 152457, fixed 3113020, fixed 17779, fixed 0⟩, ⟨fixed 2164475, fixed 1943579, fixed 143192, fixed 3329325, fixed 14563, fixed 0⟩⟩, ⟨fixed 994962, fixed 1131860, fixed 1791317, fixed 61044, fixed 956176, fixed 5260⟩, fixed 5, fixed 967497⟩
theorem result20_4800 : Covers 20 31 (fixed 4800000).value (fixed 5247000).value :=
  covered strip20_4800 witness20_4800 (by decide +kernel) (by decide)

def strip20_5247 : Strip := ⟨20, 31, fixed 5247000, fixed 5495000⟩
def witness20_5247 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 15165, ⟨fixed 2351345, fixed 2062068, fixed 127192, fixed 3702891, fixed 9849, fixed 1369929⟩⟩,
    ⟨fixed 41550, ⟨fixed 2213031, fixed 1988423, fixed 136913, fixed 3426355, fixed 12445, fixed 1234776⟩⟩,
    ⟨fixed 87445, ⟨fixed 2090085, fixed 1919857, fixed 146629, fixed 3180587, fixed 15462, fixed 1119645⟩⟩,
    ⟨fixed 154265, ⟨fixed 1980080, fixed 1855861, fixed 156320, fixed 2960739, fixed 18923, fixed 1035282⟩⟩,
    ⟨fixed 231971, ⟨fixed 1881076, fixed 1795995, fixed 165964, fixed 2762940, fixed 22843, fixed 978819⟩⟩,
    ⟨fixed 299851, ⟨fixed 1822293, fixed 1710471, fixed 180782, fixed 2645860, fixed 31159, fixed 977227⟩⟩,
    ⟨fixed 354075, ⟨fixed 1767072, fixed 1632722, fixed 195398, fixed 2536113, fixed 41246, fixed 981909⟩⟩,
    ⟨fixed 395489, ⟨fixed 1715099, fixed 1561734, fixed 209774, fixed 2433123, fixed 53195, fixed 986659⟩⟩,
    ⟨fixed 426352, ⟨fixed 1666096, fixed 1496662, fixed 223878, fixed 2336389, fixed 67063, fixed 988116⟩⟩,
    ⟨fixed 447083, ⟨fixed 1619816, fixed 1436796, fixed 237690, fixed 2245475, fixed 82882, fixed 982037⟩⟩,
    ⟨fixed 451753, ⟨fixed 1576037, fixed 1381534, fixed 251194, fixed 2159994, fixed 100650, fixed 955236⟩⟩,
    ⟨fixed 415980, ⟨fixed 1534563, fixed 1330366, fixed 264382, fixed 2079609, fixed 120348, fixed 877740⟩⟩,
    ⟨fixed 278493, ⟨fixed 1495215, fixed 1282853, fixed 277247, fixed 2004013, fixed 141929, fixed 746840⟩⟩], fixed 231971, fixed 154265, ⟨fixed 1881076, fixed 1795995, fixed 165964, fixed 2762940, fixed 22843, fixed 0⟩, ⟨fixed 1980080, fixed 1855861, fixed 156320, fixed 2960739, fixed 18923, fixed 0⟩⟩, ⟨fixed 910200, fixed 1203760, fixed 1710471, fixed 317865, fixed 627475, fixed 4105⟩, fixed 5, fixed 791525⟩
theorem result20_5247 : Covers 20 31 (fixed 5247000).value (fixed 5495000).value :=
  covered strip20_5247 witness20_5247 (by decide +kernel) (by decide)

def strip20_5495 : Strip := ⟨20, 31, fixed 5495000, fixed 5691000⟩
def witness20_5495 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 31782, ⟨fixed 2245224, fixed 1991050, fixed 136553, fixed 3490741, fixed 12494, fixed 1267477⟩⟩,
    ⟨fixed 80566, ⟨fixed 2113152, fixed 1919941, fixed 146617, fixed 3226725, fixed 15628, fixed 1141423⟩⟩,
    ⟨fixed 152138, ⟨fixed 1995755, fixed 1853736, fixed 156652, fixed 2992101, fixed 19236, fixed 1050486⟩⟩,
    ⟨fixed 239072, ⟨fixed 1890716, fixed 1791945, fixed 166637, fixed 2782243, fixed 23335, fixed 993958⟩⟩,
    ⟨fixed 323118, ⟨fixed 1796180, fixed 1734140, fixed 176553, fixed 2593450, fixed 27937, fixed 963533⟩⟩,
    ⟨fixed 383599, ⟨fixed 1740049, fixed 1651562, fixed 191752, fixed 2481829, fixed 37665, fixed 977282⟩⟩,
    ⟨fixed 426652, ⟨fixed 1687321, fixed 1576491, fixed 206701, fixed 2377275, fixed 49330, fixed 986859⟩⟩,
    ⟨fixed 458493, ⟨fixed 1637694, fixed 1507948, fixed 221365, fixed 2279244, fixed 63005, fixed 991714⟩⟩,
    ⟨fixed 482737, ⟨fixed 1590902, fixed 1445117, fixed 235720, fixed 2187264, fixed 78731, fixed 992751⟩⟩,
    ⟨fixed 499984, ⟨fixed 1546711, fixed 1387312, fixed 249747, fixed 2100930, fixed 96514, fixed 987861⟩⟩,
    ⟨fixed 505094, ⟨fixed 1504908, fixed 1333954, fixed 263435, fixed 2019877, fixed 116333, fixed 963748⟩⟩,
    ⟨fixed 473584, ⟨fixed 1465305, fixed 1284548, fixed 276777, fixed 1943786, fixed 138144, fixed 880464⟩⟩,
    ⟨fixed 328855, ⟨fixed 1427733, fixed 1238671, fixed 289771, fixed 1872372, fixed 161884, fixed 720048⟩⟩], fixed 323118, fixed 239072, ⟨fixed 1796180, fixed 1734140, fixed 176553, fixed 2593450, fixed 27937, fixed 0⟩, ⟨fixed 1890716, fixed 1791945, fixed 166637, fixed 2782243, fixed 23335, fixed 0⟩⟩, ⟨fixed 869121, fixed 1267388, fixed 1651562, fixed 536000, fixed 377483, fixed 3374⟩, fixed 5, fixed 645200⟩
theorem result20_5495 : Covers 20 31 (fixed 5495000).value (fixed 5691000).value :=
  covered strip20_5495 witness20_5495 (by decide +kernel) (by decide)

def strip20_5691 : Strip := ⟨20, 31, fixed 5691000, fixed 5972000⟩
def witness20_5691 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 48227, ⟨fixed 2167898, fixed 1897365, fixed 149965, fixed 3336291, fixed 17548, fixed 1197948⟩⟩,
    ⟨fixed 115547, ⟨fixed 2040375, fixed 1829602, fixed 160479, fixed 3081449, fixed 21660, fixed 1086721⟩⟩,
    ⟨fixed 202908, ⟨fixed 1927021, fixed 1766512, fixed 170930, fixed 2855005, fixed 26331, fixed 1014956⟩⟩,
    ⟨fixed 296339, ⟨fixed 1825599, fixed 1707629, fixed 181297, fixed 2652496, fixed 31573, fixed 978574⟩⟩,
    ⟨fixed 377072, ⟨fixed 1734319, fixed 1652544, fixed 191563, fixed 2470354, fixed 37393, fixed 961486⟩⟩,
    ⟨fixed 428761, ⟨fixed 1680121, fixed 1573851, fixed 207247, fixed 2362906, fixed 49641, fixed 980403⟩⟩,
    ⟨fixed 463646, ⟨fixed 1629209, fixed 1502312, fixed 222616, fixed 2262385, fixed 64110, fixed 989860⟩⟩,
    ⟨fixed 489130, ⟨fixed 1581291, fixed 1436994, fixed 237643, fixed 2168280, fixed 80847, fixed 993636⟩⟩,
    ⟨fixed 508390, ⟨fixed 1536111, fixed 1377120, fixed 252306, fixed 2080149, fixed 99855, fixed 994069⟩⟩,
    ⟨fixed 521621, ⟨fixed 1493441, fixed 1322035, fixed 266594, fixed 1997607, fixed 121108, fixed 989348⟩⟩,
    ⟨fixed 523741, ⟨fixed 1453078, fixed 1271187, fixed 280500, fixed 1920313, fixed 144553, fixed 966131⟩⟩,
    ⟨fixed 490385, ⟨fixed 1414839, fixed 1224106, fixed 294022, fixed 1847961, fixed 170110, fixed 882376⟩⟩,
    ⟨fixed 341668, ⟨fixed 1378561, fixed 1180388, fixed 307161, fixed 1780279, fixed 197684, fixed 717632⟩⟩], fixed 377072, fixed 296339, ⟨fixed 1734319, fixed 1652544, fixed 191563, fixed 2470354, fixed 37393, fixed 0⟩, ⟨fixed 1825599, fixed 1707629, fixed 181297, fixed 2652496, fixed 31573, fixed 0⟩⟩, ⟨fixed 839188, fixed 1130358, fixed 1573851, fixed 680926, fixed 263189, fixed 2548⟩, fixed 5, fixed 535719⟩
theorem result20_5691 : Covers 20 31 (fixed 5691000).value (fixed 5972000).value :=
  covered strip20_5691 witness20_5691 (by decide +kernel) (by decide)

def strip20_5972 : Strip := ⟨20, 31, fixed 5972000, fixed 6348000⟩
def witness20_5972 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 77037, ⟨fixed 2065892, fixed 1784982, fixed 167802, fixed 3132708, fixed 26217, fixed 1111471⟩⟩,
    ⟨fixed 171249, ⟨fixed 1944369, fixed 1721232, fixed 178847, fixed 2890012, fixed 31845, fixed 1025975⟩⟩,
    ⟨fixed 274358, ⟨fixed 1836349, fixed 1661880, fixed 189783, fixed 2674416, fixed 38141, fixed 982990⟩⟩,
    ⟨fixed 368134, ⟨fixed 1739699, fixed 1606483, fixed 200593, fixed 2481666, fixed 45105, fixed 970387⟩⟩,
    ⟨fixed 440108, ⟨fixed 1652714, fixed 1554661, fixed 211262, fixed 2308368, fixed 52732, fixed 964031⟩⟩,
    ⟨fixed 480423, ⟨fixed 1601067, fixed 1480630, fixed 227496, fixed 2206574, fixed 68722, fixed 985007⟩⟩,
    ⟨fixed 506333, ⟨fixed 1552550, fixed 1413328, fixed 243334, fixed 2111548, fixed 87279, fixed 992746⟩⟩,
    ⟨fixed 524899, ⟨fixed 1506887, fixed 1351879, fixed 258755, fixed 2022821, fixed 108398, fixed 995131⟩⟩,
    ⟨fixed 538355, ⟨fixed 1463833, fixed 1295551, fixed 273748, fixed 1939988, fixed 132034, fixed 995006⟩⟩,
    ⟨fixed 546436, ⟨fixed 1423171, fixed 1243729, fixed 288309, fixed 1862690, fixed 158114, fixed 990495⟩⟩,
    ⟨fixed 544131, ⟨fixed 1384707, fixed 1195893, fixed 302435, fixed 1790608, fixed 186530, fixed 968178⟩⟩,
    ⟨fixed 507197, ⟨fixed 1348267, fixed 1151601, fixed 316132, fixed 1723452, fixed 217164, fixed 884425⟩⟩,
    ⟨fixed 353026, ⟨fixed 1313696, fixed 1110472, fixed 329405, fixed 1660960, fixed 249878, fixed 718355⟩⟩], fixed 440108, fixed 368134, ⟨fixed 1652714, fixed 1554661, fixed 211262, fixed 2308368, fixed 52732, fixed 0⟩, ⟨fixed 1739699, fixed 1606483, fixed 200593, fixed 2481666, fixed 45105, fixed 0⟩⟩, ⟨fixed 799702, fixed 1233005, fixed 1480630, fixed 877714, fixed 188470, fixed 1749⟩, fixed 4, fixed 484698⟩
theorem result20_5972 : Covers 20 31 (fixed 5972000).value (fixed 6348000).value :=
  covered strip20_5972 witness20_5972 (by decide +kernel) (by decide)

def strip20_6348 : Strip := ⟨20, 31, fixed 6348000, fixed 6792000⟩
def witness20_6348 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 121841, ⟨fixed 1943527, fixed 1668296, fixed 188570, fixed 2888803, fixed 39344, fixed 1019413⟩⟩,
    ⟨fixed 248413, ⟨fixed 1829202, fixed 1608714, fixed 200146, fixed 2660757, fixed 47004, fixed 970626⟩⟩,
    ⟨fixed 360392, ⟨fixed 1727580, fixed 1553241, fixed 211563, fixed 2458260, fixed 55436, fixed 963422⟩⟩,
    ⟨fixed 446007, ⟨fixed 1636655, fixed 1501466, fixed 222805, fixed 2277316, fixed 64622, fixed 971480⟩⟩,
    ⟨fixed 506183, ⟨fixed 1554822, fixed 1453031, fixed 233862, fixed 2114733, fixed 74543, fixed 969294⟩⟩,
    ⟨fixed 535275, ⟨fixed 1506234, fixed 1383839, fixed 250616, fixed 2019934, fixed 95307, fixed 989331⟩⟩,
    ⟨fixed 552947, ⟨fixed 1460590, fixed 1320938, fixed 266886, fixed 1931738, fixed 118966, fixed 994767⟩⟩,
    ⟨fixed 564833, ⟨fixed 1417632, fixed 1263505, fixed 282663, fixed 1849727, fixed 145452, fixed 995988⟩⟩,
    ⟨fixed 572188, ⟨fixed 1377128, fixed 1210859, fixed 297943, fixed 1773524, fixed 174652, fixed 995501⟩⟩,
    ⟨fixed 574396, ⟨fixed 1338875, fixed 1162425, fixed 312728, fixed 1702799, fixed 206427, fixed 991239⟩⟩,
    ⟨fixed 566541, ⟨fixed 1302689, fixed 1117716, fixed 327027, fixed 1637249, fixed 240625, fixed 969762⟩⟩,
    ⟨fixed 524425, ⟨fixed 1268408, fixed 1076319, fixed 340849, fixed 1576597, fixed 277074, fixed 886308⟩⟩,
    ⟨fixed 363065, ⟨fixed 1235884, fixed 1037879, fixed 354207, fixed 1520584, fixed 315602, fixed 722218⟩⟩], fixed 506183, fixed 446007, ⟨fixed 1554822, fixed 1453031, fixed 233862, fixed 2114733, fixed 74543, fixed 0⟩, ⟨fixed 1636655, fixed 1501466, fixed 222805, fixed 2277316, fixed 64622, fixed 0⟩⟩, ⟨fixed 752335, fixed 1354217, fixed 1383839, fixed 1118159, fixed 127288, fixed 1122⟩, fixed 5, fixed 439475⟩
theorem result20_6348 : Covers 20 31 (fixed 6348000).value (fixed 6792000).value :=
  covered strip20_6348 witness20_6348 (by decide +kernel) (by decide)

end Strip
end
end HeatKernel.FirstFoot.Ensemble
