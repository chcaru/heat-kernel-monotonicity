/-
Closed-strip comparisons for sizes 14 through 15, part 1.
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

def strip14_4000 : Strip := ⟨14, 15, fixed 4000000, fixed 4396000⟩
def witness14_4000 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 33, ⟨fixed 3454501, fixed 3061356, fixed 46826, fixed 5909004, fixed 267, fixed 2499999⟩⟩,
    ⟨fixed 165, ⟨fixed 3140456, fixed 2806243, fixed 60433, fixed 5280917, fixed 672, fixed 2145453⟩⟩,
    ⟨fixed 675, ⟨fixed 2878751, fixed 2590378, fixed 74993, fixed 4757514, fixed 1458, fixed 1882961⟩⟩,
    ⟨fixed 2377, ⟨fixed 2657309, fixed 2405351, fixed 90235, fixed 4314648, fixed 2820, fixed 1663861⟩⟩,
    ⟨fixed 7235, ⟨fixed 2467501, fixed 2244994, fixed 105930, fixed 3935073, fixed 4973, fixed 1477400⟩⟩,
    ⟨fixed 19001, ⟨fixed 2313283, fixed 2095328, fixed 123031, fixed 3626728, fixed 8482, fixed 1328929⟩⟩,
    ⟨fixed 43267, ⟨fixed 2177207, fixed 1964370, fixed 140246, fixed 3354747, fixed 13480, fixed 1200301⟩⟩,
    ⟨fixed 84866, ⟨fixed 2056251, fixed 1848818, fixed 157425, fixed 3113129, fixed 20213, fixed 1093517⟩⟩,
    ⟨fixed 142338, ⟨fixed 1948028, fixed 1746106, fixed 174453, fixed 2897156, fixed 28882, fixed 1014211⟩⟩,
    ⟨fixed 203856, ⟨fixed 1850626, fixed 1654206, fixed 191245, fixed 2703064, fixed 39636, fixed 956789⟩⟩,
    ⟨fixed 247757, ⟨fixed 1762501, fixed 1571495, fixed 207736, fixed 2527836, fixed 52569, fixed 906356⟩⟩,
    ⟨fixed 245257, ⟨fixed 1682388, fixed 1496662, fixed 223878, fixed 2369014, fixed 67719, fixed 839037⟩⟩,
    ⟨fixed 163803, ⟨fixed 1609241, fixed 1428632, fixed 239638, fixed 2224579, fixed 85080, fixed 748633⟩⟩], fixed 7235, fixed 2377, ⟨fixed 2467501, fixed 2244994, fixed 105930, fixed 3935073, fixed 4973, fixed 0⟩, ⟨fixed 2657309, fixed 2405351, fixed 90235, fixed 4314648, fixed 2820, fixed 0⟩⟩, ⟨fixed 1151502, fixed 956486, fixed 2095328, fixed 5716, fixed 1535027, fixed 12317⟩, fixed 380686, fixed 1000000⟩
theorem result14_4000 : Covers 14 15 (fixed 4000000).value (fixed 4396000).value :=
  covered strip14_4000 witness14_4000 (by decide +kernel) (by decide)

def strip14_4396 : Strip := ⟨14, 15, fixed 4396000, fixed 4807000⟩
def witness14_4396 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 374, ⟨fixed 3143314, fixed 2799609, fixed 60835, fixed 5286633, fixed 690, fixed 2147057⟩⟩,
    ⟨fixed 1606, ⟨fixed 2857558, fixed 2566308, fixed 76820, fixed 4715129, fixed 1594, fixed 1862078⟩⟩,
    ⟨fixed 5607, ⟨fixed 2619428, fixed 2368900, fixed 93585, fixed 4238893, fixed 3216, fixed 1626537⟩⟩,
    ⟨fixed 16634, ⟨fixed 2417934, fixed 2199692, fixed 110839, fixed 3835959, fixed 5841, fixed 1429270⟩⟩,
    ⟨fixed 41942, ⟨fixed 2245224, fixed 2053046, fixed 128345, fixed 3490650, fixed 9750, fixed 1262540⟩⟩,
    ⟨fixed 89273, ⟨fixed 2104898, fixed 1916176, fixed 147170, fixed 3210225, fixed 15803, fixed 1135006⟩⟩,
    ⟨fixed 160709, ⟨fixed 1981081, fixed 1796415, fixed 165894, fixed 2962989, fixed 24016, fixed 1046505⟩⟩,
    ⟨fixed 247093, ⟨fixed 1871021, fixed 1690744, fixed 184384, fixed 2743514, fixed 34621, fixed 995553⟩⟩,
    ⟨fixed 331280, ⟨fixed 1772546, fixed 1596813, fixed 202542, fixed 2547541, fixed 47771, fixed 975103⟩⟩,
    ⟨fixed 398972, ⟨fixed 1683919, fixed 1512770, fixed 220300, fixed 2371689, fixed 63544, fixed 967320⟩⟩,
    ⟨fixed 440588, ⟨fixed 1603732, fixed 1437132, fixed 237610, fixed 2213238, fixed 81948, fixed 945108⟩⟩,
    ⟨fixed 433836, ⟨fixed 1530835, fixed 1368697, fixed 254440, fixed 2069979, fixed 102933, fixed 863810⟩⟩,
    ⟨fixed 308917, ⟨fixed 1464277, fixed 1306483, fixed 270772, fixed 1940097, fixed 126398, fixed 702187⟩⟩], fixed 41942, fixed 16634, ⟨fixed 2245224, fixed 2053046, fixed 128345, fixed 3490650, fixed 9750, fixed 0⟩, ⟨fixed 2417934, fixed 2199692, fixed 110839, fixed 3835959, fixed 5841, fixed 0⟩⟩, ⟨fixed 1047773, fixed 1045748, fixed 1916176, fixed 36588, fixed 1099987, fixed 8167⟩, fixed 69456, fixed 983079⟩
theorem result14_4396 : Covers 14 15 (fixed 4396000).value (fixed 4807000).value :=
  covered strip14_4396 witness14_4396 (by decide +kernel) (by decide)

def strip14_4807 : Strip := ⟨14, 15, fixed 4807000, fixed 5095000⟩
def witness14_4807 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 2285, ⟨fixed 2874559, fixed 2641358, fixed 71266, fixed 4749127, fixed 1188, fixed 1877898⟩⟩,
    ⟨fixed 8582, ⟨fixed 2613236, fixed 2421245, fixed 88812, fixed 4226499, fixed 2603, fixed 1618794⟩⟩,
    ⟨fixed 25500, ⟨fixed 2395466, fixed 2234995, fixed 106994, fixed 3791005, fixed 5024, fixed 1405116⟩⟩,
    ⟨fixed 63079, ⟨fixed 2211200, fixed 2075352, fixed 125514, fixed 3422574, fixed 8783, fixed 1226461⟩⟩,
    ⟨fixed 129228, ⟨fixed 2053257, fixed 1936996, fixed 144138, fixed 3106884, fixed 14184, fixed 1091523⟩⟩,
    ⟨fixed 219032, ⟨fixed 1924929, fixed 1807862, fixed 164006, fixed 2850609, fixed 22291, fixed 1015581⟩⟩,
    ⟨fixed 315662, ⟨fixed 1811698, fixed 1694871, fixed 183624, fixed 2624786, fixed 32974, fixed 982184⟩⟩,
    ⟨fixed 401045, ⟨fixed 1711048, fixed 1595173, fixed 202875, fixed 2424483, fixed 46418, fixed 977073⟩⟩,
    ⟨fixed 468040, ⟨fixed 1620993, fixed 1506552, fixed 221674, fixed 2245834, fixed 62712, fixed 982106⟩⟩,
    ⟨fixed 518286, ⟨fixed 1539943, fixed 1427259, fixed 239967, fixed 2085768, fixed 81866, fixed 984503⟩⟩,
    ⟨fixed 552470, ⟨fixed 1466613, fixed 1355896, fixed 257718, fixed 1941822, fixed 103813, fixed 969475⟩⟩,
    ⟨fixed 552927, ⟨fixed 1399949, fixed 1291330, fixed 274906, fixed 1811985, fixed 128433, fixed 882590⟩⟩,
    ⟨fixed 423547, ⟨fixed 1339081, fixed 1232633, fixed 291525, fixed 1694603, fixed 155566, fixed 652732⟩⟩], fixed 129228, fixed 63079, ⟨fixed 2053257, fixed 1936996, fixed 144138, fixed 3106884, fixed 14184, fixed 0⟩, ⟨fixed 2211200, fixed 2075352, fixed 125514, fixed 3422574, fixed 8783, fixed 0⟩⟩, ⟨fixed 958188, fixed 1118919, fixed 1807862, fixed 130910, fixed 813208, fixed 6124⟩, fixed 5, fixed 898876⟩
theorem result14_4807 : Covers 14 15 (fixed 4807000).value (fixed 5095000).value :=
  covered strip14_4807 witness14_4807 (by decide +kernel) (by decide)

def strip14_5095 : Strip := ⟨14, 15, fixed 5095000, fixed 5307000⟩
def witness14_5095 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 6154, ⟨fixed 2712072, fixed 2535843, fixed 79196, fixed 4424159, fixed 1709, fixed 1716037⟩⟩,
    ⟨fixed 21121, ⟨fixed 2465520, fixed 2324523, fixed 97832, fixed 3931085, fixed 3615, fixed 1472703⟩⟩,
    ⟨fixed 56056, ⟨fixed 2260060, fixed 2145713, fixed 116986, fixed 3520237, fixed 6775, fixed 1272128⟩⟩,
    ⟨fixed 121500, ⟨fixed 2086210, fixed 1992448, fixed 136363, fixed 3172690, fixed 11544, fixed 1117287⟩⟩,
    ⟨fixed 215445, ⟨fixed 1937195, fixed 1859618, fixed 155734, fixed 2874944, fixed 18237, fixed 1019939⟩⟩,
    ⟨fixed 317982, ⟨fixed 1816120, fixed 1735643, fixed 176288, fixed 2633332, fixed 28078, fixed 981743⟩⟩,
    ⟨fixed 408909, ⟨fixed 1709290, fixed 1627165, fixed 196487, fixed 2420549, fixed 40795, fixed 975953⟩⟩,
    ⟨fixed 480171, ⟨fixed 1614329, fixed 1531450, fixed 216223, fixed 2231959, fixed 56525, fixed 982328⟩⟩,
    ⟨fixed 534463, ⟨fixed 1529365, fixed 1446369, fixed 235425, fixed 2063939, fixed 75307, fixed 988586⟩⟩,
    ⟨fixed 576556, ⟨fixed 1452896, fixed 1370244, fixed 254046, fixed 1913605, fixed 97086, fixed 990452⟩⟩,
    ⟨fixed 607641, ⟨fixed 1383711, fixed 1301732, fixed 272062, fixed 1778646, fixed 121747, fixed 978771⟩⟩,
    ⟨fixed 612929, ⟨fixed 1320815, fixed 1239745, fixed 289460, fixed 1657170, fixed 149115, fixed 894867⟩⟩,
    ⟨fixed 489341, ⟨fixed 1263388, fixed 1183393, fixed 306239, fixed 1547619, fixed 178985, fixed 626279⟩⟩], fixed 215445, fixed 121500, ⟨fixed 1937195, fixed 1859618, fixed 155734, fixed 2874944, fixed 18237, fixed 0⟩, ⟨fixed 2086210, fixed 1992448, fixed 136363, fixed 3172690, fixed 11544, fixed 0⟩⟩, ⟨fixed 904026, fixed 1179679, fixed 1735643, fixed 263220, fixed 611145, fixed 4954⟩, fixed 5, fixed 796658⟩
theorem result14_5095 : Covers 14 15 (fixed 5095000).value (fixed 5307000).value :=
  covered strip14_5095 witness14_5095 (by decide +kernel) (by decide)

def strip14_5307 : Strip := ⟨14, 15, fixed 5307000, fixed 5461000⟩
def witness14_5307 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 11415, ⟨fixed 2603732, fixed 2464332, fixed 85067, fixed 4207485, fixed 2183, fixed 1608496⟩⟩,
    ⟨fixed 36722, ⟨fixed 2367030, fixed 2258971, fixed 104459, fixed 3734123, fixed 4511, fixed 1375536⟩⟩,
    ⟨fixed 89610, ⟨fixed 2169777, fixed 2085204, fixed 124283, fixed 3339715, fixed 8285, fixed 1185960⟩⟩,
    ⟨fixed 175826, ⟨fixed 2002871, fixed 1936261, fixed 144244, fixed 3006104, fixed 13876, fixed 1059051⟩⟩,
    ⟨fixed 282808, ⟨fixed 1859809, fixed 1807177, fixed 164118, fixed 2720346, fixed 21596, fixed 989771⟩⟩,
    ⟨fixed 384005, ⟨fixed 1743571, fixed 1686698, fixed 185131, fixed 2488547, fixed 32789, fixed 974185⟩⟩,
    ⟨fixed 465377, ⟨fixed 1641008, fixed 1581279, fixed 205713, fixed 2284505, fixed 47064, fixed 978920⟩⟩,
    ⟨fixed 527130, ⟨fixed 1549841, fixed 1488263, fixed 225766, fixed 2103788, fixed 64519, fixed 986706⟩⟩,
    ⟨fixed 574869, ⟨fixed 1468271, fixed 1405582, fixed 245226, fixed 1942930, fixed 85145, fixed 991620⟩⟩,
    ⟨fixed 612975, ⟨fixed 1394857, fixed 1331603, fixed 264055, fixed 1799172, fixed 108849, fixed 992909⟩⟩,
    ⟨fixed 642390, ⟨fixed 1328436, fixed 1265023, fixed 282234, fixed 1670302, fixed 135470, fixed 983533⟩⟩,
    ⟨fixed 650650, ⟨fixed 1268052, fixed 1204784, fixed 299758, fixed 1554504, fixed 164803, fixed 903747⟩⟩,
    ⟨fixed 533658, ⟨fixed 1212920, fixed 1150021, fixed 316632, fixed 1450287, fixed 196615, fixed 609612⟩⟩], fixed 282808, fixed 175826, ⟨fixed 1859809, fixed 1807177, fixed 164118, fixed 2720346, fixed 21596, fixed 0⟩, ⟨fixed 2002871, fixed 1936261, fixed 144244, fixed 3006104, fixed 13876, fixed 0⟩⟩, ⟨fixed 867912, fixed 1228124, fixed 1686698, fixed 397717, fixed 468968, fixed 4247⟩, fixed 4, fixed 715362⟩
theorem result14_5307 : Covers 14 15 (fixed 5307000).value (fixed 5461000).value :=
  covered strip14_5307 witness14_5307 (by decide +kernel) (by decide)

def strip14_5461 : Strip := ⟨14, 15, fixed 5461000, fixed 5562000⟩
def witness14_5461 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 16952, ⟨fixed 2530307, fixed 2419583, fixed 88960, fixed 4060641, fixed 2537, fixed 1535511⟩⟩,
    ⟨fixed 52060, ⟨fixed 2300280, fixed 2217951, fixed 108833, fixed 3600638, fixed 5165, fixed 1309670⟩⟩,
    ⟨fixed 119411, ⟨fixed 2108590, fixed 2047339, fixed 129079, fixed 3217377, fixed 9368, fixed 1135003⟩⟩,
    ⟨fixed 219004, ⟨fixed 1946391, fixed 1901100, fixed 149406, fixed 2893216, fixed 15522, fixed 1027256⟩⟩,
    ⟨fixed 330536, ⟨fixed 1807363, fixed 1774360, fixed 169593, fixed 2615588, fixed 23932, fixed 977340⟩⟩,
    ⟨fixed 427089, ⟨fixed 1694403, fixed 1656069, fixed 190889, fixed 2390447, fixed 36021, fixed 973861⟩⟩,
    ⟨fixed 501316, ⟨fixed 1594732, fixed 1552565, fixed 211706, fixed 2192337, fixed 51311, fixed 982086⟩⟩,
    ⟨fixed 557583, ⟨fixed 1506136, fixed 1461238, fixed 231950, fixed 2016964, fixed 69871, fixed 989257⟩⟩,
    ⟨fixed 601872, ⟨fixed 1426866, fixed 1380058, fixed 251565, fixed 1860966, fixed 91665, fixed 993123⟩⟩,
    ⟨fixed 637885, ⟨fixed 1355522, fixed 1307423, fixed 270518, fixed 1721670, fixed 116570, fixed 994140⟩⟩,
    ⟨fixed 666424, ⟨fixed 1290974, fixed 1242052, fixed 288793, fixed 1596928, fixed 144399, fixed 986386⟩⟩,
    ⟨fixed 676820, ⟨fixed 1232293, fixed 1182906, fixed 306389, fixed 1484976, fixed 174925, fixed 910480⟩⟩,
    ⟨fixed 566040, ⟨fixed 1178715, fixed 1129138, fixed 323313, fixed 1384358, fixed 207895, fixed 597854⟩⟩], fixed 330536, fixed 219004, ⟨fixed 1807363, fixed 1774360, fixed 169593, fixed 2615588, fixed 23932, fixed 0⟩, ⟨fixed 1946391, fixed 1901100, fixed 149406, fixed 2893216, fixed 15522, fixed 0⟩⟩, ⟨fixed 843438, fixed 1262116, fixed 1656069, fixed 515400, fixed 377759, fixed 3839⟩, fixed 5, fixed 657175⟩
theorem result14_5461 : Covers 14 15 (fixed 5461000).value (fixed 5562000).value :=
  covered strip14_5461 witness14_5461 (by decide +kernel) (by decide)

end Strip
end
end HeatKernel.FirstFoot.Ensemble
