/-
Scaled-time rows from 5.55 to 8.35. Each printed integer after fixed is in millionths.
-/
import ClassicalGroups.GridCover

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

def row5550 : Line :=
  ⟨⟨fixed 5550000, fixed 5570000, 49⟩,
    ⟨fixed 269000, fixed 241562, fixed 177809, fixed 92267,
    ⟨fixed 1778380, fixed 1771812, fixed 170026, fixed 2557050, fixed 23790, fixed 897998⟩,
    ⟨fixed 1815429, fixed 1736376, fixed 176159, fixed 2631350, fixed 27985, fixed 924831⟩,
    ⟨fixed 1854056, fixed 1702329, fixed 182260, fixed 2708983, fixed 32753, fixed 938728⟩,
    ⟨fixed 1894361, fixed 1669592, fixed 188325, fixed 2790388, fixed 38149, fixed 963555⟩⟩,
    fixed 539131, fixed 516135, fixed 3340, fixed 186638, fixed 166981, fixed 130175⟩

theorem row5550_ok : row5550.ok = true := by decide +kernel

def row5570 : Line :=
  ⟨⟨fixed 5570000, fixed 5620000, 49⟩,
    ⟨fixed 279000, fixed 250542, fixed 184419, fixed 95697,
    ⟨fixed 1771994, fixed 1756048, fixed 172728, fixed 2544310, fixed 25248, fixed 897998⟩,
    ⟨fixed 1808911, fixed 1720927, fixed 178902, fixed 2618365, fixed 29663, fixed 924831⟩,
    ⟨fixed 1847398, fixed 1687184, fixed 185041, fixed 2695745, fixed 34674, fixed 938728⟩,
    ⟨fixed 1887559, fixed 1654738, fixed 191144, fixed 2776898, fixed 40342, fixed 963555⟩⟩,
    fixed 517341, fixed 535721, fixed 3557, fixed 177537, fixed 158834, fixed 129645⟩

theorem row5570_ok : row5570.ok = true := by decide +kernel

def row5620 : Line :=
  ⟨⟨fixed 5620000, fixed 5720000, 49⟩,
    ⟨fixed 298000, fixed 267604, fixed 196978, fixed 102214,
    ⟨fixed 1756229, fixed 1725348, fixed 178113, fixed 2512850, fixed 28294, fixed 897999⟩,
    ⟨fixed 1792817, fixed 1690841, fixed 184366, fixed 2586282, fixed 33161, fixed 924831⟩,
    ⟨fixed 1830962, fixed 1657687, fixed 190581, fixed 2663027, fixed 38673, fixed 938728⟩,
    ⟨fixed 1870766, fixed 1625809, fixed 196754, fixed 2743514, fixed 44892, fixed 963555⟩⟩,
    fixed 477075, fixed 572523, fixed 4021, fixed 160645, fixed 143713, fixed 128818⟩

theorem row5620_ok : row5620.ok = true := by decide +kernel

def row5720 : Line :=
  ⟨⟨fixed 5720000, fixed 5900000, 49⟩,
    ⟨fixed 330000, fixed 300300, fixed 224400, fixed 115500,
    ⟨fixed 1725526, fixed 1672710, fixed 187739, fixed 2451596, fixed 34319, fixed 909999⟩,
    ⟨fixed 1761474, fixed 1639256, fixed 194126, fixed 2523820, fixed 40054, fixed 923075⟩,
    ⟨fixed 1798953, fixed 1607114, fixed 200467, fixed 2599329, fixed 46524, fixed 926469⟩,
    ⟨fixed 1838060, fixed 1576208, fixed 206759, fixed 2678528, fixed 53797, fixed 971427⟩⟩,
    fixed 408349, fixed 646296, fixed 4961, fixed 134186, fixed 120037, fixed 126764⟩

theorem row5720_ok : row5720.ok = true := by decide +kernel

def row5900 : Line :=
  ⟨⟨fixed 5900000, fixed 6200000, 49⟩,
    ⟨fixed 385000, fixed 354200, fixed 273350, fixed 150150,
    ⟨fixed 1672883, fixed 1591773, fixed 203566, fixed 2346670, fixed 46004, fixed 919999⟩,
    ⟨fixed 1707735, fixed 1559937, fixed 210151, fixed 2416857, fixed 53349, fixed 929346⟩,
    ⟨fixed 1744069, fixed 1529350, fixed 216678, fixed 2490288, fixed 61585, fixed 922534⟩,
    ⟨fixed 1781984, fixed 1499940, fixed 223145, fixed 2567362, fixed 70792, fixed 910255⟩⟩,
    fixed 314699, fixed 772963, fixed 6853, fixed 99412, fixed 88925, fixed 123307⟩

theorem row5900_ok : row5900.ok = true := by decide +kernel

def row6200 : Line :=
  ⟨⟨fixed 6200000, fixed 6600000, 49⟩,
    ⟨fixed 454000, fixed 417680, fixed 322340, fixed 177060,
    ⟨fixed 1591937, fixed 1495302, fixed 224182, fixed 2185479, fixed 64428, fixed 919998⟩,
    ⟨fixed 1625102, fixed 1465395, fixed 230988, fixed 2252559, fixed 74145, fixed 929346⟩,
    ⟨fixed 1659679, fixed 1436662, fixed 237721, fixed 2322821, fixed 84966, fixed 922534⟩,
    ⟨fixed 1695759, fixed 1409034, fixed 244381, fixed 2396643, fixed 96985, fixed 910255⟩⟩,
    fixed 225446, fixed 923754, fixed 10068, fixed 66641, fixed 59604, fixed 120554⟩

theorem row6200_ok : row6200.ok = true := by decide +kernel

def row6600 : Line :=
  ⟨⟨fixed 6600000, fixed 7100000, 49⟩,
    ⟨fixed 517000, fixed 475640, fixed 367070, fixed 201630,
    ⟨fixed 1495456, fixed 1389999, fixed 249077, fixed 1993972, fixed 92316, fixed 919999⟩,
    ⟨fixed 1526611, fixed 1362199, fixed 256099, fixed 2057535, fixed 105361, fixed 929346⟩,
    ⟨fixed 1559092, fixed 1335489, fixed 263031, fixed 2124253, fixed 119781, fixed 922534⟩,
    ⟨fixed 1592986, fixed 1309806, fixed 269874, fixed 2194516, fixed 135685, fixed 910255⟩⟩,
    fixed 157871, fixed 1034699, fixed 15316, fixed 40421, fixed 36133, fixed 122999⟩

theorem row6600_ok : row6600.ok = true := by decide +kernel

def row7100 : Line :=
  ⟨⟨fixed 7100000, fixed 7550000, 49⟩,
    ⟨fixed 585000, fixed 538200, fixed 415350, fixed 228150,
    ⟨fixed 1390142, fixed 1307151, fixed 270591, fixed 1785093, fixed 119677, fixed 919999⟩,
    ⟨fixed 1419104, fixed 1281008, fixed 277759, fixed 1844785, fixed 135707, fixed 929346⟩,
    ⟨fixed 1449297, fixed 1255890, fixed 284824, fixed 1907554, fixed 153327, fixed 922534⟩,
    ⟨fixed 1480804, fixed 1231738, fixed 291787, fixed 1973786, fixed 172654, fixed 910255⟩⟩,
    fixed 101397, fixed 1199071, fixed 21295, fixed 25774, fixed 23049, fixed 120659⟩

theorem row7100_ok : row7100.ok = true := by decide +kernel

def row7550 : Line :=
  ⟨⟨fixed 7550000, fixed 7950000, 49⟩,
    ⟨fixed 635000, fixed 584200, fixed 450850, fixed 247650,
    ⟨fixed 1307286, fixed 1241382, fixed 288986, fixed 1621592, fixed 146617, fixed 919999⟩,
    ⟨fixed 1334521, fixed 1216554, fixed 296251, fixed 1678446, fixed 165409, fixed 929346⟩,
    ⟨fixed 1362915, fixed 1192700, fixed 303402, fixed 1738370, fixed 185972, fixed 922534⟩,
    ⟨fixed 1392544, fixed 1169764, fixed 310442, fixed 1801752, fixed 208436, fixed 910255⟩⟩,
    fixed 69358, fixed 1311451, fixed 27654, fixed 17277, fixed 15454, fixed 120918⟩

theorem row7550_ok : row7550.ok = true := by decide +kernel

def row7950 : Line :=
  ⟨⟨fixed 7950000, fixed 8350000, 49⟩,
    ⟨fixed 668000, fixed 614560, fixed 474280, fixed 260520,
    ⟨fixed 1241511, fixed 1181915, fixed 306692, fixed 1493213, fixed 176938, fixed 919998⟩,
    ⟨fixed 1267376, fixed 1158276, fixed 314029, fixed 1548182, fixed 198706, fixed 929346⟩,
    ⟨fixed 1294341, fixed 1135565, fixed 321242, fixed 1606295, fixed 222433, fixed 922534⟩,
    ⟨fixed 1322479, fixed 1113727, fixed 328334, fixed 1667967, fixed 248255, fixed 910255⟩⟩,
    fixed 51752, fixed 1331267, fixed 35011, fixed 11580, fixed 10354, fixed 126684⟩

theorem row7950_ok : row7950.ok = true := by decide +kernel

theorem gridFirst : Covers (fixed 5550000).value (fixed 8350000).value :=
  Covers.join (row5550.covers row5550_ok)
    (Covers.join (row5570.covers row5570_ok)
    (Covers.join (row5620.covers row5620_ok)
    (Covers.join (row5720.covers row5720_ok)
    (Covers.join (row5900.covers row5900_ok)
    (Covers.join (row6200.covers row6200_ok)
    (Covers.join (row6600.covers row6600_ok)
    (Covers.join (row7100.covers row7100_ok)
    (Covers.join (row7550.covers row7550_ok)
    ((row7950.covers row7950_ok))))))))))
end
end HeatKernel.FirstFoot.Ensemble
