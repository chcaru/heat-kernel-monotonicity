/-
Closed-strip comparisons for sizes 14 through 15, part 4.
-/
import ClassicalGroups.RangeA3

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}

open RatPoint

namespace Strip

def strip14_6676 : Strip := ⟨14, 15, fixed 6676000, fixed 6914000⟩
def witness14_6676 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 114306, ⟨fixed 2069804, fixed 1946444, fixed 142782, fixed 3139960, fixed 13767, fixed 1102871⟩⟩,
    ⟨fixed 252130, ⟨fixed 1881640, fixed 1784241, fixed 167926, fixed 2764125, fixed 23950, fixed 993976⟩⟩,
    ⟨fixed 386917, ⟨fixed 1724837, fixed 1646991, fixed 192630, fixed 2451438, fixed 38025, fixed 962490⟩⟩,
    ⟨fixed 492679, ⟨fixed 1592157, fixed 1529349, fixed 216678, fixed 2187611, fixed 56221, fixed 969376⟩⟩,
    ⟨fixed 568267, ⟨fixed 1478432, fixed 1427392, fixed 239935, fixed 1962507, fixed 78554, fixed 978851⟩⟩,
    ⟨fixed 619820, ⟨fixed 1386030, fixed 1332233, fixed 263889, fixed 1781423, fixed 107887, fixed 989917⟩⟩,
    ⟨fixed 658875, ⟨fixed 1304499, fixed 1248968, fixed 286802, fixed 1623520, fixed 141905, fixed 993729⟩⟩,
    ⟨fixed 689668, ⟨fixed 1232027, fixed 1175499, fixed 308666, fixed 1485365, fixed 180190, fixed 995221⟩⟩,
    ⟨fixed 713871, ⟨fixed 1167183, fixed 1110194, fixed 329497, fixed 1364240, fixed 222261, fixed 995905⟩⟩,
    ⟨fixed 732230, ⟨fixed 1108824, fixed 1051762, fixed 349323, fixed 1257945, fixed 267612, fixed 995866⟩⟩,
    ⟨fixed 744537, ⟨fixed 1056023, fixed 999174, fixed 368185, fixed 1164661, fixed 315751, fixed 990481⟩⟩,
    ⟨fixed 742671, ⟨fixed 1008022, fixed 951594, fixed 386127, fixed 1082862, fixed 366212, fixed 921628⟩⟩,
    ⟨fixed 624398, ⟨fixed 964195, fixed 908340, fixed 403194, fixed 1011239, fixed 418562, fixed 594708⟩⟩], fixed 568267, fixed 492679, ⟨fixed 1478432, fixed 1427392, fixed 239935, fixed 1962507, fixed 78554, fixed 0⟩, ⟨fixed 1592157, fixed 1529349, fixed 216678, fixed 2187611, fixed 56221, fixed 0⟩⟩, ⟨fixed 689936, fixed 1426044, fixed 1332233, fixed 1401688, fixed 80495, fixed 993⟩, fixed 4, fixed 382753⟩
theorem result14_6676 : Covers 14 15 (fixed 6676000).value (fixed 6914000).value :=
  covered strip14_6676 witness14_6676 (by decide +kernel) (by decide)

def strip14_6914 : Strip := ⟨14, 15, fixed 6914000, fixed 7161000⟩
def witness14_6914 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 141669, ⟨fixed 1998555, fixed 1879307, fixed 152697, fixed 2997618, fixed 17389, fixed 1046734⟩⟩,
    ⟨fixed 296580, ⟨fixed 1816868, fixed 1722698, fixed 178585, fixed 2634916, fixed 29583, fixed 966014⟩⟩,
    ⟨fixed 431333, ⟨fixed 1665463, fixed 1590183, fixed 203890, fixed 2333320, fixed 46093, fixed 957022⟩⟩,
    ⟨fixed 529012, ⟨fixed 1537350, fixed 1476598, fixed 228415, fixed 2079068, fixed 67062, fixed 972424⟩⟩,
    ⟨fixed 597517, ⟨fixed 1427540, fixed 1378158, fixed 252044, fixed 1862401, fixed 92411, fixed 981655⟩⟩,
    ⟨fixed 644101, ⟨fixed 1338319, fixed 1286281, fixed 276298, fixed 1688548, fixed 125297, fixed 991354⟩⟩,
    ⟨fixed 679549, ⟨fixed 1259594, fixed 1205888, fixed 299427, fixed 1537345, fixed 162976, fixed 994304⟩⟩,
    ⟨fixed 707258, ⟨fixed 1189617, fixed 1134953, fixed 321439, fixed 1405479, fixed 204944, fixed 995429⟩⟩,
    ⟨fixed 728503, ⟨fixed 1127005, fixed 1071900, fixed 342359, fixed 1290306, fixed 250641, fixed 995916⟩⟩,
    ⟨fixed 743800, ⟨fixed 1070655, fixed 1015484, fixed 362229, fixed 1189682, fixed 299518, fixed 995741⟩⟩,
    ⟨fixed 752763, ⟨fixed 1019672, fixed 964710, fixed 381095, fixed 1101818, fixed 351040, fixed 990170⟩⟩,
    ⟨fixed 746929, ⟨fixed 973323, fixed 918771, fixed 399011, fixed 1025207, fixed 404727, fixed 920273⟩⟩,
    ⟨fixed 621997, ⟨fixed 931005, fixed 877009, fixed 416027, fixed 958552, fixed 460134, fixed 600427⟩⟩], fixed 597517, fixed 529012, ⟨fixed 1427540, fixed 1378158, fixed 252044, fixed 1862401, fixed 92411, fixed 0⟩, ⟨fixed 1537350, fixed 1476598, fixed 228415, fixed 2079068, fixed 67062, fixed 0⟩⟩, ⟨fixed 666187, fixed 1494851, fixed 1286281, fixed 1553784, fixed 64301, fixed 776⟩, fixed 5, fixed 364139⟩
theorem result14_6914 : Covers 14 15 (fixed 6914000).value (fixed 7161000).value :=
  covered strip14_6914 witness14_6914 (by decide +kernel) (by decide)

def strip14_7161 : Strip := ⟨14, 15, fixed 7161000, fixed 7406000⟩
def witness14_7161 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 171325, ⟨fixed 1929620, fixed 1817137, fixed 162492, fixed 2859952, fixed 21531, fixed 995641⟩⟩,
    ⟨fixed 341157, ⟨fixed 1754200, fixed 1665709, fixed 189058, fixed 2510004, fixed 35881, fixed 944266⟩⟩,
    ⟨fixed 472962, ⟨fixed 1608017, fixed 1537577, fixed 214903, fixed 2219203, fixed 54940, fixed 955278⟩⟩,
    ⟨fixed 562465, ⟨fixed 1484324, fixed 1427750, fixed 239849, fixed 1974301, fixed 78753, fixed 975952⟩⟩,
    ⟨fixed 624917, ⟨fixed 1378301, fixed 1332567, fixed 263801, fixed 1765894, fixed 107142, fixed 983924⟩⟩,
    ⟨fixed 667279, ⟨fixed 1292157, fixed 1243729, fixed 288309, fixed 1599158, fixed 143559, fixed 992416⟩⟩,
    ⟨fixed 699522, ⟨fixed 1216148, fixed 1165996, fixed 311614, fixed 1454567, fixed 184823, fixed 994712⟩⟩,
    ⟨fixed 724369, ⟨fixed 1148584, fixed 1097408, fixed 333737, fixed 1328910, fixed 230343, fixed 995548⟩⟩,
    ⟨fixed 742768, ⟨fixed 1088132, fixed 1036440, fixed 354717, fixed 1219617, fixed 279503, fixed 995865⟩⟩,
    ⟨fixed 755027, ⟨fixed 1033726, fixed 981891, fixed 374604, fixed 1124584, fixed 331706, fixed 995535⟩⟩,
    ⟨fixed 760546, ⟨fixed 984501, fixed 932796, fixed 393454, fixed 1042052, fixed 386396, fixed 989658⟩⟩,
    ⟨fixed 750336, ⟨fixed 939751, fixed 888377, fixed 411324, fixed 970526, fixed 443067, fixed 918170⟩⟩,
    ⟨fixed 617329, ⟨fixed 898892, fixed 847996, fixed 428274, fixed 908720, fixed 501284, fixed 607726⟩⟩], fixed 624917, fixed 562465, ⟨fixed 1378301, fixed 1332567, fixed 263801, fixed 1765894, fixed 107142, fixed 0⟩, ⟨fixed 1484324, fixed 1427750, fixed 239849, fixed 1974301, fixed 78753, fixed 0⟩⟩, ⟨fixed 643209, fixed 1563101, fixed 1243729, fixed 1706043, fixed 51228, fixed 607⟩, fixed 6, fixed 347377⟩
theorem result14_7161 : Covers 14 15 (fixed 7161000).value (fixed 7406000).value :=
  covered strip14_7161 witness14_7161 (by decide +kernel) (by decide)

def strip14_7406 : Strip := ⟨14, 15, fixed 7406000, fixed 7637000⟩
def witness14_7406 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 201484, ⟨fixed 1865786, fixed 1762173, fixed 171673, fixed 2732529, fixed 25940, fixed 951116⟩⟩,
    ⟨fixed 383270, ⟨fixed 1696169, fixed 1615325, fixed 198828, fixed 2394435, fixed 42447, fixed 928478⟩⟩,
    ⟨fixed 510233, ⟨fixed 1554822, fixed 1491069, fixed 225133, fixed 2113694, fixed 64002, fixed 956035⟩⟩,
    ⟨fixed 592333, ⟨fixed 1435220, fixed 1384564, fixed 250434, fixed 1877523, fixed 90550, fixed 979307⟩⟩,
    ⟨fixed 649921, ⟨fixed 1332705, fixed 1292260, fixed 274651, fixed 1676852, fixed 121808, fixed 985631⟩⟩,
    ⟨fixed 688833, ⟨fixed 1249411, fixed 1206109, fixed 299361, fixed 1516808, fixed 161515, fixed 993177⟩⟩,
    ⟨fixed 718347, ⟨fixed 1175916, fixed 1130727, fixed 322800, fixed 1378441, fixed 206074, fixed 994992⟩⟩,
    ⟨fixed 740668, ⟨fixed 1110588, fixed 1064214, fixed 345000, fixed 1258631, fixed 254816, fixed 995607⟩⟩,
    ⟨fixed 756484, ⟨fixed 1052136, fixed 1005091, fixed 366013, fixed 1154865, fixed 307082, fixed 995774⟩⟩,
    ⟨fixed 765908, ⟨fixed 999529, fixed 952191, fixed 385896, fixed 1065075, fixed 362236, fixed 995279⟩⟩,
    ⟨fixed 768102, ⟨fixed 951932, fixed 904581, fixed 404713, fixed 987526, fixed 419708, fixed 989002⟩⟩,
    ⟨fixed 753403, ⟨fixed 908663, fixed 861506, fixed 422527, fixed 920737, fixed 478986, fixed 915605⟩⟩,
    ⟨fixed 611540, ⟨fixed 869156, fixed 822347, fixed 439401, fixed 863424, fixed 539626, fixed 615987⟩⟩], fixed 649921, fixed 592333, ⟨fixed 1332705, fixed 1292260, fixed 274651, fixed 1676852, fixed 121808, fixed 0⟩, ⟨fixed 1435220, fixed 1384564, fixed 250434, fixed 1877523, fixed 90550, fixed 0⟩⟩, ⟨fixed 621930, fixed 1627451, fixed 1206109, fixed 1855412, fixed 41257, fixed 482⟩, fixed 5, fixed 331898⟩
theorem result14_7406 : Covers 14 15 (fixed 7406000).value (fixed 7637000).value :=
  covered strip14_7406 witness14_7406 (by decide +kernel) (by decide)

def strip14_7637 : Strip := ⟨14, 15, fixed 7637000, fixed 7847000⟩
def witness14_7637 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 230158, ⟨fixed 1809351, fixed 1715014, fixed 179963, fixed 2619933, fixed 30381, fixed 913953⟩⟩,
    ⟨fixed 420708, ⟨fixed 1644864, fixed 1572096, fixed 207611, fixed 2292364, fixed 48942, fixed 917766⟩⟩,
    ⟨fixed 542066, ⟨fixed 1507793, fixed 1451166, fixed 234298, fixed 2020576, fixed 72830, fixed 958093⟩⟩,
    ⟨fixed 617993, ⟨fixed 1391809, fixed 1347511, fixed 259888, fixed 1792196, fixed 101891, fixed 982130⟩⟩,
    ⟨fixed 671835, ⟨fixed 1292394, fixed 1257677, fixed 284315, fixed 1598442, fixed 135747, fixed 986834⟩⟩,
    ⟨fixed 707988, ⟨fixed 1211619, fixed 1173831, fixed 309182, fixed 1444408, fixed 178403, fixed 993707⟩⟩,
    ⟨fixed 735232, ⟨fixed 1140348, fixed 1100467, fixed 332717, fixed 1311637, fixed 225873, fixed 995173⟩⟩,
    ⟨fixed 755381, ⟨fixed 1076995, fixed 1035733, fixed 354968, fixed 1197082, fixed 277440, fixed 995623⟩⟩,
    ⟨fixed 768920, ⟨fixed 1020311, fixed 978193, fixed 375991, fixed 1098277, fixed 332389, fixed 995642⟩⟩,
    ⟨fixed 775760, ⟨fixed 969296, fixed 926709, fixed 395856, fixed 1013189, fixed 390081, fixed 994980⟩⟩,
    ⟨fixed 774813, ⟨fixed 923139, fixed 880373, fixed 414630, fixed 940092, fixed 449922, fixed 988198⟩⟩,
    ⟨fixed 755580, ⟨fixed 881178, fixed 838451, fixed 432381, fixed 877515, fixed 511396, fixed 912523⟩⟩,
    ⟨fixed 604157, ⟨fixed 842866, fixed 800339, fixed 449178, fixed 824186, fixed 574071, fixed 625316⟩⟩], fixed 671835, fixed 617993, ⟨fixed 1292394, fixed 1257677, fixed 284315, fixed 1598442, fixed 135747, fixed 0⟩, ⟨fixed 1391809, fixed 1347511, fixed 259888, fixed 1792196, fixed 101891, fixed 0⟩⟩, ⟨fixed 603119, fixed 1685951, fixed 1173831, fixed 1995630, fixed 33657, fixed 390⟩, fixed 6, fixed 317935⟩
theorem result14_7637 : Covers 14 15 (fixed 7637000).value (fixed 7847000).value :=
  covered strip14_7637 witness14_7637 (by decide +kernel) (by decide)

def strip14_7847 : Strip := ⟨14, 15, fixed 7847000, fixed 8000000⟩
def witness14_7847 : Certificate :=
  ⟨⟨4, [
    ⟨fixed 257245, ⟨fixed 1760929, fixed 1682214, fixed 185963, fixed 2523316, fixed 33715, fixed 882978⟩⟩,
    ⟨fixed 454284, ⟨fixed 1600845, fixed 1542030, fixed 213948, fixed 2204762, fixed 53728, fixed 910740⟩⟩,
    ⟨fixed 570226, ⟨fixed 1467441, fixed 1423412, fixed 240892, fixed 1940618, fixed 79224, fixed 960775⟩⟩,
    ⟨fixed 641435, ⟨fixed 1354561, fixed 1321740, fixed 266672, fixed 1718867, fixed 109975, fixed 984507⟩⟩,
    ⟨fixed 692771, ⟨fixed 1257807, fixed 1233624, fixed 291237, fixed 1530966, fixed 145544, fixed 987811⟩⟩,
    ⟨fixed 727221, ⟨fixed 1179194, fixed 1151382, fixed 316201, fixed 1381961, fixed 190099, fixed 994176⟩⟩,
    ⟨fixed 753202, ⟨fixed 1109830, fixed 1079420, fixed 339794, fixed 1253826, fixed 239405, fixed 995393⟩⟩,
    ⟨fixed 772245, ⟨fixed 1048173, fixed 1015925, fixed 362069, fixed 1143577, fixed 292701, fixed 995728⟩⟩,
    ⟨fixed 784692, ⟨fixed 993006, fixed 959485, fixed 383092, fixed 1048790, fixed 349264, fixed 995677⟩⟩,
    ⟨fixed 790357, ⟨fixed 943356, fixed 908985, fixed 402934, fixed 967457, fixed 408427, fixed 994974⟩⟩,
    ⟨fixed 788079, ⟨fixed 898434, fixed 863536, fixed 421670, fixed 897877, fixed 469609, fixed 988534⟩⟩,
    ⟨fixed 767731, ⟨fixed 857596, fixed 822415, fixed 439371, fixed 838589, fixed 532296, fixed 913392⟩⟩,
    ⟨fixed 614402, ⟨fixed 820309, fixed 785033, fixed 456106, fixed 788327, fixed 596048, fixed 624778⟩⟩], fixed 692771, fixed 641435, ⟨fixed 1257807, fixed 1233624, fixed 291237, fixed 1530966, fixed 145544, fixed 0⟩, ⟨fixed 1354561, fixed 1321740, fixed 266672, fixed 1718867, fixed 109975, fixed 0⟩⟩, ⟨fixed 586978, fixed 1728573, fixed 1151382, fixed 2156110, fixed 29401, fixed 335⟩, fixed 4, fixed 296424⟩
theorem result14_7847 : Covers 14 15 (fixed 7847000).value (fixed 8000000).value :=
  covered strip14_7847 witness14_7847 (by decide +kernel) (by decide)

theorem gatesA : Covers 14 15 4 8 := by
  have h : Covers 14 15 (fixed 4000000).value (fixed 8000000).value := (Covers.join (Covers.join (Covers.join (Covers.join result14_4000
      (Covers.join result14_4396
      result14_4807))
      (Covers.join result14_5095
      (Covers.join result14_5307
      result14_5461)))
      (Covers.join (Covers.join result14_5562
      (Covers.join result14_5652
      result14_5699))
      (Covers.join result14_5722
      (Covers.join result14_5750
      result14_5789))))
      (Covers.join (Covers.join (Covers.join result14_5843
      (Covers.join result14_5916
      result14_5999))
      (Covers.join result14_6120
      (Covers.join result14_6273
      result14_6460)))
      (Covers.join (Covers.join result14_6676
      (Covers.join result14_6914
      result14_7161))
      (Covers.join result14_7406
      (Covers.join result14_7637
      result14_7847)))))
  rw [fixed_eq,fixed_eq] at h
  norm_num at h ⊢
  exact @h

end Strip
end
end HeatKernel.FirstFoot.Ensemble
