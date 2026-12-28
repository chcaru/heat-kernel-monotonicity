/-
Scaled-time rows from 8.35 to 13.5. Each printed integer after fixed is in millionths.
-/
import ClassicalGroups.GridCover

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

def row8350 : Line :=
  ⟨⟨fixed 8350000, fixed 8850000, 49⟩,
    ⟨fixed 688000, fixed 632960, fixed 488480, fixed 268320,
    ⟨fixed 1182037, fixed 1115140, fixed 327871, fixed 1380183, fixed 220628, fixed 919999⟩,
    ⟨fixed 1206663, fixed 1092837, fixed 335265, fixed 1434209, fixed 246511, fixed 929346⟩,
    ⟨fixed 1232337, fixed 1071409, fixed 342527, fixed 1491617, fixed 274613, fixed 922534⟩,
    ⟨fixed 1259127, fixed 1050805, fixed 349658, fixed 1552874, fixed 305073, fixed 910255⟩⟩,
    fixed 41665, fixed 1212976, fixed 45610, fixed 11100, fixed 9938, fixed 141225⟩

theorem row8350_ok : row8350.ok = true := by decide +kernel

def row8850 : Line :=
  ⟨⟨fixed 8850000, fixed 9450000, 77⟩,
    ⟨fixed 705000, fixed 648600, fixed 500550, fixed 274950,
    ⟨fixed 1115256, fixed 1044337, fixed 351927, fixed 1256528, fixed 277415, fixed 919999⟩,
    ⟨fixed 1129930, fixed 1030948, fixed 356670, fixed 1290237, fixed 296799, fixed 929346⟩,
    ⟨fixed 1144996, fixed 1017898, fixed 361355, fixed 1325389, fixed 317176, fixed 922534⟩,
    ⟨fixed 1160469, fixed 1005174, fixed 365982, fixed 1362109, fixed 338583, fixed 910255⟩⟩,
    fixed 33491, fixed 1058262, fixed 60336, fixed 11100, fixed 9964, fixed 157317⟩

theorem row8850_ok : row8850.ok = true := by decide +kernel

def row9450 : Line :=
  ⟨⟨fixed 9450000, fixed 10100000, 141⟩,
    ⟨fixed 723000, fixed 665160, fixed 513330, fixed 281970,
    ⟨fixed 1044446, fixed 977127, fixed 376392, fixed 1129257, fixed 341739, fixed 919999⟩,
    ⟨fixed 1051906, fixed 970246, fixed 378991, fixed 1147510, fixed 354015, fixed 929346⟩,
    ⟨fixed 1059474, fixed 963461, fixed 381571, fixed 1166225, fixed 366613, fixed 922534⟩,
    ⟨fixed 1067151, fixed 956770, fixed 384133, fixed 1185422, fixed 379543, fixed 910255⟩⟩,
    fixed 26171, fixed 870127, fixed 78644, fixed 11100, fixed 9979, fixed 173606⟩

theorem row9450_ok : row9450.ok = true := by decide +kernel

def row10100 : Line :=
  ⟨⟨fixed 10100000, fixed 10800000, 270⟩,
    ⟨fixed 731000, fixed 672520, fixed 519010, fixed 285090,
    ⟨fixed 977229, fixed 913795, fixed 401001, fixed 1015473, fixed 414776, fixed 919999⟩,
    ⟨fixed 980862, fixed 910423, fixed 402355, fixed 1025155, fixed 422151, fixed 929346⟩,
    ⟨fixed 984522, fixed 907076, fixed 403704, fixed 1034976, fixed 429624, fixed 922534⟩,
    ⟨fixed 988209, fixed 903753, fixed 405048, fixed 1044940, fixed 437195, fixed 910255⟩⟩,
    fixed 22052, fixed 580573, fixed 100894, fixed 11100, fixed 9984, fixed 192973⟩

theorem row10100_ok : row10100.ok = true := by decide +kernel

def row10800 : Line :=
  ⟨⟨fixed 10800000, fixed 11450000, 544⟩,
    ⟨fixed 743000, fixed 683560, fixed 527530, fixed 289770,
    ⟨fixed 913890, fixed 861920, fixed 422352, fixed 911661, fixed 480911, fixed 919998⟩,
    ⟨fixed 915573, fixed 860338, fixed 423021, fixed 916568, fixed 484982, fixed 929346⟩,
    ⟨fixed 917263, fixed 858763, fixed 423687, fixed 921512, fixed 489071, fixed 922534⟩,
    ⟨fixed 918958, fixed 857193, fixed 424353, fixed 926494, fixed 493191, fixed 910255⟩⟩,
    fixed 17894, fixed 325844, fixed 123686, fixed 11100, fixed 9987, fixed 208220⟩

theorem row10800_ok : row10800.ok = true := by decide +kernel

def row11450 : Line :=
  ⟨⟨fixed 11450000, fixed 12000000, 1000⟩,
    ⟨fixed 757000, fixed 696440, fixed 537470, fixed 295230,
    ⟨fixed 862010, fixed 822415, fixed 439371, fixed 829854, fixed 535036, fixed 919998⟩,
    ⟨fixed 862873, fixed 821594, fixed 439732, fixed 832585, fixed 537421, fixed 929346⟩,
    ⟨fixed 863738, fixed 820774, fixed 440092, fixed 835327, fixed 539811, fixed 922534⟩,
    ⟨fixed 864604, fixed 819955, fixed 440453, fixed 838083, fixed 542215, fixed 910255⟩⟩,
    fixed 14390, fixed 114539, fixed 144409, fixed 11100, fixed 9988, fixed 219655⟩

theorem row11450_ok : row11450.ok = true := by decide +kernel

def row12000 : Line :=
  ⟨⟨fixed 12000000, fixed 12500000, 1000⟩,
    ⟨fixed 754000, fixed 693680, fixed 535340, fixed 294060,
    ⟨fixed 822501, fixed 789519, fixed 454065, fixed 774412, fixed 586403, fixed 919998⟩,
    ⟨fixed 823325, fixed 788730, fixed 454423, fixed 777241, fixed 588951, fixed 929346⟩,
    ⟨fixed 824150, fixed 787943, fixed 454781, fixed 780083, fixed 591509, fixed 922534⟩,
    ⟨fixed 824976, fixed 787157, fixed 455138, fixed 782934, fixed 594071, fixed 910255⟩⟩,
    fixed 13798, fixed 0, fixed 164273, fixed 11100, fixed 9988, fixed 226081⟩

theorem row12000_ok : row12000.ok = true := by decide +kernel

def row12500 : Line :=
  ⟨⟨fixed 12500000, fixed 12900000, 1000⟩,
    ⟨fixed 760000, fixed 699200, fixed 539600, fixed 296400,
    ⟨fixed 789601, fixed 765037, fixed 465318, fixed 728092, fixed 624583, fixed 919999⟩,
    ⟨fixed 790392, fixed 764273, fixed 465674, fixed 730993, fixed 627248, fixed 929346⟩,
    ⟨fixed 791184, fixed 763510, fixed 466029, fixed 733904, fixed 629918, fixed 922534⟩,
    ⟨fixed 791977, fixed 762749, fixed 466384, fixed 736829, fixed 632599, fixed 910255⟩⟩,
    fixed 12284, fixed 0, fixed 180801, fixed 11100, fixed 9988, fixed 227319⟩

theorem row12500_ok : row12500.ok = true := by decide +kernel

def row12900 : Line :=
  ⟨⟨fixed 12900000, fixed 13250000, 1000⟩,
    ⟨fixed 751000, fixed 690920, fixed 533210, fixed 292890,
    ⟨fixed 765118, fixed 744829, fixed 474817, fixed 698367, fixed 659778, fixed 919998⟩,
    ⟨fixed 765884, fixed 744085, fixed 475170, fixed 701349, fixed 662545, fixed 929346⟩,
    ⟨fixed 766651, fixed 743342, fixed 475524, fixed 704348, fixed 665329, fixed 922534⟩,
    ⟨fixed 767420, fixed 742601, fixed 475876, fixed 707357, fixed 668112, fixed 910255⟩⟩,
    fixed 12781, fixed 0, fixed 195689, fixed 11100, fixed 9988, fixed 228341⟩

theorem row12900_ok : row12900.ok = true := by decide +kernel

def row13250 : Line :=
  ⟨⟨fixed 13250000, fixed 13500000, 1000⟩,
    ⟨fixed 758000, fixed 697360, fixed 538180, fixed 295620,
    ⟨fixed 744907, fixed 731036, fixed 481411, fixed 670819, fixed 681539, fixed 919998⟩,
    ⟨fixed 745653, fixed 730305, fixed 481764, fixed 673850, fixed 684378, fixed 929346⟩,
    ⟨fixed 746400, fixed 729576, fixed 482115, fixed 676888, fixed 687215, fixed 922534⟩,
    ⟨fixed 747149, fixed 728849, fixed 482465, fixed 679940, fixed 690057, fixed 910255⟩⟩,
    fixed 11527, fixed 0, fixed 206547, fixed 11100, fixed 9988, fixed 229039⟩

theorem row13250_ok : row13250.ok = true := by decide +kernel

theorem gridLast : Covers (fixed 8350000).value (fixed 13500000).value :=
  Covers.join (row8350.covers row8350_ok)
    (Covers.join (row8850.covers row8850_ok)
    (Covers.join (row9450.covers row9450_ok)
    (Covers.join (row10100.covers row10100_ok)
    (Covers.join (row10800.covers row10800_ok)
    (Covers.join (row11450.covers row11450_ok)
    (Covers.join (row12000.covers row12000_ok)
    (Covers.join (row12500.covers row12500_ok)
    (Covers.join (row12900.covers row12900_ok)
    ((row13250.covers row13250_ok))))))))))
end
end HeatKernel.FirstFoot.Ensemble
