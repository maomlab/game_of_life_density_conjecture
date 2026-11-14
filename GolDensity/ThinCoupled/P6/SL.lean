import GolDensity.ThinCoupled.Packed

set_option maxRecDepth 100000

namespace ThinCoupled.P6

/-- successor lists of the row pairs. -/
noncomputable def SLt : KL :=
(.node 1938 [18, 33]
 (.node 880 [57]
 (.node 399 [24, 26, 41, 44, 45]
 (.node 165 [38]
 (.node 86 [60]
 (.node 51 [18, 33]
 (.node 30 [12, 18]
 (.node 15 [45]
 (.node 9 [0, 9, 18, 36, 63]
 (.node 0 [0, 9, 18, 27, 36, 45, 54]
 .nil
 .nil)
 .nil)
 (.node 27 [9, 18, 27, 36, 45, 54]
 (.node 18 [27, 45, 54, 63]
 .nil
 .nil)
 .nil))
 (.node 39 [45]
 (.node 36 [0, 9, 18, 36, 63]
 (.node 31 [12]
 .nil
 .nil)
 .nil)
 (.node 47 [13, 37]
 (.node 45 [0, 27, 45, 54]
 .nil
 .nil)
 .nil)))
 (.node 61 [41, 44]
 (.node 57 [45]
 (.node 55 [33]
 (.node 54 [9, 18, 27, 36, 45, 54]
 .nil
 .nil)
 .nil)
 (.node 60 [45]
 (.node 59 [33]
 .nil
 .nil)
 .nil))
 (.node 75 [30]
 (.node 63 [0, 1, 2, 4, 8, 9, 12, 16, 18, 32, 33, 36]
 (.node 62 [12]
 .nil
 .nil)
 .nil)
 (.node 83 [57]
 (.node 79 [26]
 .nil
 .nil)
 .nil))))
 (.node 126 [8]
 (.node 115 [16, 18, 25, 52]
 (.node 103 [45, 50]
 (.node 102 [30, 45]
 (.node 99 [54]
 .nil
 .nil)
 .nil)
 (.node 113 [57]
 (.node 111 [12, 13]
 .nil
 .nil)
 .nil))
 (.node 121 [57]
 (.node 119 [8, 24, 48]
 (.node 118 [8, 18, 24, 28]
 .nil
 .nil)
 .nil)
 (.node 125 [24]
 (.node 123 [16]
 .nil
 .nil)
 .nil)))
 (.node 143 [45]
 (.node 133 [27, 54]
 (.node 130 [63]
 (.node 127 [0, 8, 16, 32]
 .nil
 .nil)
 .nil)
 (.node 141 [11]
 (.node 139 [30]
 .nil
 .nil)
 .nil))
 (.node 155 [16, 48]
 (.node 150 [24, 26, 60]
 (.node 147 [48, 50, 57]
 .nil
 .nil)
 .nil)
 (.node 159 [8]
 (.node 158 [8]
 .nil
 .nil)
 .nil)))))
 (.node 267 [45, 51]
 (.node 229 [57]
 (.node 191 [0, 8, 32]
 (.node 179 [32]
 (.node 167 [45]
 (.node 166 [51]
 .nil
 .nil)
 .nil)
 (.node 183 [32]
 (.node 182 [16, 24]
 .nil
 .nil)
 .nil))
 (.node 207 [44]
 (.node 205 [60]
 (.node 195 [57, 59, 62]
 .nil
 .nil)
 .nil)
 (.node 227 [50]
 (.node 210 [24, 26]
 .nil
 .nil)
 .nil)))
 (.node 242 [16, 41, 50, 52]
 (.node 236 [44]
 (.node 231 [41, 44, 45, 48, 50]
 (.node 230 [25, 45, 50, 52]
 .nil
 .nil)
 .nil)
 (.node 239 [8]
 (.node 237 [24, 44, 45, 48, 52, 60]
 .nil
 .nil)
 .nil))
 (.node 249 [48]
 (.node 246 [8, 16, 24, 40]
 (.node 243 [48]
 .nil
 .nil)
 .nil)
 (.node 254 [8]
 (.node 251 [32]
 .nil
 .nil)
 .nil))))
 (.node 315 [32]
 (.node 284 [60]
 (.node 275 [57]
 (.node 271 [26, 45]
 (.node 270 [27]
 .nil
 .nil)
 .nil)
 (.node 283 [18, 32, 48, 49]
 (.node 278 [60]
 .nil
 .nil)
 .nil))
 (.node 294 [51]
 (.node 287 [24, 32, 48]
 (.node 286 [16, 18, 25, 52]
 .nil
 .nil)
 .nil)
 (.node 303 [33, 37]
 (.node 295 [50]
 .nil
 .nil)
 .nil)))
 (.node 347 [48]
 (.node 318 [16]
 (.node 317 [48]
 (.node 316 [60]
 .nil
 .nil)
 .nil)
 (.node 322 [63]
 (.node 319 [0, 8, 16, 32]
 .nil
 .nil)
 .nil))
 (.node 395 [25, 26, 45, 52]
 (.node 390 [59, 60, 62]
 (.node 374 [24]
 .nil
 .nil)
 .nil)
 (.node 398 [26]
 (.node 397 [60]
 .nil
 .nil)
 .nil))))))
 (.node 633 [9, 49]
 (.node 538 [15]
 (.node 446 [8]
 (.node 423 [41]
 (.node 411 [16, 32, 40, 48]
 (.node 410 [16, 25, 26, 44]
 (.node 402 [48, 50]
 .nil
 .nil)
 .nil)
 (.node 421 [57]
 (.node 414 [24]
 .nil
 .nil)
 .nil))
 (.node 431 [32]
 (.node 429 [24, 25, 41, 45, 48, 57]
 (.node 425 [41]
 .nil
 .nil)
 .nil)
 (.node 444 [24]
 (.node 443 [32]
 .nil
 .nil)
 .nil)))
 (.node 487 [41]
 (.node 463 [44]
 (.node 462 [28]
 (.node 455 [56]
 .nil
 .nil)
 .nil)
 (.node 483 [49]
 (.node 466 [56]
 .nil
 .nil)
 .nil))
 (.node 526 [15]
 (.node 504 [56]
 (.node 493 [56, 57, 60]
 .nil
 .nil)
 .nil)
 (.node 537 [51]
 (.node 527 [15]
 .nil
 .nil)
 .nil))))
 (.node 574 [1, 3, 6]
 (.node 564 [45, 51]
 (.node 543 [2]
 (.node 542 [2, 11, 18, 38]
 (.node 540 [54]
 .nil
 .nil)
 .nil)
 (.node 562 [39]
 (.node 559 [3]
 .nil
 .nil)
 .nil))
 (.node 569 [19]
 (.node 567 [1]
 (.node 566 [1, 3, 18, 35]
 .nil
 .nil)
 .nil)
 (.node 573 [33, 41]
 (.node 572 [22, 45]
 .nil
 .nil)
 .nil)))
 (.node 594 [9, 18, 27, 36, 45, 54]
 (.node 585 [0, 27, 45, 54, 63]
 (.node 576 [0, 9, 18, 36, 63]
 (.node 575 [0, 1, 2, 4]
 .nil
 .nil)
 .nil)
 (.node 591 [9, 14]
 (.node 589 [47]
 .nil
 .nil)
 .nil))
 (.node 617 [61]
 (.node 612 [0, 27, 45, 54, 63]
 (.node 603 [0, 9, 18, 36]
 .nil
 .nil)
 .nil)
 (.node 630 [0, 9, 18, 36]
 (.node 621 [9, 15, 18, 27, 36, 45, 54, 57]
 .nil
 .nil)
 .nil)))))
 (.node 798 [0, 12, 18]
 (.node 742 [11, 37]
 (.node 716 [30]
 (.node 706 [27]
 (.node 705 [63]
 (.node 639 [0]
 .nil
 .nil)
 .nil)
 (.node 710 [27, 30]
 (.node 708 [63]
 .nil
 .nil)
 .nil))
 (.node 729 [48]
 (.node 723 [48]
 (.node 717 [2, 45]
 .nil
 .nil)
 .nil)
 (.node 734 [8]
 (.node 730 [12]
 .nil
 .nil)
 .nil)))
 (.node 780 [63]
 (.node 755 [32]
 (.node 749 [13, 38, 45, 48]
 (.node 743 [37]
 .nil
 .nil)
 .nil)
 (.node 779 [19, 39]
 (.node 756 [24]
 .nil
 .nil)
 .nil))
 (.node 790 [18, 26, 50, 52]
 (.node 786 [18, 33, 51]
 (.node 783 [37, 39]
 .nil
 .nil)
 .nil)
 (.node 795 [33]
 (.node 794 [11, 18, 19, 22]
 .nil
 .nil)
 .nil))))
 (.node 841 [63]
 (.node 829 [32]
 (.node 820 [50, 57]
 (.node 815 [1]
 (.node 799 [0]
 .nil
 .nil)
 .nil)
 (.node 828 [41, 57]
 (.node 822 [33]
 .nil
 .nil)
 .nil))
 (.node 834 [27]
 (.node 831 [0]
 (.node 830 [0]
 .nil
 .nil)
 .nil)
 (.node 838 [27]
 (.node 835 [51, 54]
 .nil
 .nil)
 .nil)))
 (.node 871 [33]
 (.node 846 [18]
 (.node 845 [45, 47, 48, 57, 60]
 (.node 843 [13, 38]
 .nil
 .nil)
 .nil)
 (.node 854 [24]
 (.node 847 [38]
 .nil
 .nil)
 .nil))
 (.node 877 [11, 41, 45, 48, 57]
 (.node 876 [61]
 (.node 873 [57]
 .nil
 .nil)
 .nil)
 (.node 879 [0, 1]
 .nil
 .nil)))))))
 (.node 1420 [26, 27, 60]
 (.node 1083 [1]
 (.node 973 [41, 45]
 (.node 923 [32]
 (.node 904 [54, 63]
 (.node 900 [63]
 (.node 892 [24, 48, 56]
 (.node 889 [48]
 .nil
 .nil)
 .nil)
 (.node 903 [42]
 (.node 902 [27, 45]
 .nil
 .nil)
 .nil))
 (.node 911 [9]
 (.node 910 [14]
 (.node 909 [45]
 .nil
 .nil)
 .nil)
 (.node 922 [18]
 (.node 914 [18]
 .nil
 .nil)
 .nil)))
 (.node 964 [59, 63]
 (.node 961 [63]
 (.node 960 [63]
 (.node 924 [56]
 .nil
 .nil)
 .nil)
 (.node 963 [51, 54]
 (.node 962 [27, 51]
 .nil
 .nil)
 .nil))
 (.node 968 [62]
 (.node 967 [45]
 (.node 966 [26, 27, 30, 41, 45, 47]
 .nil
 .nil)
 .nil)
 (.node 972 [26]
 (.node 969 [57]
 .nil
 .nil)
 .nil))))
 (.node 1049 [51]
 (.node 998 [33]
 (.node 984 [24]
 (.node 975 [8]
 (.node 974 [8]
 .nil
 .nil)
 .nil)
 (.node 997 [57]
 (.node 986 [8, 16, 32]
 .nil
 .nil)
 .nil))
 (.node 1004 [24, 26, 44, 45, 48, 57]
 (.node 1001 [41]
 (.node 999 [33]
 .nil
 .nil)
 .nil)
 (.node 1040 [63]
 (.node 1005 [9, 41, 45, 48, 56, 57]
 .nil
 .nil)
 .nil)))
 (.node 1068 [52]
 (.node 1054 [4]
 (.node 1051 [2, 6]
 (.node 1050 [6, 15, 22]
 .nil
 .nil)
 .nil)
 (.node 1065 [25]
 (.node 1064 [27, 54]
 .nil
 .nil)
 .nil))
 (.node 1076 [30]
 (.node 1075 [1]
 (.node 1074 [3, 19, 39]
 .nil
 .nil)
 .nil)
 (.node 1081 [45]
 (.node 1078 [2, 3]
 .nil
 .nil)
 .nil)))))
 (.node 1201 [41]
 (.node 1171 [18, 33, 49, 50]
 (.node 1158 [30]
 (.node 1087 [0, 1, 4]
 (.node 1086 [4]
 (.node 1084 [45]
 .nil
 .nil)
 .nil)
 (.node 1155 [51]
 (.node 1152 [0, 9, 18, 36, 63]
 .nil
 .nil)
 .nil))
 (.node 1164 [30]
 (.node 1161 [0, 27, 45, 54, 63]
 (.node 1159 [45]
 .nil
 .nil)
 .nil)
 (.node 1170 [9, 12, 14, 18, 19, 22, 26, 27, 28, 30, 33, 35, 36, 45, 49, 50, 51, 54]
 (.node 1166 [13]
 .nil
 .nil)
 .nil)))
 (.node 1182 [0, 4, 8, 12]
 (.node 1178 [12, 14, 18, 22]
 (.node 1176 [30]
 (.node 1174 [12, 18, 26, 28]
 .nil
 .nil)
 .nil)
 (.node 1180 [44]
 (.node 1179 [0, 4, 9, 18, 32, 36]
 .nil
 .nil)
 .nil))
 (.node 1188 [0, 27, 45, 54, 63]
 (.node 1187 [37]
 (.node 1185 [51]
 .nil
 .nil)
 .nil)
 (.node 1200 [51]
 (.node 1197 [9, 18, 27, 36, 45, 54]
 .nil
 .nil)
 .nil))))
 (.node 1241 [48]
 (.node 1217 [63]
 (.node 1206 [0, 1, 8, 9, 18, 36]
 (.node 1203 [0, 1, 32, 33]
 (.node 1202 [18, 19, 33, 35]
 .nil
 .nil)
 .nil)
 (.node 1215 [0]
 (.node 1208 [45]
 .nil
 .nil)
 .nil))
 (.node 1227 [12]
 (.node 1220 [63]
 (.node 1218 [27, 30, 31]
 .nil
 .nil)
 .nil)
 (.node 1235 [48]
 (.node 1234 [18, 24, 26, 50]
 .nil
 .nil)
 .nil)))
 (.node 1266 [16, 18, 33]
 (.node 1253 [57]
 (.node 1249 [50, 54, 57]
 (.node 1242 [12]
 .nil
 .nil)
 .nil)
 (.node 1265 [48]
 (.node 1264 [57]
 .nil
 .nil)
 .nil))
 (.node 1409 [63]
 (.node 1400 [28, 49]
 (.node 1273 [8, 32, 48]
 .nil
 .nil)
 .nil)
 (.node 1412 [63]
 (.node 1410 [51, 54, 55]
 .nil
 .nil)
 .nil))))))
 (.node 1679 [1, 4, 6]
 (.node 1591 [1]
 (.node 1554 [3, 19]
 (.node 1436 [24]
 (.node 1430 [24]
 (.node 1426 [18, 26, 48, 50]
 (.node 1421 [60]
 .nil
 .nil)
 .nil)
 (.node 1434 [12, 16, 18]
 (.node 1432 [60]
 .nil
 .nil)
 .nil))
 (.node 1460 [24]
 (.node 1458 [33]
 (.node 1446 [33]
 .nil
 .nil)
 .nil)
 (.node 1551 [6]
 (.node 1468 [8, 24, 32]
 .nil
 .nil)
 .nil)))
 (.node 1573 [37]
 (.node 1564 [22]
 (.node 1560 [15, 31, 55]
 (.node 1558 [2, 13, 22, 38]
 .nil
 .nil)
 .nil)
 (.node 1567 [4]
 (.node 1566 [6]
 .nil
 .nil)
 .nil))
 (.node 1581 [3, 6, 37, 38, 39, 45]
 (.node 1580 [15]
 (.node 1577 [39]
 .nil
 .nil)
 .nil)
 (.node 1590 [1, 2, 3, 5]
 (.node 1588 [11, 22, 38, 45]
 .nil
 .nil)
 .nil))))
 (.node 1638 [3]
 (.node 1616 [27]
 (.node 1597 [1]
 (.node 1596 [6, 13, 22, 37, 45]
 (.node 1593 [37]
 .nil
 .nil)
 .nil)
 (.node 1611 [6]
 (.node 1608 [63]
 .nil
 .nil)
 .nil))
 (.node 1630 [4]
 (.node 1626 [6]
 (.node 1619 [33]
 .nil
 .nil)
 .nil)
 (.node 1633 [51]
 (.node 1632 [63]
 .nil
 .nil)
 .nil)))
 (.node 1660 [44]
 (.node 1648 [27, 51]
 (.node 1645 [6, 41, 45, 52]
 (.node 1641 [16, 45]
 .nil
 .nil)
 .nil)
 (.node 1652 [25, 44]
 (.node 1651 [1]
 .nil
 .nil)
 .nil))
 (.node 1675 [6]
 (.node 1672 [63]
 (.node 1670 [15]
 .nil
 .nil)
 .nil)
 (.node 1678 [6]
 (.node 1676 [15, 22, 54]
 .nil
 .nil)
 .nil)))))
 (.node 1773 [0, 9, 18, 36, 45, 54]
 (.node 1733 [2, 54]
 (.node 1690 [6]
 (.node 1683 [33]
 (.node 1682 [3, 18, 19, 22]
 (.node 1680 [27, 51, 59]
 .nil
 .nil)
 .nil)
 (.node 1689 [33]
 (.node 1686 [2, 12, 18]
 .nil
 .nil)
 .nil))
 (.node 1728 [0, 27, 45, 54, 63]
 (.node 1708 [15]
 (.node 1696 [63]
 .nil
 .nil)
 .nil)
 (.node 1732 [28, 30, 31, 63]
 (.node 1730 [11, 13, 15, 19]
 .nil
 .nil)
 .nil)))
 (.node 1746 [0, 9, 18, 36]
 (.node 1740 [22, 30]
 (.node 1737 [9, 18, 36, 45, 54]
 (.node 1734 [11, 13, 14, 15, 37, 39]
 .nil
 .nil)
 .nil)
 (.node 1744 [25, 26, 41, 57]
 (.node 1742 [4]
 .nil
 .nil)
 .nil))
 (.node 1761 [50, 51]
 (.node 1760 [35, 51, 59, 63]
 (.node 1755 [0]
 .nil
 .nil)
 .nil)
 (.node 1768 [16, 54]
 (.node 1764 [9, 18, 27, 36, 45, 54, 63]
 .nil
 .nil)
 .nil))))
 (.node 1846 [1]
 (.node 1806 [7]
 (.node 1782 [0]
 (.node 1777 [32]
 (.node 1776 [25, 41, 44, 49, 57, 60]
 .nil
 .nil)
 .nil)
 (.node 1800 [63]
 (.node 1796 [27, 63]
 .nil
 .nil)
 .nil))
 (.node 1816 [45, 54]
 (.node 1814 [18]
 (.node 1810 [18]
 .nil
 .nil)
 .nil)
 (.node 1836 [45]
 (.node 1820 [28]
 .nil
 .nil)
 .nil)))
 (.node 1926 [11, 15, 18, 37, 39]
 (.node 1920 [63]
 (.node 1852 [36]
 (.node 1848 [21]
 .nil
 .nil)
 .nil)
 (.node 1924 [27, 63]
 (.node 1922 [19, 39]
 .nil
 .nil)
 .nil))
 (.node 1932 [11, 18, 27, 30, 31, 47, 52, 54, 61, 62, 63]
 (.node 1931 [1, 2]
 (.node 1928 [54, 63]
 .nil
 .nil)
 .nil)
 (.node 1936 [50, 57]
 .nil
 .nil))))))))
 (.node 3020 [30]
 (.node 2469 [2, 45]
 (.node 2247 [42]
 (.node 2103 [2]
 (.node 2032 [48]
 (.node 1986 [19]
 (.node 1958 [1]
 (.node 1945 [32]
 (.node 1944 [18, 41, 52, 57, 60]
 .nil
 .nil)
 .nil)
 (.node 1984 [63]
 (.node 1972 [16, 32]
 .nil
 .nil)
 .nil))
 (.node 1996 [30]
 (.node 1992 [61]
 (.node 1988 [27, 60, 61, 63]
 .nil
 .nil)
 .nil)
 (.node 2016 [57]
 (.node 2008 [24]
 .nil
 .nil)
 .nil)))
 (.node 2087 [39]
 (.node 2075 [4, 6, 14, 18]
 (.node 2074 [15]
 (.node 2073 [30, 45]
 .nil
 .nil)
 .nil)
 (.node 2083 [39]
 (.node 2079 [4]
 .nil
 .nil)
 .nil))
 (.node 2098 [39]
 (.node 2097 [27]
 (.node 2095 [6]
 .nil
 .nil)
 .nil)
 (.node 2100 [30]
 (.node 2099 [2, 11, 18, 38]
 .nil
 .nil)
 .nil))))
 (.node 2151 [13, 15]
 (.node 2130 [12, 18, 30]
 (.node 2108 [22]
 (.node 2107 [3, 4, 6]
 (.node 2105 [19, 45]
 .nil
 .nil)
 .nil)
 (.node 2111 [0, 1, 2, 4]
 (.node 2109 [12, 44]
 .nil
 .nil)
 .nil))
 (.node 2139 [12]
 (.node 2137 [26, 60]
 (.node 2131 [18, 25, 26, 50]
 .nil
 .nil)
 .nil)
 (.node 2150 [15, 22]
 (.node 2145 [63]
 .nil
 .nil)
 .nil)))
 (.node 2169 [44, 60]
 (.node 2163 [0, 18, 33]
 (.node 2162 [18, 19, 22, 38]
 (.node 2159 [4]
 .nil
 .nil)
 .nil)
 (.node 2167 [0]
 (.node 2166 [12]
 .nil
 .nil)
 .nil))
 (.node 2175 [0]
 (.node 2173 [8]
 (.node 2171 [0]
 .nil
 .nil)
 .nil)
 (.node 2243 [45, 54]
 (.node 2241 [63]
 .nil
 .nil)
 .nil)))))
 (.node 2383 [12]
 (.node 2331 [0, 9, 18, 36]
 (.node 2289 [56]
 (.node 2275 [35]
 (.node 2272 [27, 63]
 (.node 2258 [18]
 .nil
 .nil)
 .nil)
 (.node 2279 [36]
 (.node 2277 [45]
 .nil
 .nil)
 .nil))
 (.node 2304 [0, 9, 18, 36, 63]
 (.node 2294 [8]
 (.node 2290 [18]
 .nil
 .nil)
 .nil)
 (.node 2322 [9, 18, 27, 36, 45, 54]
 (.node 2313 [0, 27, 45, 54, 63]
 .nil
 .nil)
 .nil)))
 (.node 2358 [0, 9, 18, 36]
 (.node 2343 [35, 36]
 (.node 2341 [47]
 (.node 2340 [0, 27, 45, 54, 63]
 .nil
 .nil)
 .nil)
 (.node 2349 [9, 18, 27, 36, 39, 45, 54, 60]
 (.node 2348 [61]
 .nil
 .nil)
 .nil))
 (.node 2370 [54]
 (.node 2367 [0]
 (.node 2364 [28, 36]
 .nil
 .nil)
 .nil)
 (.node 2374 [27, 30]
 (.node 2371 [54]
 .nil
 .nil)
 .nil))))
 (.node 2425 [24, 48, 56]
 (.node 2406 [11, 37]
 (.node 2403 [18]
 (.node 2392 [60]
 (.node 2387 [48]
 .nil
 .nil)
 .nil)
 (.node 2405 [24, 45, 47, 57, 60]
 (.node 2404 [63]
 .nil
 .nil)
 .nil))
 (.node 2412 [60]
 (.node 2409 [61]
 (.node 2407 [11]
 .nil
 .nil)
 .nil)
 (.node 2415 [0, 4]
 (.node 2413 [24, 38, 44, 45, 60]
 .nil
 .nil)
 .nil)))
 (.node 2443 [13, 38]
 (.node 2434 [54]
 (.node 2433 [63]
 (.node 2428 [24]
 .nil
 .nil)
 .nil)
 (.node 2436 [63]
 (.node 2435 [51, 54]
 .nil
 .nil)
 .nil))
 (.node 2457 [48]
 (.node 2454 [24]
 (.node 2447 [13]
 .nil
 .nil)
 .nil)
 (.node 2465 [51]
 (.node 2462 [8]
 .nil
 .nil)
 .nil))))))
 (.node 2829 [47]
 (.node 2544 [48]
 (.node 2507 [12]
 (.node 2497 [62, 63]
 (.node 2483 [32]
 (.node 2482 [33]
 (.node 2477 [11, 24, 37, 45]
 .nil
 .nil)
 .nil)
 (.node 2496 [63]
 (.node 2484 [24]
 .nil
 .nil)
 .nil))
 (.node 2500 [63]
 (.node 2499 [44, 45, 47, 50, 51, 54]
 (.node 2498 [30, 54]
 .nil
 .nil)
 .nil)
 (.node 2503 [45]
 (.node 2502 [27, 30]
 .nil
 .nil)
 .nil)))
 (.node 2532 [60]
 (.node 2528 [59]
 (.node 2511 [12]
 (.node 2509 [60]
 .nil
 .nil)
 .nil)
 (.node 2531 [32]
 (.node 2529 [50]
 .nil
 .nil)
 .nil))
 (.node 2537 [24, 41, 45, 48, 50, 60]
 (.node 2535 [32]
 (.node 2533 [44, 45]
 .nil
 .nil)
 .nil)
 (.node 2541 [24, 36, 44, 45, 56, 60]
 (.node 2540 [44]
 .nil
 .nil)
 .nil))))
 (.node 2661 [47]
 (.node 2633 [63]
 (.node 2587 [6]
 (.node 2576 [63]
 (.node 2546 [8, 16, 32]
 .nil
 .nil)
 .nil)
 (.node 2630 [15]
 (.node 2614 [3]
 .nil
 .nil)
 .nil))
 (.node 2640 [27]
 (.node 2639 [6]
 (.node 2637 [15]
 .nil
 .nil)
 .nil)
 (.node 2649 [41, 52]
 (.node 2648 [30, 54]
 .nil
 .nil)
 .nil)))
 (.node 2674 [3]
 (.node 2669 [6, 13, 15, 25, 45]
 (.node 2665 [6, 15, 39, 45, 61]
 (.node 2663 [3, 6, 7]
 .nil
 .nil)
 .nil)
 (.node 2673 [18]
 (.node 2672 [27]
 .nil
 .nil)
 .nil))
 (.node 2685 [0, 8]
 (.node 2684 [12]
 (.node 2681 [52]
 .nil
 .nil)
 .nil)
 (.node 2819 [39]
 (.node 2695 [14, 35]
 .nil
 .nil)
 .nil)))))
 (.node 2898 [0, 9, 18, 36]
 (.node 2868 [25, 44]
 (.node 2852 [63]
 (.node 2840 [54]
 (.node 2832 [54]
 (.node 2831 [3, 6, 7]
 .nil
 .nil)
 .nil)
 (.node 2844 [18]
 (.node 2842 [6]
 .nil
 .nil)
 .nil))
 (.node 2860 [3, 15, 39, 45, 61]
 (.node 2855 [3]
 (.node 2853 [39]
 .nil
 .nil)
 .nil)
 (.node 2864 [27, 51]
 (.node 2861 [3, 37, 39, 45, 52]
 .nil
 .nil)
 .nil)))
 (.node 2886 [14, 15]
 (.node 2877 [0, 32]
 (.node 2876 [25]
 (.node 2873 [33]
 .nil
 .nil)
 .nil)
 (.node 2883 [35, 39]
 (.node 2880 [0, 27, 45, 54, 63]
 .nil
 .nil)
 .nil))
 (.node 2891 [4, 6]
 (.node 2889 [9, 18, 27, 36, 45, 54, 63]
 (.node 2887 [15, 18, 39]
 .nil
 .nil)
 .nil)
 (.node 2895 [0, 2, 4, 6]
 (.node 2893 [11, 13, 14, 15, 45, 47, 60]
 .nil
 .nil)
 .nil))))
 (.node 2932 [8, 24]
 (.node 2918 [1, 3]
 (.node 2907 [0]
 (.node 2905 [32, 48]
 (.node 2904 [28, 60]
 .nil
 .nil)
 .nil)
 (.node 2917 [35, 37, 38, 39, 45, 47, 57]
 (.node 2916 [9, 18, 27, 36, 45, 54, 63]
 .nil
 .nil)
 .nil))
 (.node 2924 [15, 28, 44, 45, 52, 60, 61]
 (.node 2921 [25, 39, 41, 45, 49, 57, 61]
 (.node 2919 [0, 1, 2, 3]
 .nil
 .nil)
 .nil)
 (.node 2928 [49, 57]
 (.node 2925 [0, 3, 6, 9, 11, 13, 15, 18, 24, 25, 27, 36, 37, 38, 39, 41, 44, 45, 48, 52, 54, 57, 60]
 .nil
 .nil)
 .nil)))
 (.node 3009 [59, 63]
 (.node 2937 [0, 16, 32, 48]
 (.node 2936 [18, 57, 60]
 (.node 2934 [0]
 .nil
 .nil)
 .nil)
 (.node 3008 [63]
 (.node 2940 [0, 8, 16, 24]
 .nil
 .nil)
 .nil))
 (.node 3014 [15]
 (.node 3012 [62, 63]
 (.node 3011 [39]
 .nil
 .nil)
 .nil)
 (.node 3016 [62]
 .nil
 .nil)))))))
 (.node 3522 [22]
 (.node 3265 [54, 63]
 (.node 3155 [18]
 (.node 3113 [39]
 (.node 3090 [6, 22]
 (.node 3041 [51]
 (.node 3040 [59]
 (.node 3021 [9, 13, 44, 45]
 .nil
 .nil)
 .nil)
 (.node 3085 [13]
 (.node 3045 [36, 37, 41, 45]
 .nil
 .nil)
 .nil))
 (.node 3099 [2, 4, 5, 6]
 (.node 3097 [11, 19, 38, 45]
 (.node 3091 [2, 11, 19, 37]
 .nil
 .nil)
 .nil)
 (.node 3111 [3]
 (.node 3103 [4]
 .nil
 .nil)
 .nil)))
 (.node 3127 [1]
 (.node 3120 [31, 39, 55]
 (.node 3117 [3, 6, 11, 13, 15, 45]
 (.node 3116 [15]
 .nil
 .nil)
 .nil)
 (.node 3123 [3]
 (.node 3121 [19]
 .nil
 .nil)
 .nil))
 (.node 3133 [4]
 (.node 3132 [13]
 (.node 3129 [3, 13, 19, 37, 45]
 .nil
 .nil)
 .nil)
 (.node 3154 [18]
 (.node 3137 [54, 63]
 .nil
 .nil)
 .nil))))
 (.node 3218 [6, 18, 19, 22]
 (.node 3185 [49]
 (.node 3171 [7]
 (.node 3168 [63]
 (.node 3163 [4]
 .nil
 .nil)
 .nil)
 (.node 3184 [27, 45]
 (.node 3177 [45]
 .nil
 .nil)
 .nil))
 (.node 3203 [39]
 (.node 3193 [9]
 (.node 3192 [21]
 .nil
 .nil)
 .nil)
 (.node 3216 [30, 54, 62]
 (.node 3208 [63]
 .nil
 .nil)
 .nil)))
 (.node 3238 [3]
 (.node 3232 [63]
 (.node 3222 [12]
 (.node 3219 [2, 18, 33]
 .nil
 .nil)
 .nil)
 (.node 3235 [3]
 (.node 3233 [19, 27, 39]
 .nil
 .nil)
 .nil))
 (.node 3250 [3]
 (.node 3241 [39]
 (.node 3239 [1, 3, 4]
 .nil
 .nil)
 .nil)
 (.node 3264 [63]
 (.node 3252 [12]
 .nil
 .nil)
 .nil)))))
 (.node 3378 [3]
 (.node 3336 [63]
 (.node 3289 [8, 16]
 (.node 3275 [4]
 (.node 3267 [13, 15, 18, 38, 39]
 (.node 3266 [15, 22]
 .nil
 .nil)
 .nil)
 (.node 3282 [12, 18]
 (.node 3280 [26, 60]
 .nil
 .nil)
 .nil))
 (.node 3302 [2, 4]
 (.node 3297 [18, 25, 27, 38, 47, 51, 54, 55, 59, 61, 63]
 (.node 3296 [27, 63]
 .nil
 .nil)
 .nil)
 (.node 3316 [8]
 (.node 3312 [18, 25, 44, 57, 60]
 .nil
 .nil)
 .nil)))
 (.node 3353 [41, 52]
 (.node 3344 [54]
 (.node 3340 [30]
 (.node 3339 [6]
 .nil
 .nil)
 .nil)
 (.node 3352 [30, 54]
 (.node 3350 [12]
 .nil
 .nil)
 .nil))
 (.node 3366 [3]
 (.node 3360 [63]
 (.node 3358 [4]
 .nil
 .nil)
 .nil)
 (.node 3373 [3, 25, 44, 45]
 (.node 3372 [16, 45]
 .nil
 .nil)
 .nil))))
 (.node 3474 [0, 9, 18, 36]
 (.node 3459 [13, 15, 35, 37, 38, 39]
 (.node 3456 [0, 27, 45, 54, 63]
 (.node 3385 [41]
 (.node 3379 [1]
 .nil
 .nil)
 .nil)
 (.node 3458 [22, 37, 38, 39]
 (.node 3457 [49, 51, 55, 63]
 .nil
 .nil)
 .nil))
 (.node 3465 [9, 18, 27, 36, 45, 54, 63]
 (.node 3464 [14, 30, 62, 63]
 (.node 3461 [2, 27]
 .nil
 .nil)
 .nil)
 (.node 3472 [44, 50, 52, 60]
 (.node 3468 [26, 30]
 .nil
 .nil)
 .nil)))
 (.node 3492 [9, 18, 27, 36, 45]
 (.node 3484 [8]
 (.node 3483 [0]
 (.node 3480 [28, 41, 44, 52, 57, 60]
 .nil
 .nil)
 .nil)
 (.node 3491 [1]
 (.node 3489 [19, 51]
 .nil
 .nil)
 .nil))
 (.node 3510 [0]
 (.node 3501 [0, 9, 18, 27, 36, 45]
 (.node 3496 [16, 27]
 .nil
 .nil)
 .nil)
 (.node 3521 [54, 57, 61, 63]
 (.node 3520 [63]
 .nil
 .nil)
 .nil))))))
 (.node 3853 [3, 6, 13, 22, 39, 45]
 (.node 3681 [19]
 (.node 3641 [37]
 (.node 3591 [7]
 (.node 3552 [61]
 (.node 3544 [24]
 (.node 3528 [60]
 .nil
 .nil)
 .nil)
 (.node 3568 [48]
 (.node 3553 [51]
 .nil
 .nil)
 .nil))
 (.node 3629 [7, 15, 39]
 (.node 3612 [14]
 (.node 3602 [7]
 .nil
 .nil)
 .nil)
 (.node 3640 [7]
 (.node 3633 [35]
 .nil
 .nil)
 .nil)))
 (.node 3657 [15]
 (.node 3649 [55]
 (.node 3648 [63]
 (.node 3644 [13]
 .nil
 .nil)
 .nil)
 (.node 3656 [63]
 (.node 3651 [3]
 .nil
 .nil)
 .nil))
 (.node 3667 [1, 2, 4]
 (.node 3664 [27, 30]
 (.node 3661 [13]
 .nil
 .nil)
 .nil)
 (.node 3680 [31, 63]
 (.node 3672 [30, 54]
 .nil
 .nil)
 .nil))))
 (.node 3777 [47]
 (.node 3697 [1]
 (.node 3692 [15]
 (.node 3689 [13, 45]
 (.node 3685 [3, 6, 15, 19, 37, 45]
 .nil
 .nil)
 .nil)
 (.node 3696 [13, 19, 27, 45, 51, 61]
 (.node 3693 [6, 7, 9, 13, 15, 45]
 .nil
 .nil)
 .nil))
 (.node 3705 [1]
 (.node 3704 [45]
 (.node 3700 [12]
 .nil
 .nil)
 .nil)
 (.node 3776 [63]
 (.node 3708 [12]
 .nil
 .nil)
 .nil)))
 (.node 3809 [51]
 (.node 3782 [6]
 (.node 3780 [15]
 (.node 3779 [3]
 .nil
 .nil)
 .nil)
 (.node 3808 [27, 39, 47, 63]
 (.node 3792 [26]
 .nil
 .nil)
 .nil))
 (.node 3846 [6]
 (.node 3844 [31]
 (.node 3840 [63]
 .nil
 .nil)
 .nil)
 (.node 3852 [22]
 (.node 3848 [55, 63]
 .nil
 .nil)
 .nil)))))
 (.node 3945 [9, 37, 41, 45]
 (.node 3888 [27, 51]
 (.node 3872 [63]
 (.node 3864 [22, 30, 37, 45, 54, 61]
 (.node 3862 [1, 2, 4]
 (.node 3856 [51, 54]
 .nil
 .nil)
 .nil)
 (.node 3868 [4]
 (.node 3865 [33]
 .nil
 .nil)
 .nil))
 (.node 3881 [39]
 (.node 3877 [37]
 (.node 3876 [39]
 .nil
 .nil)
 .nil)
 (.node 3885 [3, 7, 36, 37, 39, 45]
 (.node 3884 [37, 45]
 .nil
 .nil)
 .nil)))
 (.node 3908 [31]
 (.node 3900 [4]
 (.node 3897 [33]
 (.node 3896 [45]
 .nil
 .nil)
 .nil)
 (.node 3905 [55]
 (.node 3904 [63]
 .nil
 .nil)
 .nil))
 (.node 3928 [60]
 (.node 3916 [30]
 (.node 3912 [31, 63]
 .nil
 .nil)
 .nil)
 (.node 3937 [51]
 (.node 3936 [55, 63]
 .nil
 .nil)
 .nil))))
 (.node 4033 [11, 15, 19, 22, 35, 38, 39, 47, 49, 51, 54, 55]
 (.node 3972 [47]
 (.node 3968 [63]
 (.node 3952 [57]
 (.node 3948 [13, 36, 44, 45]
 .nil
 .nil)
 .nil)
 (.node 3971 [3]
 (.node 3969 [39]
 .nil
 .nil)
 .nil))
 (.node 3980 [30]
 (.node 3976 [15, 47, 54, 63]
 (.node 3974 [6]
 .nil
 .nil)
 .nil)
 (.node 4032 [9, 15, 18, 27, 30, 31, 36, 39, 45, 47, 51, 54, 55, 57, 59, 60, 61, 62, 63]
 (.node 3984 [50]
 .nil
 .nil)
 .nil)))
 (.node 4048 [16, 40]
 (.node 4040 [14, 25, 26, 28, 30, 50, 52, 54, 57, 60, 61, 62]
 (.node 4036 [11, 14, 15, 19, 22, 27, 28, 30, 31, 38, 39, 47]
 (.node 4034 [2, 5]
 .nil
 .nil)
 .nil)
 (.node 4044 [12, 30]
 (.node 4041 [0, 9, 13, 18, 36, 41, 45, 54]
 .nil
 .nil)
 .nil))
 (.node 4065 [33, 51]
 (.node 4064 [25, 26, 27, 35, 49, 50, 51, 52, 57, 59, 60, 61]
 (.node 4050 [0]
 .nil
 .nil)
 .nil)
 (.node 4068 [0, 9, 18, 27, 36, 37, 44, 45]
 .nil
 .nil)))))))))

end ThinCoupled.P6
