import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2112 : Bucket := ([1816, 235, 655], [[7, 6, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs2112 : b2112.2.all (fun w => decide (numericShortKey w = b2112.1)) = true := by decide +kernel

private theorem pass2112 : (mixedCheck b2112 || distinguishes numericPairs b2112) = true := by
  rw [show mixedCheck b2112 = true from (numericMixedCheck_eq b2112).symm.trans (by decide +kernel : numericMixedCheck b2112 = true), Bool.true_or]

def b2113 : Bucket := ([1818, 242, 682], [[7, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2113 : b2113.2.all (fun w => decide (numericShortKey w = b2113.1)) = true := by decide +kernel

private theorem pass2113 : (mixedCheck b2113 || distinguishes numericPairs b2113) = true := by
  rw [show mixedCheck b2113 = true from (numericMixedCheck_eq b2113).symm.trans (by decide +kernel : numericMixedCheck b2113 = true), Bool.true_or]

def b2114 : Bucket := ([1819, 238, 658], [[7, 6, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2114 : b2114.2.all (fun w => decide (numericShortKey w = b2114.1)) = true := by decide +kernel

private theorem pass2114 : (mixedCheck b2114 || distinguishes numericPairs b2114) = true := by
  rw [show mixedCheck b2114 = true from (numericMixedCheck_eq b2114).symm.trans (by decide +kernel : numericMixedCheck b2114 = true), Bool.true_or]

def b2115 : Bucket := ([1819, 242, 664], [[6, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2115 : b2115.2.all (fun w => decide (numericShortKey w = b2115.1)) = true := by decide +kernel

private theorem pass2115 : (mixedCheck b2115 || distinguishes numericPairs b2115) = true := by
  rw [show mixedCheck b2115 = true from (numericMixedCheck_eq b2115).symm.trans (by decide +kernel : numericMixedCheck b2115 = true), Bool.true_or]

def b2116 : Bucket := ([1820, 242, 674], [[6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2116 : b2116.2.all (fun w => decide (numericShortKey w = b2116.1)) = true := by decide +kernel

private theorem pass2116 : (mixedCheck b2116 || distinguishes numericPairs b2116) = true := by
  rw [show mixedCheck b2116 = true from (numericMixedCheck_eq b2116).symm.trans (by decide +kernel : numericMixedCheck b2116 = true), Bool.true_or]

def b2117 : Bucket := ([1820, 243, 682], [[7, 7, 5, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2117 : b2117.2.all (fun w => decide (numericShortKey w = b2117.1)) = true := by decide +kernel

private theorem pass2117 : (mixedCheck b2117 || distinguishes numericPairs b2117) = true := by
  rw [show mixedCheck b2117 = true from (numericMixedCheck_eq b2117).symm.trans (by decide +kernel : numericMixedCheck b2117 = true), Bool.true_or]

def b2118 : Bucket := ([1820, 249, 730], [[9, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2118 : b2118.2.all (fun w => decide (numericShortKey w = b2118.1)) = true := by decide +kernel

private theorem pass2118 : (mixedCheck b2118 || distinguishes numericPairs b2118) = true := by
  rw [show mixedCheck b2118 = true from (numericMixedCheck_eq b2118).symm.trans (by decide +kernel : numericMixedCheck b2118 = true), Bool.true_or]

def b2119 : Bucket := ([1821, 243, 687], [[9, 4, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2119 : b2119.2.all (fun w => decide (numericShortKey w = b2119.1)) = true := by decide +kernel

private theorem pass2119 : (mixedCheck b2119 || distinguishes numericPairs b2119) = true := by
  rw [show mixedCheck b2119 = true from (numericMixedCheck_eq b2119).symm.trans (by decide +kernel : numericMixedCheck b2119 = true), Bool.true_or]

def b2120 : Bucket := ([1822, 231, 626], [[7, 7, 5, 3, 3, 3, 1, 1]])

private theorem hs2120 : b2120.2.all (fun w => decide (numericShortKey w = b2120.1)) = true := by decide +kernel

private theorem pass2120 : (mixedCheck b2120 || distinguishes numericPairs b2120) = true := by
  rw [show mixedCheck b2120 = true from (numericMixedCheck_eq b2120).symm.trans (by decide +kernel : numericMixedCheck b2120 = true), Bool.true_or]

def b2121 : Bucket := ([1822, 256, 748], [[11, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1], [11, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2121 : b2121.2.all (fun w => decide (numericShortKey w = b2121.1)) = true := by decide +kernel

private theorem pass2121 : (mixedCheck b2121 || distinguishes numericPairs b2121) = true := by
  rw [show mixedCheck b2121 = true from (numericMixedCheck_eq b2121).symm.trans (by decide +kernel : numericMixedCheck b2121 = true), Bool.true_or]

def b2122 : Bucket := ([1823, 229, 619], [[7, 5, 5, 4, 3, 2, 2, 2]])

private theorem hs2122 : b2122.2.all (fun w => decide (numericShortKey w = b2122.1)) = true := by decide +kernel

private theorem pass2122 : (mixedCheck b2122 || distinguishes numericPairs b2122) = true := by
  rw [show mixedCheck b2122 = true from (numericMixedCheck_eq b2122).symm.trans (by decide +kernel : numericMixedCheck b2122 = true), Bool.true_or]

def b2123 : Bucket := ([1823, 231, 632], [[6, 5, 5, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2123 : b2123.2.all (fun w => decide (numericShortKey w = b2123.1)) = true := by decide +kernel

private theorem pass2123 : (mixedCheck b2123 || distinguishes numericPairs b2123) = true := by
  rw [show mixedCheck b2123 = true from (numericMixedCheck_eq b2123).symm.trans (by decide +kernel : numericMixedCheck b2123 = true), Bool.true_or]

def b2124 : Bucket := ([1823, 235, 661], [[8, 4, 4, 3, 3, 3, 2, 2, 1]])

private theorem hs2124 : b2124.2.all (fun w => decide (numericShortKey w = b2124.1)) = true := by decide +kernel

private theorem pass2124 : (mixedCheck b2124 || distinguishes numericPairs b2124) = true := by
  rw [show mixedCheck b2124 = true from (numericMixedCheck_eq b2124).symm.trans (by decide +kernel : numericMixedCheck b2124 = true), Bool.true_or]

def b2125 : Bucket := ([1823, 237, 657], [[6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2125 : b2125.2.all (fun w => decide (numericShortKey w = b2125.1)) = true := by decide +kernel

private theorem pass2125 : (mixedCheck b2125 || distinguishes numericPairs b2125) = true := by
  rw [show mixedCheck b2125 = true from (numericMixedCheck_eq b2125).symm.trans (by decide +kernel : numericMixedCheck b2125 = true), Bool.true_or]

def b2126 : Bucket := ([1823, 242, 672], [[7, 7, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2126 : b2126.2.all (fun w => decide (numericShortKey w = b2126.1)) = true := by decide +kernel

private theorem pass2126 : (mixedCheck b2126 || distinguishes numericPairs b2126) = true := by
  rw [show mixedCheck b2126 = true from (numericMixedCheck_eq b2126).symm.trans (by decide +kernel : numericMixedCheck b2126 = true), Bool.true_or]

def b2127 : Bucket := ([1824, 232, 626], [[7, 7, 4, 3, 3, 3, 2, 1]])

private theorem hs2127 : b2127.2.all (fun w => decide (numericShortKey w = b2127.1)) = true := by decide +kernel

private theorem pass2127 : (mixedCheck b2127 || distinguishes numericPairs b2127) = true := by
  rw [show mixedCheck b2127 = true from (numericMixedCheck_eq b2127).symm.trans (by decide +kernel : numericMixedCheck b2127 = true), Bool.true_or]

def b2128 : Bucket := ([1824, 241, 664], [[6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2128 : b2128.2.all (fun w => decide (numericShortKey w = b2128.1)) = true := by decide +kernel

private theorem pass2128 : (mixedCheck b2128 || distinguishes numericPairs b2128) = true := by
  rw [show mixedCheck b2128 = true from (numericMixedCheck_eq b2128).symm.trans (by decide +kernel : numericMixedCheck b2128 = true), Bool.true_or]

def b2129 : Bucket := ([1825, 230, 625], [[6, 5, 4, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2129 : b2129.2.all (fun w => decide (numericShortKey w = b2129.1)) = true := by decide +kernel

private theorem pass2129 : (mixedCheck b2129 || distinguishes numericPairs b2129) = true := by
  rw [show mixedCheck b2129 = true from (numericMixedCheck_eq b2129).symm.trans (by decide +kernel : numericMixedCheck b2129 = true), Bool.true_or]

def b2130 : Bucket := ([1825, 237, 661], [[8, 5, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs2130 : b2130.2.all (fun w => decide (numericShortKey w = b2130.1)) = true := by decide +kernel

private theorem pass2130 : (mixedCheck b2130 || distinguishes numericPairs b2130) = true := by
  rw [show mixedCheck b2130 = true from (numericMixedCheck_eq b2130).symm.trans (by decide +kernel : numericMixedCheck b2130 = true), Bool.true_or]

def b2131 : Bucket := ([1825, 239, 663], [[6, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2131 : b2131.2.all (fun w => decide (numericShortKey w = b2131.1)) = true := by decide +kernel

private theorem pass2131 : (mixedCheck b2131 || distinguishes numericPairs b2131) = true := by
  rw [show mixedCheck b2131 = true from (numericMixedCheck_eq b2131).symm.trans (by decide +kernel : numericMixedCheck b2131 = true), Bool.true_or]

def b2132 : Bucket := ([1825, 247, 720], [[8, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2132 : b2132.2.all (fun w => decide (numericShortKey w = b2132.1)) = true := by decide +kernel

private theorem pass2132 : (mixedCheck b2132 || distinguishes numericPairs b2132) = true := by
  rw [show mixedCheck b2132 = true from (numericMixedCheck_eq b2132).symm.trans (by decide +kernel : numericMixedCheck b2132 = true), Bool.true_or]

def b2133 : Bucket := ([1825, 259, 760], [[11, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2133 : b2133.2.all (fun w => decide (numericShortKey w = b2133.1)) = true := by decide +kernel

private theorem pass2133 : (mixedCheck b2133 || distinguishes numericPairs b2133) = true := by
  rw [show mixedCheck b2133 = true from (numericMixedCheck_eq b2133).symm.trans (by decide +kernel : numericMixedCheck b2133 = true), Bool.true_or]

def b2134 : Bucket := ([1828, 233, 656], [[7, 4, 4, 4, 3, 3, 2, 1, 1, 1]])

private theorem hs2134 : b2134.2.all (fun w => decide (numericShortKey w = b2134.1)) = true := by decide +kernel

private theorem pass2134 : (mixedCheck b2134 || distinguishes numericPairs b2134) = true := by
  rw [show mixedCheck b2134 = true from (numericMixedCheck_eq b2134).symm.trans (by decide +kernel : numericMixedCheck b2134 = true), Bool.true_or]

def b2135 : Bucket := ([1828, 247, 697], [[7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2135 : b2135.2.all (fun w => decide (numericShortKey w = b2135.1)) = true := by decide +kernel

private theorem pass2135 : (mixedCheck b2135 || distinguishes numericPairs b2135) = true := by
  rw [show mixedCheck b2135 = true from (numericMixedCheck_eq b2135).symm.trans (by decide +kernel : numericMixedCheck b2135 = true), Bool.true_or]

def b2136 : Bucket := ([1828, 253, 732], [[9, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2136 : b2136.2.all (fun w => decide (numericShortKey w = b2136.1)) = true := by decide +kernel

private theorem pass2136 : (mixedCheck b2136 || distinguishes numericPairs b2136) = true := by
  rw [show mixedCheck b2136 = true from (numericMixedCheck_eq b2136).symm.trans (by decide +kernel : numericMixedCheck b2136 = true), Bool.true_or]

def b2137 : Bucket := ([1830, 230, 627], [[7, 7, 6, 4, 2, 2, 1, 1]])

private theorem hs2137 : b2137.2.all (fun w => decide (numericShortKey w = b2137.1)) = true := by decide +kernel

private theorem pass2137 : (mixedCheck b2137 || distinguishes numericPairs b2137) = true := by
  rw [show mixedCheck b2137 = true from (numericMixedCheck_eq b2137).symm.trans (by decide +kernel : numericMixedCheck b2137 = true), Bool.true_or]

def b2138 : Bucket := ([1830, 230, 635], [[7, 6, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs2138 : b2138.2.all (fun w => decide (numericShortKey w = b2138.1)) = true := by decide +kernel

private theorem pass2138 : (mixedCheck b2138 || distinguishes numericPairs b2138) = true := by
  rw [show mixedCheck b2138 = true from (numericMixedCheck_eq b2138).symm.trans (by decide +kernel : numericMixedCheck b2138 = true), Bool.true_or]

def b2139 : Bucket := ([1830, 239, 679], [[7, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2139 : b2139.2.all (fun w => decide (numericShortKey w = b2139.1)) = true := by decide +kernel

private theorem pass2139 : (mixedCheck b2139 || distinguishes numericPairs b2139) = true := by
  rw [show mixedCheck b2139 = true from (numericMixedCheck_eq b2139).symm.trans (by decide +kernel : numericMixedCheck b2139 = true), Bool.true_or]

def b2140 : Bucket := ([1830, 240, 689], [[9, 4, 4, 4, 3, 3, 1, 1, 1], [9, 6, 6, 4, 1, 1, 1, 1, 1]])

private theorem hs2140 : b2140.2.all (fun w => decide (numericShortKey w = b2140.1)) = true := by decide +kernel

private theorem pass2140 : (mixedCheck b2140 || distinguishes numericPairs b2140) = true := by
  rw [show mixedCheck b2140 = true from (numericMixedCheck_eq b2140).symm.trans (by decide +kernel : numericMixedCheck b2140 = true), Bool.true_or]

def b2141 : Bucket := ([1830, 243, 680], [[9, 5, 4, 2, 2, 2, 2, 2, 2], [9, 9, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2141 : b2141.2.all (fun w => decide (numericShortKey w = b2141.1)) = true := by decide +kernel

private theorem pass2141 : (mixedCheck b2141 || distinguishes numericPairs b2141) = true := by
  rw [show mixedCheck b2141 = true from (numericMixedCheck_eq b2141).symm.trans (by decide +kernel : numericMixedCheck b2141 = true), Bool.true_or]

def b2142 : Bucket := ([1830, 243, 695], [[9, 4, 4, 4, 2, 2, 2, 2, 1], [9, 8, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs2142 : b2142.2.all (fun w => decide (numericShortKey w = b2142.1)) = true := by decide +kernel

private theorem pass2142 : (mixedCheck b2142 || distinguishes numericPairs b2142) = true := by
  rw [show mixedCheck b2142 = true from (numericMixedCheck_eq b2142).symm.trans (by decide +kernel : numericMixedCheck b2142 = true), Bool.true_or]

def b2143 : Bucket := ([1832, 236, 653], [[6, 6, 5, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs2143 : b2143.2.all (fun w => decide (numericShortKey w = b2143.1)) = true := by decide +kernel

private theorem pass2143 : (mixedCheck b2143 || distinguishes numericPairs b2143) = true := by
  rw [show mixedCheck b2143 = true from (numericMixedCheck_eq b2143).symm.trans (by decide +kernel : numericMixedCheck b2143 = true), Bool.true_or]

def b2144 : Bucket := ([1832, 257, 736], [[10, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2144 : b2144.2.all (fun w => decide (numericShortKey w = b2144.1)) = true := by decide +kernel

private theorem pass2144 : (mixedCheck b2144 || distinguishes numericPairs b2144) = true := by
  rw [show mixedCheck b2144 = true from (numericMixedCheck_eq b2144).symm.trans (by decide +kernel : numericMixedCheck b2144 = true), Bool.true_or]

def b2145 : Bucket := ([1833, 237, 669], [[7, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2145 : b2145.2.all (fun w => decide (numericShortKey w = b2145.1)) = true := by decide +kernel

private theorem pass2145 : (mixedCheck b2145 || distinguishes numericPairs b2145) = true := by
  rw [show mixedCheck b2145 = true from (numericMixedCheck_eq b2145).symm.trans (by decide +kernel : numericMixedCheck b2145 = true), Bool.true_or]

def b2146 : Bucket := ([1833, 246, 702], [[7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2146 : b2146.2.all (fun w => decide (numericShortKey w = b2146.1)) = true := by decide +kernel

private theorem pass2146 : (mixedCheck b2146 || distinguishes numericPairs b2146) = true := by
  rw [show mixedCheck b2146 = true from (numericMixedCheck_eq b2146).symm.trans (by decide +kernel : numericMixedCheck b2146 = true), Bool.true_or]

def b2147 : Bucket := ([1834, 250, 736], [[10, 4, 4, 4, 3, 1, 1, 1, 1, 1], [10, 5, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs2147 : b2147.2.all (fun w => decide (numericShortKey w = b2147.1)) = true := by decide +kernel

private theorem pass2147 : (mixedCheck b2147 || distinguishes numericPairs b2147) = true := by
  rw [show mixedCheck b2147 = true from (numericMixedCheck_eq b2147).symm.trans (by decide +kernel : numericMixedCheck b2147 = true), Bool.true_or]

def b2148 : Bucket := ([1834, 259, 762], [[11, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2148 : b2148.2.all (fun w => decide (numericShortKey w = b2148.1)) = true := by decide +kernel

private theorem pass2148 : (mixedCheck b2148 || distinguishes numericPairs b2148) = true := by
  rw [show mixedCheck b2148 = true from (numericMixedCheck_eq b2148).symm.trans (by decide +kernel : numericMixedCheck b2148 = true), Bool.true_or]

def b2149 : Bucket := ([1835, 232, 627], [[7, 6, 5, 4, 2, 2, 2, 2]])

private theorem hs2149 : b2149.2.all (fun w => decide (numericShortKey w = b2149.1)) = true := by decide +kernel

private theorem pass2149 : (mixedCheck b2149 || distinguishes numericPairs b2149) = true := by
  rw [show mixedCheck b2149 = true from (numericMixedCheck_eq b2149).symm.trans (by decide +kernel : numericMixedCheck b2149 = true), Bool.true_or]

def b2150 : Bucket := ([1835, 241, 673], [[7, 6, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2150 : b2150.2.all (fun w => decide (numericShortKey w = b2150.1)) = true := by decide +kernel

private theorem pass2150 : (mixedCheck b2150 || distinguishes numericPairs b2150) = true := by
  rw [show mixedCheck b2150 = true from (numericMixedCheck_eq b2150).symm.trans (by decide +kernel : numericMixedCheck b2150 = true), Bool.true_or]

def b2151 : Bucket := ([1835, 245, 695], [[7, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2151 : b2151.2.all (fun w => decide (numericShortKey w = b2151.1)) = true := by decide +kernel

private theorem pass2151 : (mixedCheck b2151 || distinguishes numericPairs b2151) = true := by
  rw [show mixedCheck b2151 = true from (numericMixedCheck_eq b2151).symm.trans (by decide +kernel : numericMixedCheck b2151 = true), Bool.true_or]

def b2152 : Bucket := ([1835, 251, 730], [[10, 4, 4, 2, 2, 2, 2, 2, 1, 1], [10, 8, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2152 : b2152.2.all (fun w => decide (numericShortKey w = b2152.1)) = true := by decide +kernel

private theorem pass2152 : (mixedCheck b2152 || distinguishes numericPairs b2152) = true := by
  rw [show mixedCheck b2152 = true from (numericMixedCheck_eq b2152).symm.trans (by decide +kernel : numericMixedCheck b2152 = true), Bool.true_or]

def b2153 : Bucket := ([1835, 257, 741], [[10, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2153 : b2153.2.all (fun w => decide (numericShortKey w = b2153.1)) = true := by decide +kernel

private theorem pass2153 : (mixedCheck b2153 || distinguishes numericPairs b2153) = true := by
  rw [show mixedCheck b2153 = true from (numericMixedCheck_eq b2153).symm.trans (by decide +kernel : numericMixedCheck b2153 = true), Bool.true_or]

def b2154 : Bucket := ([1836, 243, 693], [[8, 7, 5, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs2154 : b2154.2.all (fun w => decide (numericShortKey w = b2154.1)) = true := by decide +kernel

private theorem pass2154 : (mixedCheck b2154 || distinguishes numericPairs b2154) = true := by
  rw [show mixedCheck b2154 = true from (numericMixedCheck_eq b2154).symm.trans (by decide +kernel : numericMixedCheck b2154 = true), Bool.true_or]

def b2155 : Bucket := ([1836, 244, 698], [[7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2155 : b2155.2.all (fun w => decide (numericShortKey w = b2155.1)) = true := by decide +kernel

private theorem pass2155 : (mixedCheck b2155 || distinguishes numericPairs b2155) = true := by
  rw [show mixedCheck b2155 = true from (numericMixedCheck_eq b2155).symm.trans (by decide +kernel : numericMixedCheck b2155 = true), Bool.true_or]

def b2156 : Bucket := ([1838, 231, 634], [[7, 5, 5, 5, 2, 2, 2, 1, 1]])

private theorem hs2156 : b2156.2.all (fun w => decide (numericShortKey w = b2156.1)) = true := by decide +kernel

private theorem pass2156 : (mixedCheck b2156 || distinguishes numericPairs b2156) = true := by
  rw [show mixedCheck b2156 = true from (numericMixedCheck_eq b2156).symm.trans (by decide +kernel : numericMixedCheck b2156 = true), Bool.true_or]

def b2157 : Bucket := ([1838, 244, 698], [[7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2157 : b2157.2.all (fun w => decide (numericShortKey w = b2157.1)) = true := by decide +kernel

private theorem pass2157 : (mixedCheck b2157 || distinguishes numericPairs b2157) = true := by
  rw [show mixedCheck b2157 = true from (numericMixedCheck_eq b2157).symm.trans (by decide +kernel : numericMixedCheck b2157 = true), Bool.true_or]

def b2158 : Bucket := ([1839, 249, 699], [[8, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2158 : b2158.2.all (fun w => decide (numericShortKey w = b2158.1)) = true := by decide +kernel

private theorem pass2158 : (mixedCheck b2158 || distinguishes numericPairs b2158) = true := by
  rw [show mixedCheck b2158 = true from (numericMixedCheck_eq b2158).symm.trans (by decide +kernel : numericMixedCheck b2158 = true), Bool.true_or]

def b2159 : Bucket := ([1839, 252, 708], [[8, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2159 : b2159.2.all (fun w => decide (numericShortKey w = b2159.1)) = true := by decide +kernel

private theorem pass2159 : (mixedCheck b2159 || distinguishes numericPairs b2159) = true := by
  rw [show mixedCheck b2159 = true from (numericMixedCheck_eq b2159).symm.trans (by decide +kernel : numericMixedCheck b2159 = true), Bool.true_or]

def b2160 : Bucket := ([1840, 230, 635], [[7, 6, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs2160 : b2160.2.all (fun w => decide (numericShortKey w = b2160.1)) = true := by decide +kernel

private theorem pass2160 : (mixedCheck b2160 || distinguishes numericPairs b2160) = true := by
  rw [show mixedCheck b2160 = true from (numericMixedCheck_eq b2160).symm.trans (by decide +kernel : numericMixedCheck b2160 = true), Bool.true_or]

def b2161 : Bucket := ([1840, 231, 629], [[7, 7, 6, 3, 3, 2, 1, 1]])

private theorem hs2161 : b2161.2.all (fun w => decide (numericShortKey w = b2161.1)) = true := by decide +kernel

private theorem pass2161 : (mixedCheck b2161 || distinguishes numericPairs b2161) = true := by
  rw [show mixedCheck b2161 = true from (numericMixedCheck_eq b2161).symm.trans (by decide +kernel : numericMixedCheck b2161 = true), Bool.true_or]

def b2162 : Bucket := ([1841, 227, 626], [[7, 5, 4, 4, 4, 3, 1, 1, 1]])

private theorem hs2162 : b2162.2.all (fun w => decide (numericShortKey w = b2162.1)) = true := by decide +kernel

private theorem pass2162 : (mixedCheck b2162 || distinguishes numericPairs b2162) = true := by
  rw [show mixedCheck b2162 = true from (numericMixedCheck_eq b2162).symm.trans (by decide +kernel : numericMixedCheck b2162 = true), Bool.true_or]

def b2163 : Bucket := ([1841, 230, 622], [[7, 6, 6, 4, 2, 2, 2, 1]])

private theorem hs2163 : b2163.2.all (fun w => decide (numericShortKey w = b2163.1)) = true := by decide +kernel

private theorem pass2163 : (mixedCheck b2163 || distinguishes numericPairs b2163) = true := by
  rw [show mixedCheck b2163 = true from (numericMixedCheck_eq b2163).symm.trans (by decide +kernel : numericMixedCheck b2163 = true), Bool.true_or]

def b2164 : Bucket := ([1841, 239, 688], [[8, 4, 4, 4, 3, 3, 1, 1, 1, 1]])

private theorem hs2164 : b2164.2.all (fun w => decide (numericShortKey w = b2164.1)) = true := by decide +kernel

private theorem pass2164 : (mixedCheck b2164 || distinguishes numericPairs b2164) = true := by
  rw [show mixedCheck b2164 = true from (numericMixedCheck_eq b2164).symm.trans (by decide +kernel : numericMixedCheck b2164 = true), Bool.true_or]

def b2165 : Bucket := ([1841, 246, 704], [[8, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2165 : b2165.2.all (fun w => decide (numericShortKey w = b2165.1)) = true := by decide +kernel

private theorem pass2165 : (mixedCheck b2165 || distinguishes numericPairs b2165) = true := by
  rw [show mixedCheck b2165 = true from (numericMixedCheck_eq b2165).symm.trans (by decide +kernel : numericMixedCheck b2165 = true), Bool.true_or]

def b2166 : Bucket := ([1841, 248, 716], [[10, 4, 3, 3, 3, 3, 1, 1, 1, 1], [10, 6, 6, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2166 : b2166.2.all (fun w => decide (numericShortKey w = b2166.1)) = true := by decide +kernel

private theorem pass2166 : (mixedCheck b2166 || distinguishes numericPairs b2166) = true := by
  rw [show mixedCheck b2166 = true from (numericMixedCheck_eq b2166).symm.trans (by decide +kernel : numericMixedCheck b2166 = true), Bool.true_or]

def b2167 : Bucket := ([1841, 253, 736], [[9, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2167 : b2167.2.all (fun w => decide (numericShortKey w = b2167.1)) = true := by decide +kernel

private theorem pass2167 : (mixedCheck b2167 || distinguishes numericPairs b2167) = true := by
  rw [show mixedCheck b2167 = true from (numericMixedCheck_eq b2167).symm.trans (by decide +kernel : numericMixedCheck b2167 = true), Bool.true_or]

def b2168 : Bucket := ([1844, 235, 667], [[8, 4, 4, 4, 3, 3, 2, 1, 1]])

private theorem hs2168 : b2168.2.all (fun w => decide (numericShortKey w = b2168.1)) = true := by decide +kernel

private theorem pass2168 : (mixedCheck b2168 || distinguishes numericPairs b2168) = true := by
  rw [show mixedCheck b2168 = true from (numericMixedCheck_eq b2168).symm.trans (by decide +kernel : numericMixedCheck b2168 = true), Bool.true_or]

def b2169 : Bucket := ([1844, 250, 708], [[9, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2169 : b2169.2.all (fun w => decide (numericShortKey w = b2169.1)) = true := by decide +kernel

private theorem pass2169 : (mixedCheck b2169 || distinguishes numericPairs b2169) = true := by
  rw [show mixedCheck b2169 = true from (numericMixedCheck_eq b2169).symm.trans (by decide +kernel : numericMixedCheck b2169 = true), Bool.true_or]

def b2170 : Bucket := ([1845, 233, 656], [[7, 4, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs2170 : b2170.2.all (fun w => decide (numericShortKey w = b2170.1)) = true := by decide +kernel

private theorem pass2170 : (mixedCheck b2170 || distinguishes numericPairs b2170) = true := by
  rw [show mixedCheck b2170 = true from (numericMixedCheck_eq b2170).symm.trans (by decide +kernel : numericMixedCheck b2170 = true), Bool.true_or]

def b2171 : Bucket := ([1845, 234, 645], [[6, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2171 : b2171.2.all (fun w => decide (numericShortKey w = b2171.1)) = true := by decide +kernel

private theorem pass2171 : (mixedCheck b2171 || distinguishes numericPairs b2171) = true := by
  rw [show mixedCheck b2171 = true from (numericMixedCheck_eq b2171).symm.trans (by decide +kernel : numericMixedCheck b2171 = true), Bool.true_or]

def b2172 : Bucket := ([1845, 252, 737], [[9, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2172 : b2172.2.all (fun w => decide (numericShortKey w = b2172.1)) = true := by decide +kernel

private theorem pass2172 : (mixedCheck b2172 || distinguishes numericPairs b2172) = true := by
  rw [show mixedCheck b2172 = true from (numericMixedCheck_eq b2172).symm.trans (by decide +kernel : numericMixedCheck b2172 = true), Bool.true_or]

def b2173 : Bucket := ([1846, 246, 700], [[9, 8, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2173 : b2173.2.all (fun w => decide (numericShortKey w = b2173.1)) = true := by decide +kernel

private theorem pass2173 : (mixedCheck b2173 || distinguishes numericPairs b2173) = true := by
  rw [show mixedCheck b2173 = true from (numericMixedCheck_eq b2173).symm.trans (by decide +kernel : numericMixedCheck b2173 = true), Bool.true_or]

def b2174 : Bucket := ([1847, 235, 658], [[7, 5, 3, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2174 : b2174.2.all (fun w => decide (numericShortKey w = b2174.1)) = true := by decide +kernel

private theorem pass2174 : (mixedCheck b2174 || distinguishes numericPairs b2174) = true := by
  rw [show mixedCheck b2174 = true from (numericMixedCheck_eq b2174).symm.trans (by decide +kernel : numericMixedCheck b2174 = true), Bool.true_or]

def b2175 : Bucket := ([1848, 246, 697], [[7, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2175 : b2175.2.all (fun w => decide (numericShortKey w = b2175.1)) = true := by decide +kernel

private theorem pass2175 : (mixedCheck b2175 || distinguishes numericPairs b2175) = true := by
  rw [show mixedCheck b2175 = true from (numericMixedCheck_eq b2175).symm.trans (by decide +kernel : numericMixedCheck b2175 = true), Bool.true_or]

def chunk33 : List Bucket := [b2112, b2113, b2114, b2115, b2116, b2117, b2118, b2119, b2120, b2121, b2122, b2123, b2124, b2125, b2126, b2127, b2128, b2129, b2130, b2131, b2132, b2133, b2134, b2135, b2136, b2137, b2138, b2139, b2140, b2141, b2142, b2143, b2144, b2145, b2146, b2147, b2148, b2149, b2150, b2151, b2152, b2153, b2154, b2155, b2156, b2157, b2158, b2159, b2160, b2161, b2162, b2163, b2164, b2165, b2166, b2167, b2168, b2169, b2170, b2171, b2172, b2173, b2174, b2175]

theorem chunk33_checks : chunk33.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk33, List.all_cons, List.all_nil, Bool.true_and, pass2112, pass2113, pass2114, pass2115, pass2116, pass2117, pass2118, pass2119, pass2120, pass2121, pass2122, pass2123, pass2124, pass2125, pass2126, pass2127, pass2128, pass2129, pass2130, pass2131, pass2132, pass2133, pass2134, pass2135, pass2136, pass2137, pass2138, pass2139, pass2140, pass2141, pass2142, pass2143, pass2144, pass2145, pass2146, pass2147, pass2148, pass2149, pass2150, pass2151, pass2152, pass2153, pass2154, pass2155, pass2156, pass2157, pass2158, pass2159, pass2160, pass2161, pass2162, pass2163, pass2164, pass2165, pass2166, pass2167, pass2168, pass2169, pass2170, pass2171, pass2172, pass2173, pass2174, pass2175]

theorem chunk33_keys : chunk33.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk33, List.all_cons, List.all_nil, Bool.true_and, hs2112, hs2113, hs2114, hs2115, hs2116, hs2117, hs2118, hs2119, hs2120, hs2121, hs2122, hs2123, hs2124, hs2125, hs2126, hs2127, hs2128, hs2129, hs2130, hs2131, hs2132, hs2133, hs2134, hs2135, hs2136, hs2137, hs2138, hs2139, hs2140, hs2141, hs2142, hs2143, hs2144, hs2145, hs2146, hs2147, hs2148, hs2149, hs2150, hs2151, hs2152, hs2153, hs2154, hs2155, hs2156, hs2157, hs2158, hs2159, hs2160, hs2161, hs2162, hs2163, hs2164, hs2165, hs2166, hs2167, hs2168, hs2169, hs2170, hs2171, hs2172, hs2173, hs2174, hs2175]

end AllDiagrams.NumericCompact30
