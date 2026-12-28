import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2176 : Bucket := ([1849, 232, 643], [[8, 5, 5, 5, 2, 2, 2, 1], [8, 7, 4, 4, 4, 1, 1, 1]])

private theorem hs2176 : b2176.2.all (fun w => decide (numericShortKey w = b2176.1)) = true := by decide +kernel

private theorem pass2176 : (mixedCheck b2176 || distinguishes numericPairs b2176) = true := by
  rw [show mixedCheck b2176 = true from (numericMixedCheck_eq b2176).symm.trans (by decide +kernel : numericMixedCheck b2176 = true), Bool.true_or]

def b2177 : Bucket := ([1849, 237, 672], [[8, 4, 4, 4, 3, 2, 2, 2, 1]])

private theorem hs2177 : b2177.2.all (fun w => decide (numericShortKey w = b2177.1)) = true := by decide +kernel

private theorem pass2177 : (mixedCheck b2177 || distinguishes numericPairs b2177) = true := by
  rw [show mixedCheck b2177 = true from (numericMixedCheck_eq b2177).symm.trans (by decide +kernel : numericMixedCheck b2177 = true), Bool.true_or]

def b2178 : Bucket := ([1850, 241, 689], [[8, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2178 : b2178.2.all (fun w => decide (numericShortKey w = b2178.1)) = true := by decide +kernel

private theorem pass2178 : (mixedCheck b2178 || distinguishes numericPairs b2178) = true := by
  rw [show mixedCheck b2178 = true from (numericMixedCheck_eq b2178).symm.trans (by decide +kernel : numericMixedCheck b2178 = true), Bool.true_or]

def b2179 : Bucket := ([1850, 243, 677], [[6, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2179 : b2179.2.all (fun w => decide (numericShortKey w = b2179.1)) = true := by decide +kernel

private theorem pass2179 : (mixedCheck b2179 || distinguishes numericPairs b2179) = true := by
  rw [show mixedCheck b2179 = true from (numericMixedCheck_eq b2179).symm.trans (by decide +kernel : numericMixedCheck b2179 = true), Bool.true_or]

def b2180 : Bucket := ([1850, 247, 718], [[9, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2180 : b2180.2.all (fun w => decide (numericShortKey w = b2180.1)) = true := by decide +kernel

private theorem pass2180 : (mixedCheck b2180 || distinguishes numericPairs b2180) = true := by
  rw [show mixedCheck b2180 = true from (numericMixedCheck_eq b2180).symm.trans (by decide +kernel : numericMixedCheck b2180 = true), Bool.true_or]

def b2181 : Bucket := ([1851, 250, 734], [[8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2181 : b2181.2.all (fun w => decide (numericShortKey w = b2181.1)) = true := by decide +kernel

private theorem pass2181 : (mixedCheck b2181 || distinguishes numericPairs b2181) = true := by
  rw [show mixedCheck b2181 = true from (numericMixedCheck_eq b2181).symm.trans (by decide +kernel : numericMixedCheck b2181 = true), Bool.true_or]

def b2182 : Bucket := ([1855, 237, 657], [[6, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2182 : b2182.2.all (fun w => decide (numericShortKey w = b2182.1)) = true := by decide +kernel

private theorem pass2182 : (mixedCheck b2182 || distinguishes numericPairs b2182) = true := by
  rw [show mixedCheck b2182 = true from (numericMixedCheck_eq b2182).symm.trans (by decide +kernel : numericMixedCheck b2182 = true), Bool.true_or]

def b2183 : Bucket := ([1855, 240, 667], [[8, 6, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs2183 : b2183.2.all (fun w => decide (numericShortKey w = b2183.1)) = true := by decide +kernel

private theorem pass2183 : (mixedCheck b2183 || distinguishes numericPairs b2183) = true := by
  rw [show mixedCheck b2183 = true from (numericMixedCheck_eq b2183).symm.trans (by decide +kernel : numericMixedCheck b2183 = true), Bool.true_or]

def b2184 : Bucket := ([1855, 242, 692], [[7, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2184 : b2184.2.all (fun w => decide (numericShortKey w = b2184.1)) = true := by decide +kernel

private theorem pass2184 : (mixedCheck b2184 || distinguishes numericPairs b2184) = true := by
  rw [show mixedCheck b2184 = true from (numericMixedCheck_eq b2184).symm.trans (by decide +kernel : numericMixedCheck b2184 = true), Bool.true_or]

def b2185 : Bucket := ([1856, 242, 696], [[7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2185 : b2185.2.all (fun w => decide (numericShortKey w = b2185.1)) = true := by decide +kernel

private theorem pass2185 : (mixedCheck b2185 || distinguishes numericPairs b2185) = true := by
  rw [show mixedCheck b2185 = true from (numericMixedCheck_eq b2185).symm.trans (by decide +kernel : numericMixedCheck b2185 = true), Bool.true_or]

def b2186 : Bucket := ([1857, 237, 655], [[6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2186 : b2186.2.all (fun w => decide (numericShortKey w = b2186.1)) = true := by decide +kernel

private theorem pass2186 : (mixedCheck b2186 || distinguishes numericPairs b2186) = true := by
  rw [show mixedCheck b2186 = true from (numericMixedCheck_eq b2186).symm.trans (by decide +kernel : numericMixedCheck b2186 = true), Bool.true_or]

def b2187 : Bucket := ([1857, 239, 664], [[7, 7, 6, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2187 : b2187.2.all (fun w => decide (numericShortKey w = b2187.1)) = true := by decide +kernel

private theorem pass2187 : (mixedCheck b2187 || distinguishes numericPairs b2187) = true := by
  rw [show mixedCheck b2187 = true from (numericMixedCheck_eq b2187).symm.trans (by decide +kernel : numericMixedCheck b2187 = true), Bool.true_or]

def b2188 : Bucket := ([1857, 252, 714], [[8, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2188 : b2188.2.all (fun w => decide (numericShortKey w = b2188.1)) = true := by decide +kernel

private theorem pass2188 : (mixedCheck b2188 || distinguishes numericPairs b2188) = true := by
  rw [show mixedCheck b2188 = true from (numericMixedCheck_eq b2188).symm.trans (by decide +kernel : numericMixedCheck b2188 = true), Bool.true_or]

def b2189 : Bucket := ([1858, 242, 691], [[7, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2189 : b2189.2.all (fun w => decide (numericShortKey w = b2189.1)) = true := by decide +kernel

private theorem pass2189 : (mixedCheck b2189 || distinguishes numericPairs b2189) = true := by
  rw [show mixedCheck b2189 = true from (numericMixedCheck_eq b2189).symm.trans (by decide +kernel : numericMixedCheck b2189 = true), Bool.true_or]

def b2190 : Bucket := ([1859, 229, 627], [[8, 5, 4, 3, 3, 3, 3, 1], [8, 7, 7, 3, 2, 1, 1, 1]])

private theorem hs2190 : b2190.2.all (fun w => decide (numericShortKey w = b2190.1)) = true := by decide +kernel

private theorem pass2190 : (mixedCheck b2190 || distinguishes numericPairs b2190) = true := by
  rw [show mixedCheck b2190 = true from (numericMixedCheck_eq b2190).symm.trans (by decide +kernel : numericMixedCheck b2190 = true), Bool.true_or]

def b2191 : Bucket := ([1859, 251, 716], [[8, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2191 : b2191.2.all (fun w => decide (numericShortKey w = b2191.1)) = true := by decide +kernel

private theorem pass2191 : (mixedCheck b2191 || distinguishes numericPairs b2191) = true := by
  rw [show mixedCheck b2191 = true from (numericMixedCheck_eq b2191).symm.trans (by decide +kernel : numericMixedCheck b2191 = true), Bool.true_or]

def b2192 : Bucket := ([1860, 232, 642], [[7, 6, 6, 4, 3, 1, 1, 1, 1]])

private theorem hs2192 : b2192.2.all (fun w => decide (numericShortKey w = b2192.1)) = true := by decide +kernel

private theorem pass2192 : (mixedCheck b2192 || distinguishes numericPairs b2192) = true := by
  rw [show mixedCheck b2192 = true from (numericMixedCheck_eq b2192).symm.trans (by decide +kernel : numericMixedCheck b2192 = true), Bool.true_or]

def b2193 : Bucket := ([1860, 246, 702], [[7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2193 : b2193.2.all (fun w => decide (numericShortKey w = b2193.1)) = true := by decide +kernel

private theorem pass2193 : (mixedCheck b2193 || distinguishes numericPairs b2193) = true := by
  rw [show mixedCheck b2193 = true from (numericMixedCheck_eq b2193).symm.trans (by decide +kernel : numericMixedCheck b2193 = true), Bool.true_or]

def b2194 : Bucket := ([1860, 249, 705], [[8, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2194 : b2194.2.all (fun w => decide (numericShortKey w = b2194.1)) = true := by decide +kernel

private theorem pass2194 : (mixedCheck b2194 || distinguishes numericPairs b2194) = true := by
  rw [show mixedCheck b2194 = true from (numericMixedCheck_eq b2194).symm.trans (by decide +kernel : numericMixedCheck b2194 = true), Bool.true_or]

def b2195 : Bucket := ([1860, 252, 720], [[8, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2195 : b2195.2.all (fun w => decide (numericShortKey w = b2195.1)) = true := by decide +kernel

private theorem pass2195 : (mixedCheck b2195 || distinguishes numericPairs b2195) = true := by
  rw [show mixedCheck b2195 = true from (numericMixedCheck_eq b2195).symm.trans (by decide +kernel : numericMixedCheck b2195 = true), Bool.true_or]

def b2196 : Bucket := ([1861, 235, 664], [[7, 4, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs2196 : b2196.2.all (fun w => decide (numericShortKey w = b2196.1)) = true := by decide +kernel

private theorem pass2196 : (mixedCheck b2196 || distinguishes numericPairs b2196) = true := by
  rw [show mixedCheck b2196 = true from (numericMixedCheck_eq b2196).symm.trans (by decide +kernel : numericMixedCheck b2196 = true), Bool.true_or]

def b2197 : Bucket := ([1861, 256, 737], [[10, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2197 : b2197.2.all (fun w => decide (numericShortKey w = b2197.1)) = true := by decide +kernel

private theorem pass2197 : (mixedCheck b2197 || distinguishes numericPairs b2197) = true := by
  rw [show mixedCheck b2197 = true from (numericMixedCheck_eq b2197).symm.trans (by decide +kernel : numericMixedCheck b2197 = true), Bool.true_or]

def b2198 : Bucket := ([1862, 234, 650], [[6, 6, 4, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2198 : b2198.2.all (fun w => decide (numericShortKey w = b2198.1)) = true := by decide +kernel

private theorem pass2198 : (mixedCheck b2198 || distinguishes numericPairs b2198) = true := by
  rw [show mixedCheck b2198 = true from (numericMixedCheck_eq b2198).symm.trans (by decide +kernel : numericMixedCheck b2198 = true), Bool.true_or]

def b2199 : Bucket := ([1862, 248, 709], [[7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2199 : b2199.2.all (fun w => decide (numericShortKey w = b2199.1)) = true := by decide +kernel

private theorem pass2199 : (mixedCheck b2199 || distinguishes numericPairs b2199) = true := by
  rw [show mixedCheck b2199 = true from (numericMixedCheck_eq b2199).symm.trans (by decide +kernel : numericMixedCheck b2199 = true), Bool.true_or]

def b2200 : Bucket := ([1863, 228, 631], [[8, 5, 4, 4, 4, 3, 1, 1], [8, 6, 6, 5, 2, 1, 1, 1]])

private theorem hs2200 : b2200.2.all (fun w => decide (numericShortKey w = b2200.1)) = true := by decide +kernel

private theorem pass2200 : (mixedCheck b2200 || distinguishes numericPairs b2200) = true := by
  rw [show mixedCheck b2200 = true from (numericMixedCheck_eq b2200).symm.trans (by decide +kernel : numericMixedCheck b2200 = true), Bool.true_or]

def b2201 : Bucket := ([1863, 243, 675], [[6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2201 : b2201.2.all (fun w => decide (numericShortKey w = b2201.1)) = true := by decide +kernel

private theorem pass2201 : (mixedCheck b2201 || distinguishes numericPairs b2201) = true := by
  rw [show mixedCheck b2201 = true from (numericMixedCheck_eq b2201).symm.trans (by decide +kernel : numericMixedCheck b2201 = true), Bool.true_or]

def b2202 : Bucket := ([1863, 243, 693], [[8, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2202 : b2202.2.all (fun w => decide (numericShortKey w = b2202.1)) = true := by decide +kernel

private theorem pass2202 : (mixedCheck b2202 || distinguishes numericPairs b2202) = true := by
  rw [show mixedCheck b2202 = true from (numericMixedCheck_eq b2202).symm.trans (by decide +kernel : numericMixedCheck b2202 = true), Bool.true_or]

def b2203 : Bucket := ([1865, 231, 633], [[6, 6, 5, 4, 3, 2, 2, 1, 1]])

private theorem hs2203 : b2203.2.all (fun w => decide (numericShortKey w = b2203.1)) = true := by decide +kernel

private theorem pass2203 : (mixedCheck b2203 || distinguishes numericPairs b2203) = true := by
  rw [show mixedCheck b2203 = true from (numericMixedCheck_eq b2203).symm.trans (by decide +kernel : numericMixedCheck b2203 = true), Bool.true_or]

def b2204 : Bucket := ([1865, 233, 640], [[6, 5, 5, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2204 : b2204.2.all (fun w => decide (numericShortKey w = b2204.1)) = true := by decide +kernel

private theorem pass2204 : (mixedCheck b2204 || distinguishes numericPairs b2204) = true := by
  rw [show mixedCheck b2204 = true from (numericMixedCheck_eq b2204).symm.trans (by decide +kernel : numericMixedCheck b2204 = true), Bool.true_or]

def b2205 : Bucket := ([1865, 240, 683], [[8, 4, 4, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs2205 : b2205.2.all (fun w => decide (numericShortKey w = b2205.1)) = true := by decide +kernel

private theorem pass2205 : (mixedCheck b2205 || distinguishes numericPairs b2205) = true := by
  rw [show mixedCheck b2205 = true from (numericMixedCheck_eq b2205).symm.trans (by decide +kernel : numericMixedCheck b2205 = true), Bool.true_or]

def b2206 : Bucket := ([1865, 242, 692], [[7, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2206 : b2206.2.all (fun w => decide (numericShortKey w = b2206.1)) = true := by decide +kernel

private theorem pass2206 : (mixedCheck b2206 || distinguishes numericPairs b2206) = true := by
  rw [show mixedCheck b2206 = true from (numericMixedCheck_eq b2206).symm.trans (by decide +kernel : numericMixedCheck b2206 = true), Bool.true_or]

def b2207 : Bucket := ([1865, 245, 695], [[9, 5, 3, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs2207 : b2207.2.all (fun w => decide (numericShortKey w = b2207.1)) = true := by decide +kernel

private theorem pass2207 : (mixedCheck b2207 || distinguishes numericPairs b2207) = true := by
  rw [show mixedCheck b2207 = true from (numericMixedCheck_eq b2207).symm.trans (by decide +kernel : numericMixedCheck b2207 = true), Bool.true_or]

def b2208 : Bucket := ([1869, 234, 663], [[8, 5, 5, 5, 3, 1, 1, 1, 1]])

private theorem hs2208 : b2208.2.all (fun w => decide (numericShortKey w = b2208.1)) = true := by decide +kernel

private theorem pass2208 : (mixedCheck b2208 || distinguishes numericPairs b2208) = true := by
  rw [show mixedCheck b2208 = true from (numericMixedCheck_eq b2208).symm.trans (by decide +kernel : numericMixedCheck b2208 = true), Bool.true_or]

def b2209 : Bucket := ([1869, 236, 657], [[6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2209 : b2209.2.all (fun w => decide (numericShortKey w = b2209.1)) = true := by decide +kernel

private theorem pass2209 : (mixedCheck b2209 || distinguishes numericPairs b2209) = true := by
  rw [show mixedCheck b2209 = true from (numericMixedCheck_eq b2209).symm.trans (by decide +kernel : numericMixedCheck b2209 = true), Bool.true_or]

def b2210 : Bucket := ([1869, 245, 687], [[6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2210 : b2210.2.all (fun w => decide (numericShortKey w = b2210.1)) = true := by decide +kernel

private theorem pass2210 : (mixedCheck b2210 || distinguishes numericPairs b2210) = true := by
  rw [show mixedCheck b2210 = true from (numericMixedCheck_eq b2210).symm.trans (by decide +kernel : numericMixedCheck b2210 = true), Bool.true_or]

def b2211 : Bucket := ([1869, 251, 718], [[8, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2211 : b2211.2.all (fun w => decide (numericShortKey w = b2211.1)) = true := by decide +kernel

private theorem pass2211 : (mixedCheck b2211 || distinguishes numericPairs b2211) = true := by
  rw [show mixedCheck b2211 = true from (numericMixedCheck_eq b2211).symm.trans (by decide +kernel : numericMixedCheck b2211 = true), Bool.true_or]

def b2212 : Bucket := ([1870, 234, 664], [[8, 5, 5, 4, 4, 1, 1, 1, 1]])

private theorem hs2212 : b2212.2.all (fun w => decide (numericShortKey w = b2212.1)) = true := by decide +kernel

private theorem pass2212 : (mixedCheck b2212 || distinguishes numericPairs b2212) = true := by
  rw [show mixedCheck b2212 = true from (numericMixedCheck_eq b2212).symm.trans (by decide +kernel : numericMixedCheck b2212 = true), Bool.true_or]

def b2213 : Bucket := ([1870, 235, 652], [[7, 6, 5, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs2213 : b2213.2.all (fun w => decide (numericShortKey w = b2213.1)) = true := by decide +kernel

private theorem pass2213 : (mixedCheck b2213 || distinguishes numericPairs b2213) = true := by
  rw [show mixedCheck b2213 = true from (numericMixedCheck_eq b2213).symm.trans (by decide +kernel : numericMixedCheck b2213 = true), Bool.true_or]

def b2214 : Bucket := ([1870, 250, 730], [[9, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2214 : b2214.2.all (fun w => decide (numericShortKey w = b2214.1)) = true := by decide +kernel

private theorem pass2214 : (mixedCheck b2214 || distinguishes numericPairs b2214) = true := by
  rw [show mixedCheck b2214 = true from (numericMixedCheck_eq b2214).symm.trans (by decide +kernel : numericMixedCheck b2214 = true), Bool.true_or]

def b2215 : Bucket := ([1870, 250, 736], [[9, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2215 : b2215.2.all (fun w => decide (numericShortKey w = b2215.1)) = true := by decide +kernel

private theorem pass2215 : (mixedCheck b2215 || distinguishes numericPairs b2215) = true := by
  rw [show mixedCheck b2215 = true from (numericMixedCheck_eq b2215).symm.trans (by decide +kernel : numericMixedCheck b2215 = true), Bool.true_or]

def b2216 : Bucket := ([1871, 238, 665], [[7, 6, 6, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2216 : b2216.2.all (fun w => decide (numericShortKey w = b2216.1)) = true := by decide +kernel

private theorem pass2216 : (mixedCheck b2216 || distinguishes numericPairs b2216) = true := by
  rw [show mixedCheck b2216 = true from (numericMixedCheck_eq b2216).symm.trans (by decide +kernel : numericMixedCheck b2216 = true), Bool.true_or]

def b2217 : Bucket := ([1871, 240, 668], [[6, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2217 : b2217.2.all (fun w => decide (numericShortKey w = b2217.1)) = true := by decide +kernel

private theorem pass2217 : (mixedCheck b2217 || distinguishes numericPairs b2217) = true := by
  rw [show mixedCheck b2217 = true from (numericMixedCheck_eq b2217).symm.trans (by decide +kernel : numericMixedCheck b2217 = true), Bool.true_or]

def b2218 : Bucket := ([1872, 252, 732], [[10, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2218 : b2218.2.all (fun w => decide (numericShortKey w = b2218.1)) = true := by decide +kernel

private theorem pass2218 : (mixedCheck b2218 || distinguishes numericPairs b2218) = true := by
  rw [show mixedCheck b2218 = true from (numericMixedCheck_eq b2218).symm.trans (by decide +kernel : numericMixedCheck b2218 = true), Bool.true_or]

def b2219 : Bucket := ([1874, 228, 624], [[7, 6, 4, 4, 4, 2, 2, 1]])

private theorem hs2219 : b2219.2.all (fun w => decide (numericShortKey w = b2219.1)) = true := by decide +kernel

private theorem pass2219 : (mixedCheck b2219 || distinguishes numericPairs b2219) = true := by
  rw [show mixedCheck b2219 = true from (numericMixedCheck_eq b2219).symm.trans (by decide +kernel : numericMixedCheck b2219 = true), Bool.true_or]

def b2220 : Bucket := ([1874, 240, 676], [[6, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2220 : b2220.2.all (fun w => decide (numericShortKey w = b2220.1)) = true := by decide +kernel

private theorem pass2220 : (mixedCheck b2220 || distinguishes numericPairs b2220) = true := by
  rw [show mixedCheck b2220 = true from (numericMixedCheck_eq b2220).symm.trans (by decide +kernel : numericMixedCheck b2220 = true), Bool.true_or]

def b2221 : Bucket := ([1874, 243, 700], [[7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2221 : b2221.2.all (fun w => decide (numericShortKey w = b2221.1)) = true := by decide +kernel

private theorem pass2221 : (mixedCheck b2221 || distinguishes numericPairs b2221) = true := by
  rw [show mixedCheck b2221 = true from (numericMixedCheck_eq b2221).symm.trans (by decide +kernel : numericMixedCheck b2221 = true), Bool.true_or]

def b2222 : Bucket := ([1874, 257, 753], [[10, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2222 : b2222.2.all (fun w => decide (numericShortKey w = b2222.1)) = true := by decide +kernel

private theorem pass2222 : (mixedCheck b2222 || distinguishes numericPairs b2222) = true := by
  rw [show mixedCheck b2222 = true from (numericMixedCheck_eq b2222).symm.trans (by decide +kernel : numericMixedCheck b2222 = true), Bool.true_or]

def b2223 : Bucket := ([1875, 246, 693], [[8, 7, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2223 : b2223.2.all (fun w => decide (numericShortKey w = b2223.1)) = true := by decide +kernel

private theorem pass2223 : (mixedCheck b2223 || distinguishes numericPairs b2223) = true := by
  rw [show mixedCheck b2223 = true from (numericMixedCheck_eq b2223).symm.trans (by decide +kernel : numericMixedCheck b2223 = true), Bool.true_or]

def b2224 : Bucket := ([1875, 254, 751], [[10, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2224 : b2224.2.all (fun w => decide (numericShortKey w = b2224.1)) = true := by decide +kernel

private theorem pass2224 : (mixedCheck b2224 || distinguishes numericPairs b2224) = true := by
  rw [show mixedCheck b2224 = true from (numericMixedCheck_eq b2224).symm.trans (by decide +kernel : numericMixedCheck b2224 = true), Bool.true_or]

def b2225 : Bucket := ([1875, 255, 743], [[9, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2225 : b2225.2.all (fun w => decide (numericShortKey w = b2225.1)) = true := by decide +kernel

private theorem pass2225 : (mixedCheck b2225 || distinguishes numericPairs b2225) = true := by
  rw [show mixedCheck b2225 = true from (numericMixedCheck_eq b2225).symm.trans (by decide +kernel : numericMixedCheck b2225 = true), Bool.true_or]

def b2226 : Bucket := ([1878, 246, 703], [[7, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2226 : b2226.2.all (fun w => decide (numericShortKey w = b2226.1)) = true := by decide +kernel

private theorem pass2226 : (mixedCheck b2226 || distinguishes numericPairs b2226) = true := by
  rw [show mixedCheck b2226 = true from (numericMixedCheck_eq b2226).symm.trans (by decide +kernel : numericMixedCheck b2226 = true), Bool.true_or]

def b2227 : Bucket := ([1879, 227, 620], [[7, 5, 5, 4, 3, 3, 2, 1]])

private theorem hs2227 : b2227.2.all (fun w => decide (numericShortKey w = b2227.1)) = true := by decide +kernel

private theorem pass2227 : (mixedCheck b2227 || distinguishes numericPairs b2227) = true := by
  rw [show mixedCheck b2227 = true from (numericMixedCheck_eq b2227).symm.trans (by decide +kernel : numericMixedCheck b2227 = true), Bool.true_or]

def b2228 : Bucket := ([1879, 240, 691], [[7, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2228 : b2228.2.all (fun w => decide (numericShortKey w = b2228.1)) = true := by decide +kernel

private theorem pass2228 : (mixedCheck b2228 || distinguishes numericPairs b2228) = true := by
  rw [show mixedCheck b2228 = true from (numericMixedCheck_eq b2228).symm.trans (by decide +kernel : numericMixedCheck b2228 = true), Bool.true_or]

def b2229 : Bucket := ([1879, 243, 685], [[8, 8, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs2229 : b2229.2.all (fun w => decide (numericShortKey w = b2229.1)) = true := by decide +kernel

private theorem pass2229 : (mixedCheck b2229 || distinguishes numericPairs b2229) = true := by
  rw [show mixedCheck b2229 = true from (numericMixedCheck_eq b2229).symm.trans (by decide +kernel : numericMixedCheck b2229 = true), Bool.true_or]

def b2230 : Bucket := ([1880, 243, 700], [[7, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2230 : b2230.2.all (fun w => decide (numericShortKey w = b2230.1)) = true := by decide +kernel

private theorem pass2230 : (mixedCheck b2230 || distinguishes numericPairs b2230) = true := by
  rw [show mixedCheck b2230 = true from (numericMixedCheck_eq b2230).symm.trans (by decide +kernel : numericMixedCheck b2230 = true), Bool.true_or]

def b2231 : Bucket := ([1880, 249, 709], [[7, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2231 : b2231.2.all (fun w => decide (numericShortKey w = b2231.1)) = true := by decide +kernel

private theorem pass2231 : (mixedCheck b2231 || distinguishes numericPairs b2231) = true := by
  rw [show mixedCheck b2231 = true from (numericMixedCheck_eq b2231).symm.trans (by decide +kernel : numericMixedCheck b2231 = true), Bool.true_or]

def b2232 : Bucket := ([1881, 230, 635], [[6, 5, 4, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs2232 : b2232.2.all (fun w => decide (numericShortKey w = b2232.1)) = true := by decide +kernel

private theorem pass2232 : (mixedCheck b2232 || distinguishes numericPairs b2232) = true := by
  rw [show mixedCheck b2232 = true from (numericMixedCheck_eq b2232).symm.trans (by decide +kernel : numericMixedCheck b2232 = true), Bool.true_or]

def b2233 : Bucket := ([1883, 235, 666], [[7, 5, 3, 3, 3, 3, 2, 2, 1, 1]])

private theorem hs2233 : b2233.2.all (fun w => decide (numericShortKey w = b2233.1)) = true := by decide +kernel

private theorem pass2233 : (mixedCheck b2233 || distinguishes numericPairs b2233) = true := by
  rw [show mixedCheck b2233 = true from (numericMixedCheck_eq b2233).symm.trans (by decide +kernel : numericMixedCheck b2233 = true), Bool.true_or]

def b2234 : Bucket := ([1883, 240, 674], [[6, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2234 : b2234.2.all (fun w => decide (numericShortKey w = b2234.1)) = true := by decide +kernel

private theorem pass2234 : (mixedCheck b2234 || distinguishes numericPairs b2234) = true := by
  rw [show mixedCheck b2234 = true from (numericMixedCheck_eq b2234).symm.trans (by decide +kernel : numericMixedCheck b2234 = true), Bool.true_or]

def b2235 : Bucket := ([1883, 241, 683], [[8, 7, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs2235 : b2235.2.all (fun w => decide (numericShortKey w = b2235.1)) = true := by decide +kernel

private theorem pass2235 : (mixedCheck b2235 || distinguishes numericPairs b2235) = true := by
  rw [show mixedCheck b2235 = true from (numericMixedCheck_eq b2235).symm.trans (by decide +kernel : numericMixedCheck b2235 = true), Bool.true_or]

def b2236 : Bucket := ([1883, 246, 706], [[7, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2236 : b2236.2.all (fun w => decide (numericShortKey w = b2236.1)) = true := by decide +kernel

private theorem pass2236 : (mixedCheck b2236 || distinguishes numericPairs b2236) = true := by
  rw [show mixedCheck b2236 = true from (numericMixedCheck_eq b2236).symm.trans (by decide +kernel : numericMixedCheck b2236 = true), Bool.true_or]

def b2237 : Bucket := ([1883, 250, 717], [[8, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2237 : b2237.2.all (fun w => decide (numericShortKey w = b2237.1)) = true := by decide +kernel

private theorem pass2237 : (mixedCheck b2237 || distinguishes numericPairs b2237) = true := by
  rw [show mixedCheck b2237 = true from (numericMixedCheck_eq b2237).symm.trans (by decide +kernel : numericMixedCheck b2237 = true), Bool.true_or]

def b2238 : Bucket := ([1883, 253, 729], [[9, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2238 : b2238.2.all (fun w => decide (numericShortKey w = b2238.1)) = true := by decide +kernel

private theorem pass2238 : (mixedCheck b2238 || distinguishes numericPairs b2238) = true := by
  rw [show mixedCheck b2238 = true from (numericMixedCheck_eq b2238).symm.trans (by decide +kernel : numericMixedCheck b2238 = true), Bool.true_or]

def b2239 : Bucket := ([1884, 236, 658], [[8, 5, 5, 4, 2, 2, 2, 2], [8, 8, 4, 4, 3, 1, 1, 1]])

private theorem hs2239 : b2239.2.all (fun w => decide (numericShortKey w = b2239.1)) = true := by decide +kernel

private theorem pass2239 : (mixedCheck b2239 || distinguishes numericPairs b2239) = true := by
  rw [show mixedCheck b2239 = true from (numericMixedCheck_eq b2239).symm.trans (by decide +kernel : numericMixedCheck b2239 = true), Bool.true_or]

def chunk34 : List Bucket := [b2176, b2177, b2178, b2179, b2180, b2181, b2182, b2183, b2184, b2185, b2186, b2187, b2188, b2189, b2190, b2191, b2192, b2193, b2194, b2195, b2196, b2197, b2198, b2199, b2200, b2201, b2202, b2203, b2204, b2205, b2206, b2207, b2208, b2209, b2210, b2211, b2212, b2213, b2214, b2215, b2216, b2217, b2218, b2219, b2220, b2221, b2222, b2223, b2224, b2225, b2226, b2227, b2228, b2229, b2230, b2231, b2232, b2233, b2234, b2235, b2236, b2237, b2238, b2239]

theorem chunk34_checks : chunk34.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk34, List.all_cons, List.all_nil, Bool.true_and, pass2176, pass2177, pass2178, pass2179, pass2180, pass2181, pass2182, pass2183, pass2184, pass2185, pass2186, pass2187, pass2188, pass2189, pass2190, pass2191, pass2192, pass2193, pass2194, pass2195, pass2196, pass2197, pass2198, pass2199, pass2200, pass2201, pass2202, pass2203, pass2204, pass2205, pass2206, pass2207, pass2208, pass2209, pass2210, pass2211, pass2212, pass2213, pass2214, pass2215, pass2216, pass2217, pass2218, pass2219, pass2220, pass2221, pass2222, pass2223, pass2224, pass2225, pass2226, pass2227, pass2228, pass2229, pass2230, pass2231, pass2232, pass2233, pass2234, pass2235, pass2236, pass2237, pass2238, pass2239]

theorem chunk34_keys : chunk34.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk34, List.all_cons, List.all_nil, Bool.true_and, hs2176, hs2177, hs2178, hs2179, hs2180, hs2181, hs2182, hs2183, hs2184, hs2185, hs2186, hs2187, hs2188, hs2189, hs2190, hs2191, hs2192, hs2193, hs2194, hs2195, hs2196, hs2197, hs2198, hs2199, hs2200, hs2201, hs2202, hs2203, hs2204, hs2205, hs2206, hs2207, hs2208, hs2209, hs2210, hs2211, hs2212, hs2213, hs2214, hs2215, hs2216, hs2217, hs2218, hs2219, hs2220, hs2221, hs2222, hs2223, hs2224, hs2225, hs2226, hs2227, hs2228, hs2229, hs2230, hs2231, hs2232, hs2233, hs2234, hs2235, hs2236, hs2237, hs2238, hs2239]

end AllDiagrams.NumericCompact30
