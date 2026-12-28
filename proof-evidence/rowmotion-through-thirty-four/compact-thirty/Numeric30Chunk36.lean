import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b2304 : Bucket := ([1919, 237, 665], [[6, 6, 5, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs2304 : b2304.2.all (fun w => decide (numericShortKey w = b2304.1)) = true := by decide +kernel

private theorem pass2304 : (mixedCheck b2304 || distinguishes numericPairs b2304) = true := by
  rw [show mixedCheck b2304 = true from (numericMixedCheck_eq b2304).symm.trans (by decide +kernel : numericMixedCheck b2304 = true), Bool.true_or]

def b2305 : Bucket := ([1920, 236, 666], [[7, 7, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs2305 : b2305.2.all (fun w => decide (numericShortKey w = b2305.1)) = true := by decide +kernel

private theorem pass2305 : (mixedCheck b2305 || distinguishes numericPairs b2305) = true := by
  rw [show mixedCheck b2305 = true from (numericMixedCheck_eq b2305).symm.trans (by decide +kernel : numericMixedCheck b2305 = true), Bool.true_or]

def b2306 : Bucket := ([1920, 239, 670], [[6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2306 : b2306.2.all (fun w => decide (numericShortKey w = b2306.1)) = true := by decide +kernel

private theorem pass2306 : (mixedCheck b2306 || distinguishes numericPairs b2306) = true := by
  rw [show mixedCheck b2306 = true from (numericMixedCheck_eq b2306).symm.trans (by decide +kernel : numericMixedCheck b2306 = true), Bool.true_or]

def b2307 : Bucket := ([1921, 255, 761], [[10, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2307 : b2307.2.all (fun w => decide (numericShortKey w = b2307.1)) = true := by decide +kernel

private theorem pass2307 : (mixedCheck b2307 || distinguishes numericPairs b2307) = true := by
  rw [show mixedCheck b2307 = true from (numericMixedCheck_eq b2307).symm.trans (by decide +kernel : numericMixedCheck b2307 = true), Bool.true_or]

def b2308 : Bucket := ([1922, 241, 688], [[7, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2308 : b2308.2.all (fun w => decide (numericShortKey w = b2308.1)) = true := by decide +kernel

private theorem pass2308 : (mixedCheck b2308 || distinguishes numericPairs b2308) = true := by
  rw [show mixedCheck b2308 = true from (numericMixedCheck_eq b2308).symm.trans (by decide +kernel : numericMixedCheck b2308 = true), Bool.true_or]

def b2309 : Bucket := ([1923, 238, 686], [[7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2309 : b2309.2.all (fun w => decide (numericShortKey w = b2309.1)) = true := by decide +kernel

private theorem pass2309 : (mixedCheck b2309 || distinguishes numericPairs b2309) = true := by
  rw [show mixedCheck b2309 = true from (numericMixedCheck_eq b2309).symm.trans (by decide +kernel : numericMixedCheck b2309 = true), Bool.true_or]

def b2310 : Bucket := ([1925, 243, 694], [[8, 8, 5, 2, 2, 2, 1, 1, 1]])

private theorem hs2310 : b2310.2.all (fun w => decide (numericShortKey w = b2310.1)) = true := by decide +kernel

private theorem pass2310 : (mixedCheck b2310 || distinguishes numericPairs b2310) = true := by
  rw [show mixedCheck b2310 = true from (numericMixedCheck_eq b2310).symm.trans (by decide +kernel : numericMixedCheck b2310 = true), Bool.true_or]

def b2311 : Bucket := ([1926, 239, 688], [[8, 5, 4, 4, 4, 1, 1, 1, 1, 1]])

private theorem hs2311 : b2311.2.all (fun w => decide (numericShortKey w = b2311.1)) = true := by decide +kernel

private theorem pass2311 : (mixedCheck b2311 || distinguishes numericPairs b2311) = true := by
  rw [show mixedCheck b2311 = true from (numericMixedCheck_eq b2311).symm.trans (by decide +kernel : numericMixedCheck b2311 = true), Bool.true_or]

def b2312 : Bucket := ([1926, 247, 698], [[7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2312 : b2312.2.all (fun w => decide (numericShortKey w = b2312.1)) = true := by decide +kernel

private theorem pass2312 : (mixedCheck b2312 || distinguishes numericPairs b2312) = true := by
  rw [show mixedCheck b2312 = true from (numericMixedCheck_eq b2312).symm.trans (by decide +kernel : numericMixedCheck b2312 = true), Bool.true_or]

def b2313 : Bucket := ([1926, 251, 728], [[9, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2313 : b2313.2.all (fun w => decide (numericShortKey w = b2313.1)) = true := by decide +kernel

private theorem pass2313 : (mixedCheck b2313 || distinguishes numericPairs b2313) = true := by
  rw [show mixedCheck b2313 = true from (numericMixedCheck_eq b2313).symm.trans (by decide +kernel : numericMixedCheck b2313 = true), Bool.true_or]

def b2314 : Bucket := ([1926, 259, 766], [[11, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2314 : b2314.2.all (fun w => decide (numericShortKey w = b2314.1)) = true := by decide +kernel

private theorem pass2314 : (mixedCheck b2314 || distinguishes numericPairs b2314) = true := by
  rw [show mixedCheck b2314 = true from (numericMixedCheck_eq b2314).symm.trans (by decide +kernel : numericMixedCheck b2314 = true), Bool.true_or]

def b2315 : Bucket := ([1927, 242, 682], [[6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2315 : b2315.2.all (fun w => decide (numericShortKey w = b2315.1)) = true := by decide +kernel

private theorem pass2315 : (mixedCheck b2315 || distinguishes numericPairs b2315) = true := by
  rw [show mixedCheck b2315 = true from (numericMixedCheck_eq b2315).symm.trans (by decide +kernel : numericMixedCheck b2315 = true), Bool.true_or]

def b2316 : Bucket := ([1927, 250, 730], [[8, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2316 : b2316.2.all (fun w => decide (numericShortKey w = b2316.1)) = true := by decide +kernel

private theorem pass2316 : (mixedCheck b2316 || distinguishes numericPairs b2316) = true := by
  rw [show mixedCheck b2316 = true from (numericMixedCheck_eq b2316).symm.trans (by decide +kernel : numericMixedCheck b2316 = true), Bool.true_or]

def b2317 : Bucket := ([1928, 230, 641], [[7, 5, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs2317 : b2317.2.all (fun w => decide (numericShortKey w = b2317.1)) = true := by decide +kernel

private theorem pass2317 : (mixedCheck b2317 || distinguishes numericPairs b2317) = true := by
  rw [show mixedCheck b2317 = true from (numericMixedCheck_eq b2317).symm.trans (by decide +kernel : numericMixedCheck b2317 = true), Bool.true_or]

def b2318 : Bucket := ([1928, 232, 644], [[6, 5, 4, 4, 3, 2, 2, 2, 1, 1]])

private theorem hs2318 : b2318.2.all (fun w => decide (numericShortKey w = b2318.1)) = true := by decide +kernel

private theorem pass2318 : (mixedCheck b2318 || distinguishes numericPairs b2318) = true := by
  rw [show mixedCheck b2318 = true from (numericMixedCheck_eq b2318).symm.trans (by decide +kernel : numericMixedCheck b2318 = true), Bool.true_or]

def b2319 : Bucket := ([1928, 233, 646], [[7, 5, 4, 3, 3, 2, 2, 2, 2]])

private theorem hs2319 : b2319.2.all (fun w => decide (numericShortKey w = b2319.1)) = true := by decide +kernel

private theorem pass2319 : (mixedCheck b2319 || distinguishes numericPairs b2319) = true := by
  rw [show mixedCheck b2319 = true from (numericMixedCheck_eq b2319).symm.trans (by decide +kernel : numericMixedCheck b2319 = true), Bool.true_or]

def b2320 : Bucket := ([1928, 235, 656], [[7, 5, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs2320 : b2320.2.all (fun w => decide (numericShortKey w = b2320.1)) = true := by decide +kernel

private theorem pass2320 : (mixedCheck b2320 || distinguishes numericPairs b2320) = true := by
  rw [show mixedCheck b2320 = true from (numericMixedCheck_eq b2320).symm.trans (by decide +kernel : numericMixedCheck b2320 = true), Bool.true_or]

def b2321 : Bucket := ([1928, 242, 677], [[7, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2321 : b2321.2.all (fun w => decide (numericShortKey w = b2321.1)) = true := by decide +kernel

private theorem pass2321 : (mixedCheck b2321 || distinguishes numericPairs b2321) = true := by
  rw [show mixedCheck b2321 = true from (numericMixedCheck_eq b2321).symm.trans (by decide +kernel : numericMixedCheck b2321 = true), Bool.true_or]

def b2322 : Bucket := ([1929, 234, 648], [[7, 7, 4, 4, 3, 2, 2, 1]])

private theorem hs2322 : b2322.2.all (fun w => decide (numericShortKey w = b2322.1)) = true := by decide +kernel

private theorem pass2322 : (mixedCheck b2322 || distinguishes numericPairs b2322) = true := by
  rw [show mixedCheck b2322 = true from (numericMixedCheck_eq b2322).symm.trans (by decide +kernel : numericMixedCheck b2322 = true), Bool.true_or]

def b2323 : Bucket := ([1929, 234, 655], [[8, 5, 4, 3, 3, 3, 2, 2], [8, 8, 6, 3, 2, 1, 1, 1]])

private theorem hs2323 : b2323.2.all (fun w => decide (numericShortKey w = b2323.1)) = true := by decide +kernel

private theorem pass2323 : (mixedCheck b2323 || distinguishes numericPairs b2323) = true := by
  rw [show mixedCheck b2323 = true from (numericMixedCheck_eq b2323).symm.trans (by decide +kernel : numericMixedCheck b2323 = true), Bool.true_or]

def b2324 : Bucket := ([1929, 244, 716], [[8, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2324 : b2324.2.all (fun w => decide (numericShortKey w = b2324.1)) = true := by decide +kernel

private theorem pass2324 : (mixedCheck b2324 || distinguishes numericPairs b2324) = true := by
  rw [show mixedCheck b2324 = true from (numericMixedCheck_eq b2324).symm.trans (by decide +kernel : numericMixedCheck b2324 = true), Bool.true_or]

def b2325 : Bucket := ([1929, 245, 709], [[8, 5, 5, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2325 : b2325.2.all (fun w => decide (numericShortKey w = b2325.1)) = true := by decide +kernel

private theorem pass2325 : (mixedCheck b2325 || distinguishes numericPairs b2325) = true := by
  rw [show mixedCheck b2325 = true from (numericMixedCheck_eq b2325).symm.trans (by decide +kernel : numericMixedCheck b2325 = true), Bool.true_or]

def b2326 : Bucket := ([1931, 255, 755], [[9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2326 : b2326.2.all (fun w => decide (numericShortKey w = b2326.1)) = true := by decide +kernel

private theorem pass2326 : (mixedCheck b2326 || distinguishes numericPairs b2326) = true := by
  rw [show mixedCheck b2326 = true from (numericMixedCheck_eq b2326).symm.trans (by decide +kernel : numericMixedCheck b2326 = true), Bool.true_or]

def b2327 : Bucket := ([1932, 244, 699], [[7, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2327 : b2327.2.all (fun w => decide (numericShortKey w = b2327.1)) = true := by decide +kernel

private theorem pass2327 : (mixedCheck b2327 || distinguishes numericPairs b2327) = true := by
  rw [show mixedCheck b2327 = true from (numericMixedCheck_eq b2327).symm.trans (by decide +kernel : numericMixedCheck b2327 = true), Bool.true_or]

def b2328 : Bucket := ([1932, 257, 758], [[11, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1], [11, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2328 : b2328.2.all (fun w => decide (numericShortKey w = b2328.1)) = true := by decide +kernel

private theorem pass2328 : (mixedCheck b2328 || distinguishes numericPairs b2328) = true := by
  rw [show mixedCheck b2328 = true from (numericMixedCheck_eq b2328).symm.trans (by decide +kernel : numericMixedCheck b2328 = true), Bool.true_or]

def b2329 : Bucket := ([1935, 252, 732], [[8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2329 : b2329.2.all (fun w => decide (numericShortKey w = b2329.1)) = true := by decide +kernel

private theorem pass2329 : (mixedCheck b2329 || distinguishes numericPairs b2329) = true := by
  rw [show mixedCheck b2329 = true from (numericMixedCheck_eq b2329).symm.trans (by decide +kernel : numericMixedCheck b2329 = true), Bool.true_or]

def b2330 : Bucket := ([1936, 244, 690], [[8, 7, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs2330 : b2330.2.all (fun w => decide (numericShortKey w = b2330.1)) = true := by decide +kernel

private theorem pass2330 : (mixedCheck b2330 || distinguishes numericPairs b2330) = true := by
  rw [show mixedCheck b2330 = true from (numericMixedCheck_eq b2330).symm.trans (by decide +kernel : numericMixedCheck b2330 = true), Bool.true_or]

def b2331 : Bucket := ([1937, 248, 713], [[7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2331 : b2331.2.all (fun w => decide (numericShortKey w = b2331.1)) = true := by decide +kernel

private theorem pass2331 : (mixedCheck b2331 || distinguishes numericPairs b2331) = true := by
  rw [show mixedCheck b2331 = true from (numericMixedCheck_eq b2331).symm.trans (by decide +kernel : numericMixedCheck b2331 = true), Bool.true_or]

def b2332 : Bucket := ([1938, 233, 648], [[6, 5, 5, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2332 : b2332.2.all (fun w => decide (numericShortKey w = b2332.1)) = true := by decide +kernel

private theorem pass2332 : (mixedCheck b2332 || distinguishes numericPairs b2332) = true := by
  rw [show mixedCheck b2332 = true from (numericMixedCheck_eq b2332).symm.trans (by decide +kernel : numericMixedCheck b2332 = true), Bool.true_or]

def b2333 : Bucket := ([1938, 247, 710], [[7, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2333 : b2333.2.all (fun w => decide (numericShortKey w = b2333.1)) = true := by decide +kernel

private theorem pass2333 : (mixedCheck b2333 || distinguishes numericPairs b2333) = true := by
  rw [show mixedCheck b2333 = true from (numericMixedCheck_eq b2333).symm.trans (by decide +kernel : numericMixedCheck b2333 = true), Bool.true_or]

def b2334 : Bucket := ([1938, 252, 726], [[9, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2334 : b2334.2.all (fun w => decide (numericShortKey w = b2334.1)) = true := by decide +kernel

private theorem pass2334 : (mixedCheck b2334 || distinguishes numericPairs b2334) = true := by
  rw [show mixedCheck b2334 = true from (numericMixedCheck_eq b2334).symm.trans (by decide +kernel : numericMixedCheck b2334 = true), Bool.true_or]

def b2335 : Bucket := ([1939, 241, 689], [[8, 7, 6, 2, 2, 2, 1, 1, 1]])

private theorem hs2335 : b2335.2.all (fun w => decide (numericShortKey w = b2335.1)) = true := by decide +kernel

private theorem pass2335 : (mixedCheck b2335 || distinguishes numericPairs b2335) = true := by
  rw [show mixedCheck b2335 = true from (numericMixedCheck_eq b2335).symm.trans (by decide +kernel : numericMixedCheck b2335 = true), Bool.true_or]

def b2336 : Bucket := ([1939, 255, 766], [[10, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2336 : b2336.2.all (fun w => decide (numericShortKey w = b2336.1)) = true := by decide +kernel

private theorem pass2336 : (mixedCheck b2336 || distinguishes numericPairs b2336) = true := by
  rw [show mixedCheck b2336 = true from (numericMixedCheck_eq b2336).symm.trans (by decide +kernel : numericMixedCheck b2336 = true), Bool.true_or]

def b2337 : Bucket := ([1940, 236, 665], [[6, 6, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2337 : b2337.2.all (fun w => decide (numericShortKey w = b2337.1)) = true := by decide +kernel

private theorem pass2337 : (mixedCheck b2337 || distinguishes numericPairs b2337) = true := by
  rw [show mixedCheck b2337 = true from (numericMixedCheck_eq b2337).symm.trans (by decide +kernel : numericMixedCheck b2337 = true), Bool.true_or]

def b2338 : Bucket := ([1940, 254, 763], [[9, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2338 : b2338.2.all (fun w => decide (numericShortKey w = b2338.1)) = true := by decide +kernel

private theorem pass2338 : (mixedCheck b2338 || distinguishes numericPairs b2338) = true := by
  rw [show mixedCheck b2338 = true from (numericMixedCheck_eq b2338).symm.trans (by decide +kernel : numericMixedCheck b2338 = true), Bool.true_or]

def b2339 : Bucket := ([1941, 231, 637], [[7, 6, 5, 3, 3, 3, 2, 1]])

private theorem hs2339 : b2339.2.all (fun w => decide (numericShortKey w = b2339.1)) = true := by decide +kernel

private theorem pass2339 : (mixedCheck b2339 || distinguishes numericPairs b2339) = true := by
  rw [show mixedCheck b2339 = true from (numericMixedCheck_eq b2339).symm.trans (by decide +kernel : numericMixedCheck b2339 = true), Bool.true_or]

def b2340 : Bucket := ([1941, 242, 692], [[7, 7, 5, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs2340 : b2340.2.all (fun w => decide (numericShortKey w = b2340.1)) = true := by decide +kernel

private theorem pass2340 : (mixedCheck b2340 || distinguishes numericPairs b2340) = true := by
  rw [show mixedCheck b2340 = true from (numericMixedCheck_eq b2340).symm.trans (by decide +kernel : numericMixedCheck b2340 = true), Bool.true_or]

def b2341 : Bucket := ([1942, 246, 706], [[7, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2341 : b2341.2.all (fun w => decide (numericShortKey w = b2341.1)) = true := by decide +kernel

private theorem pass2341 : (mixedCheck b2341 || distinguishes numericPairs b2341) = true := by
  rw [show mixedCheck b2341 = true from (numericMixedCheck_eq b2341).symm.trans (by decide +kernel : numericMixedCheck b2341 = true), Bool.true_or]

def b2342 : Bucket := ([1944, 237, 665], [[7, 7, 4, 3, 3, 3, 1, 1, 1]])

private theorem hs2342 : b2342.2.all (fun w => decide (numericShortKey w = b2342.1)) = true := by decide +kernel

private theorem pass2342 : (mixedCheck b2342 || distinguishes numericPairs b2342) = true := by
  rw [show mixedCheck b2342 = true from (numericMixedCheck_eq b2342).symm.trans (by decide +kernel : numericMixedCheck b2342 = true), Bool.true_or]

def b2343 : Bucket := ([1945, 256, 761], [[10, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2343 : b2343.2.all (fun w => decide (numericShortKey w = b2343.1)) = true := by decide +kernel

private theorem pass2343 : (mixedCheck b2343 || distinguishes numericPairs b2343) = true := by
  rw [show mixedCheck b2343 = true from (numericMixedCheck_eq b2343).symm.trans (by decide +kernel : numericMixedCheck b2343 = true), Bool.true_or]

def b2344 : Bucket := ([1946, 230, 645], [[7, 5, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs2344 : b2344.2.all (fun w => decide (numericShortKey w = b2344.1)) = true := by decide +kernel

private theorem pass2344 : (mixedCheck b2344 || distinguishes numericPairs b2344) = true := by
  rw [show mixedCheck b2344 = true from (numericMixedCheck_eq b2344).symm.trans (by decide +kernel : numericMixedCheck b2344 = true), Bool.true_or]

def b2345 : Bucket := ([1947, 243, 693], [[8, 6, 5, 2, 2, 2, 2, 2, 1]])

private theorem hs2345 : b2345.2.all (fun w => decide (numericShortKey w = b2345.1)) = true := by decide +kernel

private theorem pass2345 : (mixedCheck b2345 || distinguishes numericPairs b2345) = true := by
  rw [show mixedCheck b2345 = true from (numericMixedCheck_eq b2345).symm.trans (by decide +kernel : numericMixedCheck b2345 = true), Bool.true_or]

def b2346 : Bucket := ([1948, 245, 713], [[7, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2346 : b2346.2.all (fun w => decide (numericShortKey w = b2346.1)) = true := by decide +kernel

private theorem pass2346 : (mixedCheck b2346 || distinguishes numericPairs b2346) = true := by
  rw [show mixedCheck b2346 = true from (numericMixedCheck_eq b2346).symm.trans (by decide +kernel : numericMixedCheck b2346 = true), Bool.true_or]

def b2347 : Bucket := ([1949, 258, 778], [[10, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2347 : b2347.2.all (fun w => decide (numericShortKey w = b2347.1)) = true := by decide +kernel

private theorem pass2347 : (mixedCheck b2347 || distinguishes numericPairs b2347) = true := by
  rw [show mixedCheck b2347 = true from (numericMixedCheck_eq b2347).symm.trans (by decide +kernel : numericMixedCheck b2347 = true), Bool.true_or]

def b2348 : Bucket := ([1950, 247, 710], [[7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2348 : b2348.2.all (fun w => decide (numericShortKey w = b2348.1)) = true := by decide +kernel

private theorem pass2348 : (mixedCheck b2348 || distinguishes numericPairs b2348) = true := by
  rw [show mixedCheck b2348 = true from (numericMixedCheck_eq b2348).symm.trans (by decide +kernel : numericMixedCheck b2348 = true), Bool.true_or]

def b2349 : Bucket := ([1952, 237, 665], [[7, 7, 6, 3, 2, 2, 1, 1, 1]])

private theorem hs2349 : b2349.2.all (fun w => decide (numericShortKey w = b2349.1)) = true := by decide +kernel

private theorem pass2349 : (mixedCheck b2349 || distinguishes numericPairs b2349) = true := by
  rw [show mixedCheck b2349 = true from (numericMixedCheck_eq b2349).symm.trans (by decide +kernel : numericMixedCheck b2349 = true), Bool.true_or]

def b2350 : Bucket := ([1952, 259, 781], [[11, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1], [11, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2350 : b2350.2.all (fun w => decide (numericShortKey w = b2350.1)) = true := by decide +kernel

private theorem pass2350 : (mixedCheck b2350 || distinguishes numericPairs b2350) = true := by
  rw [show mixedCheck b2350 = true from (numericMixedCheck_eq b2350).symm.trans (by decide +kernel : numericMixedCheck b2350 = true), Bool.true_or]

def b2351 : Bucket := ([1953, 230, 637], [[7, 6, 4, 4, 3, 3, 2, 1]])

private theorem hs2351 : b2351.2.all (fun w => decide (numericShortKey w = b2351.1)) = true := by decide +kernel

private theorem pass2351 : (mixedCheck b2351 || distinguishes numericPairs b2351) = true := by
  rw [show mixedCheck b2351 = true from (numericMixedCheck_eq b2351).symm.trans (by decide +kernel : numericMixedCheck b2351 = true), Bool.true_or]

def b2352 : Bucket := ([1953, 242, 704], [[9, 4, 4, 3, 3, 3, 2, 1, 1], [9, 7, 6, 3, 1, 1, 1, 1, 1]])

private theorem hs2352 : b2352.2.all (fun w => decide (numericShortKey w = b2352.1)) = true := by decide +kernel

private theorem pass2352 : (mixedCheck b2352 || distinguishes numericPairs b2352) = true := by
  rw [show mixedCheck b2352 = true from (numericMixedCheck_eq b2352).symm.trans (by decide +kernel : numericMixedCheck b2352 = true), Bool.true_or]

def b2353 : Bucket := ([1953, 248, 705], [[7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2353 : b2353.2.all (fun w => decide (numericShortKey w = b2353.1)) = true := by decide +kernel

private theorem pass2353 : (mixedCheck b2353 || distinguishes numericPairs b2353) = true := by
  rw [show mixedCheck b2353 = true from (numericMixedCheck_eq b2353).symm.trans (by decide +kernel : numericMixedCheck b2353 = true), Bool.true_or]

def b2354 : Bucket := ([1953, 248, 718], [[7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2354 : b2354.2.all (fun w => decide (numericShortKey w = b2354.1)) = true := by decide +kernel

private theorem pass2354 : (mixedCheck b2354 || distinguishes numericPairs b2354) = true := by
  rw [show mixedCheck b2354 = true from (numericMixedCheck_eq b2354).symm.trans (by decide +kernel : numericMixedCheck b2354 = true), Bool.true_or]

def b2355 : Bucket := ([1953, 252, 738], [[8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2355 : b2355.2.all (fun w => decide (numericShortKey w = b2355.1)) = true := by decide +kernel

private theorem pass2355 : (mixedCheck b2355 || distinguishes numericPairs b2355) = true := by
  rw [show mixedCheck b2355 = true from (numericMixedCheck_eq b2355).symm.trans (by decide +kernel : numericMixedCheck b2355 = true), Bool.true_or]

def b2356 : Bucket := ([1954, 227, 626], [[7, 6, 5, 5, 3, 2, 1, 1]])

private theorem hs2356 : b2356.2.all (fun w => decide (numericShortKey w = b2356.1)) = true := by decide +kernel

private theorem pass2356 : (mixedCheck b2356 || distinguishes numericPairs b2356) = true := by
  rw [show mixedCheck b2356 = true from (numericMixedCheck_eq b2356).symm.trans (by decide +kernel : numericMixedCheck b2356 = true), Bool.true_or]

def b2357 : Bucket := ([1955, 245, 707], [[7, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2357 : b2357.2.all (fun w => decide (numericShortKey w = b2357.1)) = true := by decide +kernel

private theorem pass2357 : (mixedCheck b2357 || distinguishes numericPairs b2357) = true := by
  rw [show mixedCheck b2357 = true from (numericMixedCheck_eq b2357).symm.trans (by decide +kernel : numericMixedCheck b2357 = true), Bool.true_or]

def b2358 : Bucket := ([1955, 249, 736], [[8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1], [9, 7, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs2358 : b2358.2.all (fun w => decide (numericShortKey w = b2358.1)) = true := by decide +kernel

private theorem pass2358 : (mixedCheck b2358 || distinguishes numericPairs b2358) = true := by
  have pass : numericMixedCheck b2358 = true :=
    numericMixedCheck_of_doubleton (a := [8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]) (b := [9, 7, 4, 4, 1, 1, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_return [9, 7, 4, 4, 1, 1, 1, 1, 1, 1] [8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1] 207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b2358, pass, Bool.true_or]

def b2359 : Bucket := ([1955, 252, 748], [[9, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2359 : b2359.2.all (fun w => decide (numericShortKey w = b2359.1)) = true := by decide +kernel

private theorem pass2359 : (mixedCheck b2359 || distinguishes numericPairs b2359) = true := by
  rw [show mixedCheck b2359 = true from (numericMixedCheck_eq b2359).symm.trans (by decide +kernel : numericMixedCheck b2359 = true), Bool.true_or]

def b2360 : Bucket := ([1956, 240, 696], [[7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2360 : b2360.2.all (fun w => decide (numericShortKey w = b2360.1)) = true := by decide +kernel

private theorem pass2360 : (mixedCheck b2360 || distinguishes numericPairs b2360) = true := by
  rw [show mixedCheck b2360 = true from (numericMixedCheck_eq b2360).symm.trans (by decide +kernel : numericMixedCheck b2360 = true), Bool.true_or]

def b2361 : Bucket := ([1957, 227, 627], [[7, 6, 5, 4, 4, 2, 1, 1]])

private theorem hs2361 : b2361.2.all (fun w => decide (numericShortKey w = b2361.1)) = true := by decide +kernel

private theorem pass2361 : (mixedCheck b2361 || distinguishes numericPairs b2361) = true := by
  rw [show mixedCheck b2361 = true from (numericMixedCheck_eq b2361).symm.trans (by decide +kernel : numericMixedCheck b2361 = true), Bool.true_or]

def b2362 : Bucket := ([1957, 235, 653], [[7, 7, 5, 3, 3, 2, 2, 1]])

private theorem hs2362 : b2362.2.all (fun w => decide (numericShortKey w = b2362.1)) = true := by decide +kernel

private theorem pass2362 : (mixedCheck b2362 || distinguishes numericPairs b2362) = true := by
  rw [show mixedCheck b2362 = true from (numericMixedCheck_eq b2362).symm.trans (by decide +kernel : numericMixedCheck b2362 = true), Bool.true_or]

def b2363 : Bucket := ([1957, 235, 664], [[6, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs2363 : b2363.2.all (fun w => decide (numericShortKey w = b2363.1)) = true := by decide +kernel

private theorem pass2363 : (mixedCheck b2363 || distinguishes numericPairs b2363) = true := by
  rw [show mixedCheck b2363 = true from (numericMixedCheck_eq b2363).symm.trans (by decide +kernel : numericMixedCheck b2363 = true), Bool.true_or]

def b2364 : Bucket := ([1958, 244, 693], [[8, 7, 3, 3, 2, 2, 2, 2, 1]])

private theorem hs2364 : b2364.2.all (fun w => decide (numericShortKey w = b2364.1)) = true := by decide +kernel

private theorem pass2364 : (mixedCheck b2364 || distinguishes numericPairs b2364) = true := by
  rw [show mixedCheck b2364 = true from (numericMixedCheck_eq b2364).symm.trans (by decide +kernel : numericMixedCheck b2364 = true), Bool.true_or]

def b2365 : Bucket := ([1958, 244, 698], [[6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2365 : b2365.2.all (fun w => decide (numericShortKey w = b2365.1)) = true := by decide +kernel

private theorem pass2365 : (mixedCheck b2365 || distinguishes numericPairs b2365) = true := by
  rw [show mixedCheck b2365 = true from (numericMixedCheck_eq b2365).symm.trans (by decide +kernel : numericMixedCheck b2365 = true), Bool.true_or]

def b2366 : Bucket := ([1958, 246, 711], [[7, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs2366 : b2366.2.all (fun w => decide (numericShortKey w = b2366.1)) = true := by decide +kernel

private theorem pass2366 : (mixedCheck b2366 || distinguishes numericPairs b2366) = true := by
  rw [show mixedCheck b2366 = true from (numericMixedCheck_eq b2366).symm.trans (by decide +kernel : numericMixedCheck b2366 = true), Bool.true_or]

def b2367 : Bucket := ([1961, 238, 672], [[6, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2367 : b2367.2.all (fun w => decide (numericShortKey w = b2367.1)) = true := by decide +kernel

private theorem pass2367 : (mixedCheck b2367 || distinguishes numericPairs b2367) = true := by
  rw [show mixedCheck b2367 = true from (numericMixedCheck_eq b2367).symm.trans (by decide +kernel : numericMixedCheck b2367 = true), Bool.true_or]

def chunk36 : List Bucket := [b2304, b2305, b2306, b2307, b2308, b2309, b2310, b2311, b2312, b2313, b2314, b2315, b2316, b2317, b2318, b2319, b2320, b2321, b2322, b2323, b2324, b2325, b2326, b2327, b2328, b2329, b2330, b2331, b2332, b2333, b2334, b2335, b2336, b2337, b2338, b2339, b2340, b2341, b2342, b2343, b2344, b2345, b2346, b2347, b2348, b2349, b2350, b2351, b2352, b2353, b2354, b2355, b2356, b2357, b2358, b2359, b2360, b2361, b2362, b2363, b2364, b2365, b2366, b2367]

theorem chunk36_checks : chunk36.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk36, List.all_cons, List.all_nil, Bool.true_and, pass2304, pass2305, pass2306, pass2307, pass2308, pass2309, pass2310, pass2311, pass2312, pass2313, pass2314, pass2315, pass2316, pass2317, pass2318, pass2319, pass2320, pass2321, pass2322, pass2323, pass2324, pass2325, pass2326, pass2327, pass2328, pass2329, pass2330, pass2331, pass2332, pass2333, pass2334, pass2335, pass2336, pass2337, pass2338, pass2339, pass2340, pass2341, pass2342, pass2343, pass2344, pass2345, pass2346, pass2347, pass2348, pass2349, pass2350, pass2351, pass2352, pass2353, pass2354, pass2355, pass2356, pass2357, pass2358, pass2359, pass2360, pass2361, pass2362, pass2363, pass2364, pass2365, pass2366, pass2367]

theorem chunk36_keys : chunk36.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk36, List.all_cons, List.all_nil, Bool.true_and, hs2304, hs2305, hs2306, hs2307, hs2308, hs2309, hs2310, hs2311, hs2312, hs2313, hs2314, hs2315, hs2316, hs2317, hs2318, hs2319, hs2320, hs2321, hs2322, hs2323, hs2324, hs2325, hs2326, hs2327, hs2328, hs2329, hs2330, hs2331, hs2332, hs2333, hs2334, hs2335, hs2336, hs2337, hs2338, hs2339, hs2340, hs2341, hs2342, hs2343, hs2344, hs2345, hs2346, hs2347, hs2348, hs2349, hs2350, hs2351, hs2352, hs2353, hs2354, hs2355, hs2356, hs2357, hs2358, hs2359, hs2360, hs2361, hs2362, hs2363, hs2364, hs2365, hs2366, hs2367]

end AllDiagrams.NumericCompact30
