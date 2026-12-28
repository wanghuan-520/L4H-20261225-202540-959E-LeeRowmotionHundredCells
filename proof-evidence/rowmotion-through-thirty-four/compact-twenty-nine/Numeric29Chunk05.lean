import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b320 : Bucket := ([663, 183, 326], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs320 : b320.2.all (fun w => decide (numericShortKey w = b320.1)) = true := by decide +kernel

private theorem baseline320 : (mixedCheck b320 || distinguishes numericPairs b320) = true := by
  rw [show mixedCheck b320 = true from (numericMixedCheck_eq b320).symm.trans (by decide +kernel : numericMixedCheck b320 = true), Bool.true_or]

private theorem pass320 : (mixedCheck b320 || distinguishes numericPairs b320 || distinguishes (singletonReturnKey 10) b320) = true := by
  rw [baseline320, Bool.true_or]

def b321 : Bucket := ([663, 195, 325], [[4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs321 : b321.2.all (fun w => decide (numericShortKey w = b321.1)) = true := by decide +kernel

private theorem baseline321 : (mixedCheck b321 || distinguishes numericPairs b321) = true := by
  rw [show mixedCheck b321 = true from (numericMixedCheck_eq b321).symm.trans (by decide +kernel : numericMixedCheck b321 = true), Bool.true_or]

private theorem pass321 : (mixedCheck b321 || distinguishes numericPairs b321 || distinguishes (singletonReturnKey 10) b321) = true := by
  rw [baseline321, Bool.true_or]

def b322 : Bucket := ([663, 225, 408], [[12, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs322 : b322.2.all (fun w => decide (numericShortKey w = b322.1)) = true := by decide +kernel

private theorem baseline322 : (mixedCheck b322 || distinguishes numericPairs b322) = true := by
  rw [show mixedCheck b322 = true from (numericMixedCheck_eq b322).symm.trans (by decide +kernel : numericMixedCheck b322 = true), Bool.true_or]

private theorem pass322 : (mixedCheck b322 || distinguishes numericPairs b322 || distinguishes (singletonReturnKey 10) b322) = true := by
  rw [baseline322, Bool.true_or]

def b323 : Bucket := ([665, 199, 331], [[6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs323 : b323.2.all (fun w => decide (numericShortKey w = b323.1)) = true := by decide +kernel

private theorem baseline323 : (mixedCheck b323 || distinguishes numericPairs b323) = true := by
  rw [show mixedCheck b323 = true from (numericMixedCheck_eq b323).symm.trans (by decide +kernel : numericMixedCheck b323 = true), Bool.true_or]

private theorem pass323 : (mixedCheck b323 || distinguishes numericPairs b323 || distinguishes (singletonReturnKey 10) b323) = true := by
  rw [baseline323, Bool.true_or]

def b324 : Bucket := ([665, 215, 420], [[9, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs324 : b324.2.all (fun w => decide (numericShortKey w = b324.1)) = true := by decide +kernel

private theorem baseline324 : (mixedCheck b324 || distinguishes numericPairs b324) = true := by
  rw [show mixedCheck b324 = true from (numericMixedCheck_eq b324).symm.trans (by decide +kernel : numericMixedCheck b324 = true), Bool.true_or]

private theorem pass324 : (mixedCheck b324 || distinguishes numericPairs b324 || distinguishes (singletonReturnKey 10) b324) = true := by
  rw [baseline324, Bool.true_or]

def b325 : Bucket := ([666, 180, 330], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs325 : b325.2.all (fun w => decide (numericShortKey w = b325.1)) = true := by decide +kernel

private theorem baseline325 : (mixedCheck b325 || distinguishes numericPairs b325) = true := by
  rw [show mixedCheck b325 = true from (numericMixedCheck_eq b325).symm.trans (by decide +kernel : numericMixedCheck b325 = true), Bool.true_or]

private theorem pass325 : (mixedCheck b325 || distinguishes numericPairs b325 || distinguishes (singletonReturnKey 10) b325) = true := by
  rw [baseline325, Bool.true_or]

def b326 : Bucket := ([666, 222, 414], [[11, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs326 : b326.2.all (fun w => decide (numericShortKey w = b326.1)) = true := by decide +kernel

private theorem baseline326 : (mixedCheck b326 || distinguishes numericPairs b326) = true := by
  rw [show mixedCheck b326 = true from (numericMixedCheck_eq b326).symm.trans (by decide +kernel : numericMixedCheck b326 = true), Bool.true_or]

private theorem pass326 : (mixedCheck b326 || distinguishes numericPairs b326 || distinguishes (singletonReturnKey 10) b326) = true := by
  rw [baseline326, Bool.true_or]

def b327 : Bucket := ([667, 177, 325], [[6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs327 : b327.2.all (fun w => decide (numericShortKey w = b327.1)) = true := by decide +kernel

private theorem baseline327 : (mixedCheck b327 || distinguishes numericPairs b327) = true := by
  rw [show mixedCheck b327 = true from (numericMixedCheck_eq b327).symm.trans (by decide +kernel : numericMixedCheck b327 = true), Bool.true_or]

private theorem pass327 : (mixedCheck b327 || distinguishes numericPairs b327 || distinguishes (singletonReturnKey 10) b327) = true := by
  rw [baseline327, Bool.true_or]

def b328 : Bucket := ([667, 192, 323], [[4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs328 : b328.2.all (fun w => decide (numericShortKey w = b328.1)) = true := by decide +kernel

private theorem baseline328 : (mixedCheck b328 || distinguishes numericPairs b328) = true := by
  rw [show mixedCheck b328 = true from (numericMixedCheck_eq b328).symm.trans (by decide +kernel : numericMixedCheck b328 = true), Bool.true_or]

private theorem pass328 : (mixedCheck b328 || distinguishes numericPairs b328 || distinguishes (singletonReturnKey 10) b328) = true := by
  rw [baseline328, Bool.true_or]

def b329 : Bucket := ([668, 180, 318], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs329 : b329.2.all (fun w => decide (numericShortKey w = b329.1)) = true := by decide +kernel

private theorem baseline329 : (mixedCheck b329 || distinguishes numericPairs b329) = true := by
  rw [show mixedCheck b329 = true from (numericMixedCheck_eq b329).symm.trans (by decide +kernel : numericMixedCheck b329 = true), Bool.true_or]

private theorem pass329 : (mixedCheck b329 || distinguishes numericPairs b329 || distinguishes (singletonReturnKey 10) b329) = true := by
  rw [baseline329, Bool.true_or]

def b330 : Bucket := ([670, 199, 326], [[4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs330 : b330.2.all (fun w => decide (numericShortKey w = b330.1)) = true := by decide +kernel

private theorem baseline330 : (mixedCheck b330 || distinguishes numericPairs b330) = true := by
  rw [show mixedCheck b330 = true from (numericMixedCheck_eq b330).symm.trans (by decide +kernel : numericMixedCheck b330 = true), Bool.true_or]

private theorem pass330 : (mixedCheck b330 || distinguishes numericPairs b330 || distinguishes (singletonReturnKey 10) b330) = true := by
  rw [baseline330, Bool.true_or]

def b331 : Bucket := ([670, 204, 361], [[8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs331 : b331.2.all (fun w => decide (numericShortKey w = b331.1)) = true := by decide +kernel

private theorem baseline331 : (mixedCheck b331 || distinguishes numericPairs b331) = true := by
  rw [show mixedCheck b331 = true from (numericMixedCheck_eq b331).symm.trans (by decide +kernel : numericMixedCheck b331 = true), Bool.true_or]

private theorem pass331 : (mixedCheck b331 || distinguishes numericPairs b331 || distinguishes (singletonReturnKey 10) b331) = true := by
  rw [baseline331, Bool.true_or]

def b332 : Bucket := ([672, 171, 295], [[5, 5, 5, 5, 5, 2, 2]])

private theorem hs332 : b332.2.all (fun w => decide (numericShortKey w = b332.1)) = true := by decide +kernel

private theorem baseline332 : (mixedCheck b332 || distinguishes numericPairs b332) = true := by
  rw [show mixedCheck b332 = true from (numericMixedCheck_eq b332).symm.trans (by decide +kernel : numericMixedCheck b332 = true), Bool.true_or]

private theorem pass332 : (mixedCheck b332 || distinguishes numericPairs b332 || distinguishes (singletonReturnKey 10) b332) = true := by
  rw [baseline332, Bool.true_or]

def b333 : Bucket := ([672, 222, 420], [[11, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs333 : b333.2.all (fun w => decide (numericShortKey w = b333.1)) = true := by decide +kernel

private theorem baseline333 : (mixedCheck b333 || distinguishes numericPairs b333) = true := by
  rw [show mixedCheck b333 = true from (numericMixedCheck_eq b333).symm.trans (by decide +kernel : numericMixedCheck b333 = true), Bool.true_or]

private theorem pass333 : (mixedCheck b333 || distinguishes numericPairs b333 || distinguishes (singletonReturnKey 10) b333) = true := by
  rw [baseline333, Bool.true_or]

def b334 : Bucket := ([673, 180, 323], [[4, 4, 4, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs334 : b334.2.all (fun w => decide (numericShortKey w = b334.1)) = true := by decide +kernel

private theorem baseline334 : (mixedCheck b334 || distinguishes numericPairs b334) = true := by
  rw [show mixedCheck b334 = true from (numericMixedCheck_eq b334).symm.trans (by decide +kernel : numericMixedCheck b334 = true), Bool.true_or]

private theorem pass334 : (mixedCheck b334 || distinguishes numericPairs b334 || distinguishes (singletonReturnKey 10) b334) = true := by
  rw [baseline334, Bool.true_or]

def b335 : Bucket := ([674, 188, 332], [[4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs335 : b335.2.all (fun w => decide (numericShortKey w = b335.1)) = true := by decide +kernel

private theorem baseline335 : (mixedCheck b335 || distinguishes numericPairs b335) = true := by
  rw [show mixedCheck b335 = true from (numericMixedCheck_eq b335).symm.trans (by decide +kernel : numericMixedCheck b335 = true), Bool.true_or]

private theorem pass335 : (mixedCheck b335 || distinguishes numericPairs b335 || distinguishes (singletonReturnKey 10) b335) = true := by
  rw [baseline335, Bool.true_or]

def b336 : Bucket := ([674, 226, 418], [[13, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], [13, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs336 : b336.2.all (fun w => decide (numericShortKey w = b336.1)) = true := by decide +kernel

private theorem baseline336 : (mixedCheck b336 || distinguishes numericPairs b336) = true := by
  rw [show mixedCheck b336 = true from (numericMixedCheck_eq b336).symm.trans (by decide +kernel : numericMixedCheck b336 = true), Bool.true_or]

private theorem pass336 : (mixedCheck b336 || distinguishes numericPairs b336 || distinguishes (singletonReturnKey 10) b336) = true := by
  rw [baseline336, Bool.true_or]

def b337 : Bucket := ([675, 200, 340], [[4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs337 : b337.2.all (fun w => decide (numericShortKey w = b337.1)) = true := by decide +kernel

private theorem baseline337 : (mixedCheck b337 || distinguishes numericPairs b337) = true := by
  rw [show mixedCheck b337 = true from (numericMixedCheck_eq b337).symm.trans (by decide +kernel : numericMixedCheck b337 = true), Bool.true_or]

private theorem pass337 : (mixedCheck b337 || distinguishes numericPairs b337 || distinguishes (singletonReturnKey 10) b337) = true := by
  rw [baseline337, Bool.true_or]

def b338 : Bucket := ([675, 225, 420], [[11, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [12, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs338 : b338.2.all (fun w => decide (numericShortKey w = b338.1)) = true := by decide +kernel

private theorem baseline338 : (mixedCheck b338 || distinguishes numericPairs b338) = true := by
  have pass : numericMixedCheck b338 = true :=
    numericMixedCheck_of_doubleton (a := [11, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (b := [12, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      ((numericEmptyRows_ne_of_return [12, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] [11, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).symm)
  rw [← numericMixedCheck_eq b338, pass, Bool.true_or]

private theorem pass338 : (mixedCheck b338 || distinguishes numericPairs b338 || distinguishes (singletonReturnKey 10) b338) = true := by
  rw [baseline338, Bool.true_or]

def b339 : Bucket := ([678, 184, 324], [[4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs339 : b339.2.all (fun w => decide (numericShortKey w = b339.1)) = true := by decide +kernel

private theorem baseline339 : (mixedCheck b339 || distinguishes numericPairs b339) = true := by
  rw [show mixedCheck b339 = true from (numericMixedCheck_eq b339).symm.trans (by decide +kernel : numericMixedCheck b339 = true), Bool.true_or]

private theorem pass339 : (mixedCheck b339 || distinguishes numericPairs b339 || distinguishes (singletonReturnKey 10) b339) = true := by
  rw [baseline339, Bool.true_or]

def b340 : Bucket := ([679, 187, 335], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs340 : b340.2.all (fun w => decide (numericShortKey w = b340.1)) = true := by decide +kernel

private theorem baseline340 : (mixedCheck b340 || distinguishes numericPairs b340) = true := by
  rw [show mixedCheck b340 = true from (numericMixedCheck_eq b340).symm.trans (by decide +kernel : numericMixedCheck b340 = true), Bool.true_or]

private theorem pass340 : (mixedCheck b340 || distinguishes numericPairs b340 || distinguishes (singletonReturnKey 10) b340) = true := by
  rw [baseline340, Bool.true_or]

def b341 : Bucket := ([684, 225, 429], [[11, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs341 : b341.2.all (fun w => decide (numericShortKey w = b341.1)) = true := by decide +kernel

private theorem baseline341 : (mixedCheck b341 || distinguishes numericPairs b341) = true := by
  rw [show mixedCheck b341 = true from (numericMixedCheck_eq b341).symm.trans (by decide +kernel : numericMixedCheck b341 = true), Bool.true_or]

private theorem pass341 : (mixedCheck b341 || distinguishes numericPairs b341 || distinguishes (singletonReturnKey 10) b341) = true := by
  rw [baseline341, Bool.true_or]

def b342 : Bucket := ([685, 176, 322], [[4, 4, 4, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs342 : b342.2.all (fun w => decide (numericShortKey w = b342.1)) = true := by decide +kernel

private theorem baseline342 : (mixedCheck b342 || distinguishes numericPairs b342) = true := by
  rw [show mixedCheck b342 = true from (numericMixedCheck_eq b342).symm.trans (by decide +kernel : numericMixedCheck b342 = true), Bool.true_or]

private theorem pass342 : (mixedCheck b342 || distinguishes numericPairs b342 || distinguishes (singletonReturnKey 10) b342) = true := by
  rw [baseline342, Bool.true_or]

def b343 : Bucket := ([687, 216, 441], [[9, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs343 : b343.2.all (fun w => decide (numericShortKey w = b343.1)) = true := by decide +kernel

private theorem baseline343 : (mixedCheck b343 || distinguishes numericPairs b343) = true := by
  rw [show mixedCheck b343 = true from (numericMixedCheck_eq b343).symm.trans (by decide +kernel : numericMixedCheck b343 = true), Bool.true_or]

private theorem pass343 : (mixedCheck b343 || distinguishes numericPairs b343 || distinguishes (singletonReturnKey 10) b343) = true := by
  rw [baseline343, Bool.true_or]

def b344 : Bucket := ([688, 174, 322], [[5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs344 : b344.2.all (fun w => decide (numericShortKey w = b344.1)) = true := by decide +kernel

private theorem baseline344 : (mixedCheck b344 || distinguishes numericPairs b344) = true := by
  rw [show mixedCheck b344 = true from (numericMixedCheck_eq b344).symm.trans (by decide +kernel : numericMixedCheck b344 = true), Bool.true_or]

private theorem pass344 : (mixedCheck b344 || distinguishes numericPairs b344 || distinguishes (singletonReturnKey 10) b344) = true := by
  rw [baseline344, Bool.true_or]

def b345 : Bucket := ([688, 217, 441], [[9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs345 : b345.2.all (fun w => decide (numericShortKey w = b345.1)) = true := by decide +kernel

private theorem baseline345 : (mixedCheck b345 || distinguishes numericPairs b345) = true := by
  rw [show mixedCheck b345 = true from (numericMixedCheck_eq b345).symm.trans (by decide +kernel : numericMixedCheck b345 = true), Bool.true_or]

private theorem pass345 : (mixedCheck b345 || distinguishes numericPairs b345 || distinguishes (singletonReturnKey 10) b345) = true := by
  rw [baseline345, Bool.true_or]

def b346 : Bucket := ([689, 173, 318], [[5, 3, 3, 3, 3, 3, 3, 3, 2, 1]])

private theorem hs346 : b346.2.all (fun w => decide (numericShortKey w = b346.1)) = true := by decide +kernel

private theorem baseline346 : (mixedCheck b346 || distinguishes numericPairs b346) = true := by
  rw [show mixedCheck b346 = true from (numericMixedCheck_eq b346).symm.trans (by decide +kernel : numericMixedCheck b346 = true), Bool.true_or]

private theorem pass346 : (mixedCheck b346 || distinguishes numericPairs b346 || distinguishes (singletonReturnKey 10) b346) = true := by
  rw [baseline346, Bool.true_or]

def b347 : Bucket := ([690, 189, 336], [[5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs347 : b347.2.all (fun w => decide (numericShortKey w = b347.1)) = true := by decide +kernel

private theorem baseline347 : (mixedCheck b347 || distinguishes numericPairs b347) = true := by
  rw [show mixedCheck b347 = true from (numericMixedCheck_eq b347).symm.trans (by decide +kernel : numericMixedCheck b347 = true), Bool.true_or]

private theorem pass347 : (mixedCheck b347 || distinguishes numericPairs b347 || distinguishes (singletonReturnKey 10) b347) = true := by
  rw [baseline347, Bool.true_or]

def b348 : Bucket := ([691, 221, 440], [[10, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs348 : b348.2.all (fun w => decide (numericShortKey w = b348.1)) = true := by decide +kernel

private theorem baseline348 : (mixedCheck b348 || distinguishes numericPairs b348) = true := by
  rw [show mixedCheck b348 = true from (numericMixedCheck_eq b348).symm.trans (by decide +kernel : numericMixedCheck b348 = true), Bool.true_or]

private theorem pass348 : (mixedCheck b348 || distinguishes numericPairs b348 || distinguishes (singletonReturnKey 10) b348) = true := by
  rw [baseline348, Bool.true_or]

def b349 : Bucket := ([692, 182, 338], [[4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs349 : b349.2.all (fun w => decide (numericShortKey w = b349.1)) = true := by decide +kernel

private theorem baseline349 : (mixedCheck b349 || distinguishes numericPairs b349) = true := by
  rw [show mixedCheck b349 = true from (numericMixedCheck_eq b349).symm.trans (by decide +kernel : numericMixedCheck b349 = true), Bool.true_or]

private theorem pass349 : (mixedCheck b349 || distinguishes numericPairs b349 || distinguishes (singletonReturnKey 10) b349) = true := by
  rw [baseline349, Bool.true_or]

def b350 : Bucket := ([693, 198, 340], [[4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs350 : b350.2.all (fun w => decide (numericShortKey w = b350.1)) = true := by decide +kernel

private theorem baseline350 : (mixedCheck b350 || distinguishes numericPairs b350) = true := by
  rw [show mixedCheck b350 = true from (numericMixedCheck_eq b350).symm.trans (by decide +kernel : numericMixedCheck b350 = true), Bool.true_or]

private theorem pass350 : (mixedCheck b350 || distinguishes numericPairs b350 || distinguishes (singletonReturnKey 10) b350) = true := by
  rw [baseline350, Bool.true_or]

def b351 : Bucket := ([693, 200, 348], [[4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs351 : b351.2.all (fun w => decide (numericShortKey w = b351.1)) = true := by decide +kernel

private theorem baseline351 : (mixedCheck b351 || distinguishes numericPairs b351) = true := by
  rw [show mixedCheck b351 = true from (numericMixedCheck_eq b351).symm.trans (by decide +kernel : numericMixedCheck b351 = true), Bool.true_or]

private theorem pass351 : (mixedCheck b351 || distinguishes numericPairs b351 || distinguishes (singletonReturnKey 10) b351) = true := by
  rw [baseline351, Bool.true_or]

def b352 : Bucket := ([693, 222, 441], [[11, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs352 : b352.2.all (fun w => decide (numericShortKey w = b352.1)) = true := by decide +kernel

private theorem baseline352 : (mixedCheck b352 || distinguishes numericPairs b352) = true := by
  rw [show mixedCheck b352 = true from (numericMixedCheck_eq b352).symm.trans (by decide +kernel : numericMixedCheck b352 = true), Bool.true_or]

private theorem pass352 : (mixedCheck b352 || distinguishes numericPairs b352 || distinguishes (singletonReturnKey 10) b352) = true := by
  rw [baseline352, Bool.true_or]

def b353 : Bucket := ([695, 194, 347], [[7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs353 : b353.2.all (fun w => decide (numericShortKey w = b353.1)) = true := by decide +kernel

private theorem baseline353 : (mixedCheck b353 || distinguishes numericPairs b353) = true := by
  rw [show mixedCheck b353 = true from (numericMixedCheck_eq b353).symm.trans (by decide +kernel : numericMixedCheck b353 = true), Bool.true_or]

private theorem pass353 : (mixedCheck b353 || distinguishes numericPairs b353 || distinguishes (singletonReturnKey 10) b353) = true := by
  rw [baseline353, Bool.true_or]

def b354 : Bucket := ([696, 177, 305], [[5, 5, 5, 5, 3, 3, 3]])

private theorem hs354 : b354.2.all (fun w => decide (numericShortKey w = b354.1)) = true := by decide +kernel

private theorem baseline354 : (mixedCheck b354 || distinguishes numericPairs b354) = true := by
  rw [show mixedCheck b354 = true from (numericMixedCheck_eq b354).symm.trans (by decide +kernel : numericMixedCheck b354 = true), Bool.true_or]

private theorem pass354 : (mixedCheck b354 || distinguishes numericPairs b354 || distinguishes (singletonReturnKey 10) b354) = true := by
  rw [baseline354, Bool.true_or]

def b355 : Bucket := ([696, 177, 323], [[5, 3, 3, 3, 3, 3, 3, 2, 2, 2]])

private theorem hs355 : b355.2.all (fun w => decide (numericShortKey w = b355.1)) = true := by decide +kernel

private theorem baseline355 : (mixedCheck b355 || distinguishes numericPairs b355) = true := by
  rw [show mixedCheck b355 = true from (numericMixedCheck_eq b355).symm.trans (by decide +kernel : numericMixedCheck b355 = true), Bool.true_or]

private theorem pass355 : (mixedCheck b355 || distinguishes numericPairs b355 || distinguishes (singletonReturnKey 10) b355) = true := by
  rw [baseline355, Bool.true_or]

def b356 : Bucket := ([696, 177, 326], [[4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs356 : b356.2.all (fun w => decide (numericShortKey w = b356.1)) = true := by decide +kernel

private theorem baseline356 : (mixedCheck b356 || distinguishes numericPairs b356) = true := by
  rw [show mixedCheck b356 = true from (numericMixedCheck_eq b356).symm.trans (by decide +kernel : numericMixedCheck b356 = true), Bool.true_or]

private theorem pass356 : (mixedCheck b356 || distinguishes numericPairs b356 || distinguishes (singletonReturnKey 10) b356) = true := by
  rw [baseline356, Bool.true_or]

def b357 : Bucket := ([697, 192, 343], [[4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs357 : b357.2.all (fun w => decide (numericShortKey w = b357.1)) = true := by decide +kernel

private theorem baseline357 : (mixedCheck b357 || distinguishes numericPairs b357) = true := by
  rw [show mixedCheck b357 = true from (numericMixedCheck_eq b357).symm.trans (by decide +kernel : numericMixedCheck b357 = true), Bool.true_or]

private theorem pass357 : (mixedCheck b357 || distinguishes numericPairs b357 || distinguishes (singletonReturnKey 10) b357) = true := by
  rw [baseline357, Bool.true_or]

def b358 : Bucket := ([697, 227, 440], [[12, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs358 : b358.2.all (fun w => decide (numericShortKey w = b358.1)) = true := by decide +kernel

private theorem baseline358 : (mixedCheck b358 || distinguishes numericPairs b358) = true := by
  rw [show mixedCheck b358 = true from (numericMixedCheck_eq b358).symm.trans (by decide +kernel : numericMixedCheck b358 = true), Bool.true_or]

private theorem pass358 : (mixedCheck b358 || distinguishes numericPairs b358 || distinguishes (singletonReturnKey 10) b358) = true := by
  rw [baseline358, Bool.true_or]

def b359 : Bucket := ([698, 192, 336], [[4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs359 : b359.2.all (fun w => decide (numericShortKey w = b359.1)) = true := by decide +kernel

private theorem baseline359 : (mixedCheck b359 || distinguishes numericPairs b359) = true := by
  rw [show mixedCheck b359 = true from (numericMixedCheck_eq b359).symm.trans (by decide +kernel : numericMixedCheck b359 = true), Bool.true_or]

private theorem pass359 : (mixedCheck b359 || distinguishes numericPairs b359 || distinguishes (singletonReturnKey 10) b359) = true := by
  rw [baseline359, Bool.true_or]

def b360 : Bucket := ([698, 212, 358], [[10, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs360 : b360.2.all (fun w => decide (numericShortKey w = b360.1)) = true := by decide +kernel

private theorem baseline360 : (mixedCheck b360 || distinguishes numericPairs b360) = true := by
  rw [show mixedCheck b360 = true from (numericMixedCheck_eq b360).symm.trans (by decide +kernel : numericMixedCheck b360 = true), Bool.true_or]

private theorem pass360 : (mixedCheck b360 || distinguishes numericPairs b360 || distinguishes (singletonReturnKey 10) b360) = true := by
  rw [baseline360, Bool.true_or]

def b361 : Bucket := ([698, 220, 448], [[10, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs361 : b361.2.all (fun w => decide (numericShortKey w = b361.1)) = true := by decide +kernel

private theorem baseline361 : (mixedCheck b361 || distinguishes numericPairs b361) = true := by
  rw [show mixedCheck b361 = true from (numericMixedCheck_eq b361).symm.trans (by decide +kernel : numericMixedCheck b361 = true), Bool.true_or]

private theorem pass361 : (mixedCheck b361 || distinguishes numericPairs b361 || distinguishes (singletonReturnKey 10) b361) = true := by
  rw [baseline361, Bool.true_or]

def b362 : Bucket := ([699, 183, 331], [[4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs362 : b362.2.all (fun w => decide (numericShortKey w = b362.1)) = true := by decide +kernel

private theorem baseline362 : (mixedCheck b362 || distinguishes numericPairs b362) = true := by
  rw [show mixedCheck b362 = true from (numericMixedCheck_eq b362).symm.trans (by decide +kernel : numericMixedCheck b362 = true), Bool.true_or]

private theorem pass362 : (mixedCheck b362 || distinguishes numericPairs b362 || distinguishes (singletonReturnKey 10) b362) = true := by
  rw [baseline362, Bool.true_or]

def b363 : Bucket := ([700, 185, 330], [[4, 4, 4, 4, 3, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs363 : b363.2.all (fun w => decide (numericShortKey w = b363.1)) = true := by decide +kernel

private theorem pass363 : (mixedCheck b363 || distinguishes numericPairs b363 || distinguishes (singletonReturnKey 10) b363) = true := by
  have hleft : singletonReturnKey 10 [4, 4, 4, 4, 3, 2, 2, 2, 2, 2] = 0 := by decide +kernel
  have hright : singletonReturnKey 10 [4, 4, 4, 4, 4, 2, 2, 2, 2, 1] = 1 := by decide +kernel
  have different : singletonReturnKey 10 [4, 4, 4, 4, 3, 2, 2, 2, 2, 2] ≠ singletonReturnKey 10 [4, 4, 4, 4, 4, 2, 2, 2, 2, 1] := by rw [hleft, hright]; decide
  have pass : distinguishes (singletonReturnKey 10) b363 = true :=
    distinguishes_of_doubleton (a := [4, 4, 4, 4, 3, 2, 2, 2, 2, 2]) (b := [4, 4, 4, 4, 4, 2, 2, 2, 2, 1]) rfl different
  rw [pass, Bool.or_true]

def b364 : Bucket := ([700, 190, 350], [[5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs364 : b364.2.all (fun w => decide (numericShortKey w = b364.1)) = true := by decide +kernel

private theorem baseline364 : (mixedCheck b364 || distinguishes numericPairs b364) = true := by
  rw [show mixedCheck b364 = true from (numericMixedCheck_eq b364).symm.trans (by decide +kernel : numericMixedCheck b364 = true), Bool.true_or]

private theorem pass364 : (mixedCheck b364 || distinguishes numericPairs b364 || distinguishes (singletonReturnKey 10) b364) = true := by
  rw [baseline364, Bool.true_or]

def b365 : Bucket := ([700, 210, 350], [[6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs365 : b365.2.all (fun w => decide (numericShortKey w = b365.1)) = true := by decide +kernel

private theorem baseline365 : (mixedCheck b365 || distinguishes numericPairs b365) = true := by
  rw [show mixedCheck b365 = true from (numericMixedCheck_eq b365).symm.trans (by decide +kernel : numericMixedCheck b365 = true), Bool.true_or]

private theorem pass365 : (mixedCheck b365 || distinguishes numericPairs b365 || distinguishes (singletonReturnKey 10) b365) = true := by
  rw [baseline365, Bool.true_or]

def b366 : Bucket := ([701, 168, 296], [[6, 5, 5, 5, 5, 3], [6, 6, 6, 5, 5, 1]])

private theorem hs366 : b366.2.all (fun w => decide (numericShortKey w = b366.1)) = true := by decide +kernel

private theorem baseline366 : (mixedCheck b366 || distinguishes numericPairs b366) = true := by
  rw [show mixedCheck b366 = true from (numericMixedCheck_eq b366).symm.trans (by decide +kernel : numericMixedCheck b366 = true), Bool.true_or]

private theorem pass366 : (mixedCheck b366 || distinguishes numericPairs b366 || distinguishes (singletonReturnKey 10) b366) = true := by
  rw [baseline366, Bool.true_or]

def b367 : Bucket := ([702, 169, 296], [[6, 5, 5, 5, 4, 4], [6, 6, 6, 6, 4, 1]])

private theorem hs367 : b367.2.all (fun w => decide (numericShortKey w = b367.1)) = true := by decide +kernel

private theorem baseline367 : (mixedCheck b367 || distinguishes numericPairs b367) = true := by
  rw [show mixedCheck b367 = true from (numericMixedCheck_eq b367).symm.trans (by decide +kernel : numericMixedCheck b367 = true), Bool.true_or]

private theorem pass367 : (mixedCheck b367 || distinguishes numericPairs b367 || distinguishes (singletonReturnKey 10) b367) = true := by
  rw [baseline367, Bool.true_or]

def b368 : Bucket := ([702, 180, 328], [[4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2]])

private theorem hs368 : b368.2.all (fun w => decide (numericShortKey w = b368.1)) = true := by decide +kernel

private theorem baseline368 : (mixedCheck b368 || distinguishes numericPairs b368) = true := by
  rw [show mixedCheck b368 = true from (numericMixedCheck_eq b368).symm.trans (by decide +kernel : numericMixedCheck b368 = true), Bool.true_or]

private theorem pass368 : (mixedCheck b368 || distinguishes numericPairs b368 || distinguishes (singletonReturnKey 10) b368) = true := by
  rw [baseline368, Bool.true_or]

def b369 : Bucket := ([702, 188, 336], [[5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs369 : b369.2.all (fun w => decide (numericShortKey w = b369.1)) = true := by decide +kernel

private theorem baseline369 : (mixedCheck b369 || distinguishes numericPairs b369) = true := by
  rw [show mixedCheck b369 = true from (numericMixedCheck_eq b369).symm.trans (by decide +kernel : numericMixedCheck b369 = true), Bool.true_or]

private theorem pass369 : (mixedCheck b369 || distinguishes numericPairs b369 || distinguishes (singletonReturnKey 10) b369) = true := by
  rw [baseline369, Bool.true_or]

def b370 : Bucket := ([704, 192, 343], [[4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs370 : b370.2.all (fun w => decide (numericShortKey w = b370.1)) = true := by decide +kernel

private theorem baseline370 : (mixedCheck b370 || distinguishes numericPairs b370) = true := by
  rw [show mixedCheck b370 = true from (numericMixedCheck_eq b370).symm.trans (by decide +kernel : numericMixedCheck b370 = true), Bool.true_or]

private theorem pass370 : (mixedCheck b370 || distinguishes numericPairs b370 || distinguishes (singletonReturnKey 10) b370) = true := by
  rw [baseline370, Bool.true_or]

def b371 : Bucket := ([705, 198, 355], [[4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs371 : b371.2.all (fun w => decide (numericShortKey w = b371.1)) = true := by decide +kernel

private theorem baseline371 : (mixedCheck b371 || distinguishes numericPairs b371) = true := by
  rw [show mixedCheck b371 = true from (numericMixedCheck_eq b371).symm.trans (by decide +kernel : numericMixedCheck b371 = true), Bool.true_or]

private theorem pass371 : (mixedCheck b371 || distinguishes numericPairs b371 || distinguishes (singletonReturnKey 10) b371) = true := by
  rw [baseline371, Bool.true_or]

def b372 : Bucket := ([705, 225, 450], [[11, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs372 : b372.2.all (fun w => decide (numericShortKey w = b372.1)) = true := by decide +kernel

private theorem baseline372 : (mixedCheck b372 || distinguishes numericPairs b372) = true := by
  rw [show mixedCheck b372 = true from (numericMixedCheck_eq b372).symm.trans (by decide +kernel : numericMixedCheck b372 = true), Bool.true_or]

private theorem pass372 : (mixedCheck b372 || distinguishes numericPairs b372 || distinguishes (singletonReturnKey 10) b372) = true := by
  rw [baseline372, Bool.true_or]

def b373 : Bucket := ([706, 187, 353], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs373 : b373.2.all (fun w => decide (numericShortKey w = b373.1)) = true := by decide +kernel

private theorem baseline373 : (mixedCheck b373 || distinguishes numericPairs b373) = true := by
  rw [show mixedCheck b373 = true from (numericMixedCheck_eq b373).symm.trans (by decide +kernel : numericMixedCheck b373 = true), Bool.true_or]

private theorem pass373 : (mixedCheck b373 || distinguishes numericPairs b373 || distinguishes (singletonReturnKey 10) b373) = true := by
  rw [baseline373, Bool.true_or]

def b374 : Bucket := ([706, 192, 346], [[6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs374 : b374.2.all (fun w => decide (numericShortKey w = b374.1)) = true := by decide +kernel

private theorem baseline374 : (mixedCheck b374 || distinguishes numericPairs b374) = true := by
  rw [show mixedCheck b374 = true from (numericMixedCheck_eq b374).symm.trans (by decide +kernel : numericMixedCheck b374 = true), Bool.true_or]

private theorem pass374 : (mixedCheck b374 || distinguishes numericPairs b374 || distinguishes (singletonReturnKey 10) b374) = true := by
  rw [baseline374, Bool.true_or]

def b375 : Bucket := ([706, 226, 450], [[12, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], [12, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs375 : b375.2.all (fun w => decide (numericShortKey w = b375.1)) = true := by decide +kernel

private theorem baseline375 : (mixedCheck b375 || distinguishes numericPairs b375) = true := by
  rw [show mixedCheck b375 = true from (numericMixedCheck_eq b375).symm.trans (by decide +kernel : numericMixedCheck b375 = true), Bool.true_or]

private theorem pass375 : (mixedCheck b375 || distinguishes numericPairs b375 || distinguishes (singletonReturnKey 10) b375) = true := by
  rw [baseline375, Bool.true_or]

def b376 : Bucket := ([707, 192, 350], [[4, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs376 : b376.2.all (fun w => decide (numericShortKey w = b376.1)) = true := by decide +kernel

private theorem baseline376 : (mixedCheck b376 || distinguishes numericPairs b376) = true := by
  rw [show mixedCheck b376 = true from (numericMixedCheck_eq b376).symm.trans (by decide +kernel : numericMixedCheck b376 = true), Bool.true_or]

private theorem pass376 : (mixedCheck b376 || distinguishes numericPairs b376 || distinguishes (singletonReturnKey 10) b376) = true := by
  rw [baseline376, Bool.true_or]

def b377 : Bucket := ([707, 227, 450], [[12, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs377 : b377.2.all (fun w => decide (numericShortKey w = b377.1)) = true := by decide +kernel

private theorem baseline377 : (mixedCheck b377 || distinguishes numericPairs b377) = true := by
  rw [show mixedCheck b377 = true from (numericMixedCheck_eq b377).symm.trans (by decide +kernel : numericMixedCheck b377 = true), Bool.true_or]

private theorem pass377 : (mixedCheck b377 || distinguishes numericPairs b377 || distinguishes (singletonReturnKey 10) b377) = true := by
  rw [baseline377, Bool.true_or]

def b378 : Bucket := ([708, 222, 456], [[10, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs378 : b378.2.all (fun w => decide (numericShortKey w = b378.1)) = true := by decide +kernel

private theorem baseline378 : (mixedCheck b378 || distinguishes numericPairs b378) = true := by
  rw [show mixedCheck b378 = true from (numericMixedCheck_eq b378).symm.trans (by decide +kernel : numericMixedCheck b378 = true), Bool.true_or]

private theorem pass378 : (mixedCheck b378 || distinguishes numericPairs b378 || distinguishes (singletonReturnKey 10) b378) = true := by
  rw [baseline378, Bool.true_or]

def b379 : Bucket := ([709, 185, 342], [[4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs379 : b379.2.all (fun w => decide (numericShortKey w = b379.1)) = true := by decide +kernel

private theorem baseline379 : (mixedCheck b379 || distinguishes numericPairs b379) = true := by
  rw [show mixedCheck b379 = true from (numericMixedCheck_eq b379).symm.trans (by decide +kernel : numericMixedCheck b379 = true), Bool.true_or]

private theorem pass379 : (mixedCheck b379 || distinguishes numericPairs b379 || distinguishes (singletonReturnKey 10) b379) = true := by
  rw [baseline379, Bool.true_or]

def b380 : Bucket := ([709, 191, 353], [[6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs380 : b380.2.all (fun w => decide (numericShortKey w = b380.1)) = true := by decide +kernel

private theorem baseline380 : (mixedCheck b380 || distinguishes numericPairs b380) = true := by
  rw [show mixedCheck b380 = true from (numericMixedCheck_eq b380).symm.trans (by decide +kernel : numericMixedCheck b380 = true), Bool.true_or]

private theorem pass380 : (mixedCheck b380 || distinguishes numericPairs b380 || distinguishes (singletonReturnKey 10) b380) = true := by
  rw [baseline380, Bool.true_or]

def b381 : Bucket := ([710, 174, 314], [[5, 5, 5, 4, 4, 4, 2]])

private theorem hs381 : b381.2.all (fun w => decide (numericShortKey w = b381.1)) = true := by decide +kernel

private theorem baseline381 : (mixedCheck b381 || distinguishes numericPairs b381) = true := by
  rw [show mixedCheck b381 = true from (numericMixedCheck_eq b381).symm.trans (by decide +kernel : numericMixedCheck b381 = true), Bool.true_or]

private theorem pass381 : (mixedCheck b381 || distinguishes numericPairs b381 || distinguishes (singletonReturnKey 10) b381) = true := by
  rw [baseline381, Bool.true_or]

def b382 : Bucket := ([710, 186, 346], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs382 : b382.2.all (fun w => decide (numericShortKey w = b382.1)) = true := by decide +kernel

private theorem baseline382 : (mixedCheck b382 || distinguishes numericPairs b382) = true := by
  rw [show mixedCheck b382 = true from (numericMixedCheck_eq b382).symm.trans (by decide +kernel : numericMixedCheck b382 = true), Bool.true_or]

private theorem pass382 : (mixedCheck b382 || distinguishes numericPairs b382 || distinguishes (singletonReturnKey 10) b382) = true := by
  rw [baseline382, Bool.true_or]

def b383 : Bucket := ([711, 177, 336], [[6, 3, 3, 3, 3, 3, 3, 3, 2]])

private theorem hs383 : b383.2.all (fun w => decide (numericShortKey w = b383.1)) = true := by decide +kernel

private theorem baseline383 : (mixedCheck b383 || distinguishes numericPairs b383) = true := by
  rw [show mixedCheck b383 = true from (numericMixedCheck_eq b383).symm.trans (by decide +kernel : numericMixedCheck b383 = true), Bool.true_or]

private theorem pass383 : (mixedCheck b383 || distinguishes numericPairs b383 || distinguishes (singletonReturnKey 10) b383) = true := by
  rw [baseline383, Bool.true_or]

def chunk05 : List Bucket := [b320, b321, b322, b323, b324, b325, b326, b327, b328, b329, b330, b331, b332, b333, b334, b335, b336, b337, b338, b339, b340, b341, b342, b343, b344, b345, b346, b347, b348, b349, b350, b351, b352, b353, b354, b355, b356, b357, b358, b359, b360, b361, b362, b363, b364, b365, b366, b367, b368, b369, b370, b371, b372, b373, b374, b375, b376, b377, b378, b379, b380, b381, b382, b383]

theorem chunk05_checks : chunk05.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk05, List.all_cons, List.all_nil, Bool.true_and, pass320, pass321, pass322, pass323, pass324, pass325, pass326, pass327, pass328, pass329, pass330, pass331, pass332, pass333, pass334, pass335, pass336, pass337, pass338, pass339, pass340, pass341, pass342, pass343, pass344, pass345, pass346, pass347, pass348, pass349, pass350, pass351, pass352, pass353, pass354, pass355, pass356, pass357, pass358, pass359, pass360, pass361, pass362, pass363, pass364, pass365, pass366, pass367, pass368, pass369, pass370, pass371, pass372, pass373, pass374, pass375, pass376, pass377, pass378, pass379, pass380, pass381, pass382, pass383]

theorem chunk05_keys : chunk05.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk05, List.all_cons, List.all_nil, Bool.true_and, hs320, hs321, hs322, hs323, hs324, hs325, hs326, hs327, hs328, hs329, hs330, hs331, hs332, hs333, hs334, hs335, hs336, hs337, hs338, hs339, hs340, hs341, hs342, hs343, hs344, hs345, hs346, hs347, hs348, hs349, hs350, hs351, hs352, hs353, hs354, hs355, hs356, hs357, hs358, hs359, hs360, hs361, hs362, hs363, hs364, hs365, hs366, hs367, hs368, hs369, hs370, hs371, hs372, hs373, hs374, hs375, hs376, hs377, hs378, hs379, hs380, hs381, hs382, hs383]

end AllDiagrams.NumericCompact29
