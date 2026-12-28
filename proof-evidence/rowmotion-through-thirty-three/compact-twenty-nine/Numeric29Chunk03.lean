import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b192 : Bucket := ([520, 215, 275], [[13, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs192 : b192.2.all (fun w => decide (numericShortKey w = b192.1)) = true := by decide +kernel

private theorem baseline192 : (mixedCheck b192 || distinguishes numericPairs b192) = true := by
  rw [show mixedCheck b192 = true from (numericMixedCheck_eq b192).symm.trans (by decide +kernel : numericMixedCheck b192 = true), Bool.true_or]

private theorem pass192 : (mixedCheck b192 || distinguishes numericPairs b192 || distinguishes (singletonReturnKey 10) b192) = true := by
  rw [baseline192, Bool.true_or]

def b193 : Bucket := ([522, 216, 276], [[14, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [14, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs193 : b193.2.all (fun w => decide (numericShortKey w = b193.1)) = true := by decide +kernel

private theorem baseline193 : (mixedCheck b193 || distinguishes numericPairs b193) = true := by
  rw [show mixedCheck b193 = true from (numericMixedCheck_eq b193).symm.trans (by decide +kernel : numericMixedCheck b193 = true), Bool.true_or]

private theorem pass193 : (mixedCheck b193 || distinguishes numericPairs b193 || distinguishes (singletonReturnKey 10) b193) = true := by
  rw [baseline193, Bool.true_or]

def b194 : Bucket := ([524, 178, 248], [[5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs194 : b194.2.all (fun w => decide (numericShortKey w = b194.1)) = true := by decide +kernel

private theorem baseline194 : (mixedCheck b194 || distinguishes numericPairs b194) = true := by
  rw [show mixedCheck b194 = true from (numericMixedCheck_eq b194).symm.trans (by decide +kernel : numericMixedCheck b194 = true), Bool.true_or]

private theorem pass194 : (mixedCheck b194 || distinguishes numericPairs b194 || distinguishes (singletonReturnKey 10) b194) = true := by
  rw [baseline194, Bool.true_or]

def b195 : Bucket := ([525, 192, 250], [[4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs195 : b195.2.all (fun w => decide (numericShortKey w = b195.1)) = true := by decide +kernel

private theorem baseline195 : (mixedCheck b195 || distinguishes numericPairs b195) = true := by
  rw [show mixedCheck b195 = true from (numericMixedCheck_eq b195).symm.trans (by decide +kernel : numericMixedCheck b195 = true), Bool.true_or]

private theorem pass195 : (mixedCheck b195 || distinguishes numericPairs b195 || distinguishes (singletonReturnKey 10) b195) = true := by
  rw [baseline195, Bool.true_or]

def b196 : Bucket := ([526, 180, 265], [[6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs196 : b196.2.all (fun w => decide (numericShortKey w = b196.1)) = true := by decide +kernel

private theorem baseline196 : (mixedCheck b196 || distinguishes numericPairs b196) = true := by
  rw [show mixedCheck b196 = true from (numericMixedCheck_eq b196).symm.trans (by decide +kernel : numericMixedCheck b196 = true), Bool.true_or]

private theorem pass196 : (mixedCheck b196 || distinguishes numericPairs b196 || distinguishes (singletonReturnKey 10) b196) = true := by
  rw [baseline196, Bool.true_or]

def b197 : Bucket := ([530, 183, 256], [[4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs197 : b197.2.all (fun w => decide (numericShortKey w = b197.1)) = true := by decide +kernel

private theorem baseline197 : (mixedCheck b197 || distinguishes numericPairs b197) = true := by
  rw [show mixedCheck b197 = true from (numericMixedCheck_eq b197).symm.trans (by decide +kernel : numericMixedCheck b197 = true), Bool.true_or]

private theorem pass197 : (mixedCheck b197 || distinguishes numericPairs b197 || distinguishes (singletonReturnKey 10) b197) = true := by
  rw [baseline197, Bool.true_or]

def b198 : Bucket := ([530, 186, 250], [[5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs198 : b198.2.all (fun w => decide (numericShortKey w = b198.1)) = true := by decide +kernel

private theorem baseline198 : (mixedCheck b198 || distinguishes numericPairs b198) = true := by
  rw [show mixedCheck b198 = true from (numericMixedCheck_eq b198).symm.trans (by decide +kernel : numericMixedCheck b198 = true), Bool.true_or]

private theorem pass198 : (mixedCheck b198 || distinguishes numericPairs b198 || distinguishes (singletonReturnKey 10) b198) = true := by
  rw [baseline198, Bool.true_or]

def b199 : Bucket := ([530, 190, 310], [[7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs199 : b199.2.all (fun w => decide (numericShortKey w = b199.1)) = true := by decide +kernel

private theorem baseline199 : (mixedCheck b199 || distinguishes numericPairs b199) = true := by
  rw [show mixedCheck b199 = true from (numericMixedCheck_eq b199).symm.trans (by decide +kernel : numericMixedCheck b199 = true), Bool.true_or]

private theorem pass199 : (mixedCheck b199 || distinguishes numericPairs b199 || distinguishes (singletonReturnKey 10) b199) = true := by
  rw [baseline199, Bool.true_or]

def b200 : Bucket := ([533, 173, 251], [[4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs200 : b200.2.all (fun w => decide (numericShortKey w = b200.1)) = true := by decide +kernel

private theorem baseline200 : (mixedCheck b200 || distinguishes numericPairs b200) = true := by
  rw [show mixedCheck b200 = true from (numericMixedCheck_eq b200).symm.trans (by decide +kernel : numericMixedCheck b200 = true), Bool.true_or]

private theorem pass200 : (mixedCheck b200 || distinguishes numericPairs b200 || distinguishes (singletonReturnKey 10) b200) = true := by
  rw [baseline200, Bool.true_or]

def b201 : Bucket := ([534, 210, 294], [[8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs201 : b201.2.all (fun w => decide (numericShortKey w = b201.1)) = true := by decide +kernel

private theorem baseline201 : (mixedCheck b201 || distinguishes numericPairs b201) = true := by
  rw [show mixedCheck b201 = true from (numericMixedCheck_eq b201).symm.trans (by decide +kernel : numericMixedCheck b201 = true), Bool.true_or]

private theorem pass201 : (mixedCheck b201 || distinguishes numericPairs b201 || distinguishes (singletonReturnKey 10) b201) = true := by
  rw [baseline201, Bool.true_or]

def b202 : Bucket := ([536, 170, 264], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs202 : b202.2.all (fun w => decide (numericShortKey w = b202.1)) = true := by decide +kernel

private theorem baseline202 : (mixedCheck b202 || distinguishes numericPairs b202) = true := by
  rw [show mixedCheck b202 = true from (numericMixedCheck_eq b202).symm.trans (by decide +kernel : numericMixedCheck b202 = true), Bool.true_or]

private theorem pass202 : (mixedCheck b202 || distinguishes numericPairs b202 || distinguishes (singletonReturnKey 10) b202) = true := by
  rw [baseline202, Bool.true_or]

def b203 : Bucket := ([537, 207, 300], [[8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs203 : b203.2.all (fun w => decide (numericShortKey w = b203.1)) = true := by decide +kernel

private theorem baseline203 : (mixedCheck b203 || distinguishes numericPairs b203) = true := by
  rw [show mixedCheck b203 = true from (numericMixedCheck_eq b203).symm.trans (by decide +kernel : numericMixedCheck b203 = true), Bool.true_or]

private theorem pass203 : (mixedCheck b203 || distinguishes numericPairs b203 || distinguishes (singletonReturnKey 10) b203) = true := by
  rw [baseline203, Bool.true_or]

def b204 : Bucket := ([540, 150, 230], [[5, 4, 4, 4, 4, 4, 4]])

private theorem hs204 : b204.2.all (fun w => decide (numericShortKey w = b204.1)) = true := by decide +kernel

private theorem baseline204 : (mixedCheck b204 || distinguishes numericPairs b204) = true := by
  rw [show mixedCheck b204 = true from (numericMixedCheck_eq b204).symm.trans (by decide +kernel : numericMixedCheck b204 = true), Bool.true_or]

private theorem pass204 : (mixedCheck b204 || distinguishes numericPairs b204 || distinguishes (singletonReturnKey 10) b204) = true := by
  rw [baseline204, Bool.true_or]

def b205 : Bucket := ([540, 195, 315], [[9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs205 : b205.2.all (fun w => decide (numericShortKey w = b205.1)) = true := by decide +kernel

private theorem baseline205 : (mixedCheck b205 || distinguishes numericPairs b205) = true := by
  rw [show mixedCheck b205 = true from (numericMixedCheck_eq b205).symm.trans (by decide +kernel : numericMixedCheck b205 = true), Bool.true_or]

private theorem pass205 : (mixedCheck b205 || distinguishes numericPairs b205 || distinguishes (singletonReturnKey 10) b205) = true := by
  rw [baseline205, Bool.true_or]

def b206 : Bucket := ([541, 187, 324], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs206 : b206.2.all (fun w => decide (numericShortKey w = b206.1)) = true := by decide +kernel

private theorem baseline206 : (mixedCheck b206 || distinguishes numericPairs b206) = true := by
  rw [show mixedCheck b206 = true from (numericMixedCheck_eq b206).symm.trans (by decide +kernel : numericMixedCheck b206 = true), Bool.true_or]

private theorem pass206 : (mixedCheck b206 || distinguishes numericPairs b206 || distinguishes (singletonReturnKey 10) b206) = true := by
  rw [baseline206, Bool.true_or]

def b207 : Bucket := ([542, 176, 266], [[4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs207 : b207.2.all (fun w => decide (numericShortKey w = b207.1)) = true := by decide +kernel

private theorem baseline207 : (mixedCheck b207 || distinguishes numericPairs b207) = true := by
  rw [show mixedCheck b207 = true from (numericMixedCheck_eq b207).symm.trans (by decide +kernel : numericMixedCheck b207 = true), Bool.true_or]

private theorem pass207 : (mixedCheck b207 || distinguishes numericPairs b207 || distinguishes (singletonReturnKey 10) b207) = true := by
  rw [baseline207, Bool.true_or]

def b208 : Bucket := ([542, 187, 325], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs208 : b208.2.all (fun w => decide (numericShortKey w = b208.1)) = true := by decide +kernel

private theorem baseline208 : (mixedCheck b208 || distinguishes numericPairs b208) = true := by
  rw [show mixedCheck b208 = true from (numericMixedCheck_eq b208).symm.trans (by decide +kernel : numericMixedCheck b208 = true), Bool.true_or]

private theorem pass208 : (mixedCheck b208 || distinguishes numericPairs b208 || distinguishes (singletonReturnKey 10) b208) = true := by
  rw [baseline208, Bool.true_or]

def b209 : Bucket := ([544, 190, 324], [[6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs209 : b209.2.all (fun w => decide (numericShortKey w = b209.1)) = true := by decide +kernel

private theorem baseline209 : (mixedCheck b209 || distinguishes numericPairs b209) = true := by
  rw [show mixedCheck b209 = true from (numericMixedCheck_eq b209).symm.trans (by decide +kernel : numericMixedCheck b209 = true), Bool.true_or]

private theorem pass209 : (mixedCheck b209 || distinguishes numericPairs b209 || distinguishes (singletonReturnKey 10) b209) = true := by
  rw [baseline209, Bool.true_or]

def b210 : Bucket := ([545, 190, 268], [[4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs210 : b210.2.all (fun w => decide (numericShortKey w = b210.1)) = true := by decide +kernel

private theorem baseline210 : (mixedCheck b210 || distinguishes numericPairs b210) = true := by
  rw [show mixedCheck b210 = true from (numericMixedCheck_eq b210).symm.trans (by decide +kernel : numericMixedCheck b210 = true), Bool.true_or]

private theorem pass210 : (mixedCheck b210 || distinguishes numericPairs b210 || distinguishes (singletonReturnKey 10) b210) = true := by
  rw [baseline210, Bool.true_or]

def b211 : Bucket := ([546, 198, 262], [[5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs211 : b211.2.all (fun w => decide (numericShortKey w = b211.1)) = true := by decide +kernel

private theorem baseline211 : (mixedCheck b211 || distinguishes numericPairs b211) = true := by
  rw [show mixedCheck b211 = true from (numericMixedCheck_eq b211).symm.trans (by decide +kernel : numericMixedCheck b211 = true), Bool.true_or]

private theorem pass211 : (mixedCheck b211 || distinguishes numericPairs b211 || distinguishes (singletonReturnKey 10) b211) = true := by
  rw [baseline211, Bool.true_or]

def b212 : Bucket := ([547, 202, 315], [[9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs212 : b212.2.all (fun w => decide (numericShortKey w = b212.1)) = true := by decide +kernel

private theorem baseline212 : (mixedCheck b212 || distinguishes numericPairs b212) = true := by
  rw [show mixedCheck b212 = true from (numericMixedCheck_eq b212).symm.trans (by decide +kernel : numericMixedCheck b212 = true), Bool.true_or]

private theorem pass212 : (mixedCheck b212 || distinguishes numericPairs b212 || distinguishes (singletonReturnKey 10) b212) = true := by
  rw [baseline212, Bool.true_or]

def b213 : Bucket := ([548, 182, 268], [[7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs213 : b213.2.all (fun w => decide (numericShortKey w = b213.1)) = true := by decide +kernel

private theorem baseline213 : (mixedCheck b213 || distinguishes numericPairs b213) = true := by
  rw [show mixedCheck b213 = true from (numericMixedCheck_eq b213).symm.trans (by decide +kernel : numericMixedCheck b213 = true), Bool.true_or]

private theorem pass213 : (mixedCheck b213 || distinguishes numericPairs b213 || distinguishes (singletonReturnKey 10) b213) = true := by
  rw [baseline213, Bool.true_or]

def b214 : Bucket := ([548, 188, 266], [[5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs214 : b214.2.all (fun w => decide (numericShortKey w = b214.1)) = true := by decide +kernel

private theorem baseline214 : (mixedCheck b214 || distinguishes numericPairs b214) = true := by
  rw [show mixedCheck b214 = true from (numericMixedCheck_eq b214).symm.trans (by decide +kernel : numericMixedCheck b214 = true), Bool.true_or]

private theorem pass214 : (mixedCheck b214 || distinguishes numericPairs b214 || distinguishes (singletonReturnKey 10) b214) = true := by
  rw [baseline214, Bool.true_or]

def b215 : Bucket := ([550, 156, 252], [[5, 3, 3, 3, 3, 3, 3, 3, 3]])

private theorem hs215 : b215.2.all (fun w => decide (numericShortKey w = b215.1)) = true := by decide +kernel

private theorem baseline215 : (mixedCheck b215 || distinguishes numericPairs b215) = true := by
  rw [show mixedCheck b215 = true from (numericMixedCheck_eq b215).symm.trans (by decide +kernel : numericMixedCheck b215 = true), Bool.true_or]

private theorem pass215 : (mixedCheck b215 || distinguishes numericPairs b215 || distinguishes (singletonReturnKey 10) b215) = true := by
  rw [baseline215, Bool.true_or]

def b216 : Bucket := ([550, 212, 308], [[9, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (numericShortKey w = b216.1)) = true := by decide +kernel

private theorem baseline216 : (mixedCheck b216 || distinguishes numericPairs b216) = true := by
  rw [show mixedCheck b216 = true from (numericMixedCheck_eq b216).symm.trans (by decide +kernel : numericMixedCheck b216 = true), Bool.true_or]

private theorem pass216 : (mixedCheck b216 || distinguishes numericPairs b216 || distinguishes (singletonReturnKey 10) b216) = true := by
  rw [baseline216, Bool.true_or]

def b217 : Bucket := ([552, 192, 330], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs217 : b217.2.all (fun w => decide (numericShortKey w = b217.1)) = true := by decide +kernel

private theorem baseline217 : (mixedCheck b217 || distinguishes numericPairs b217) = true := by
  rw [show mixedCheck b217 = true from (numericMixedCheck_eq b217).symm.trans (by decide +kernel : numericMixedCheck b217 = true), Bool.true_or]

private theorem pass217 : (mixedCheck b217 || distinguishes numericPairs b217 || distinguishes (singletonReturnKey 10) b217) = true := by
  rw [baseline217, Bool.true_or]

def b218 : Bucket := ([555, 210, 315], [[10, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (numericShortKey w = b218.1)) = true := by decide +kernel

private theorem baseline218 : (mixedCheck b218 || distinguishes numericPairs b218) = true := by
  rw [show mixedCheck b218 = true from (numericMixedCheck_eq b218).symm.trans (by decide +kernel : numericMixedCheck b218 = true), Bool.true_or]

private theorem pass218 : (mixedCheck b218 || distinguishes numericPairs b218 || distinguishes (singletonReturnKey 10) b218) = true := by
  rw [baseline218, Bool.true_or]

def b219 : Bucket := ([557, 182, 287], [[4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs219 : b219.2.all (fun w => decide (numericShortKey w = b219.1)) = true := by decide +kernel

private theorem baseline219 : (mixedCheck b219 || distinguishes numericPairs b219) = true := by
  rw [show mixedCheck b219 = true from (numericMixedCheck_eq b219).symm.trans (by decide +kernel : numericMixedCheck b219 = true), Bool.true_or]

private theorem pass219 : (mixedCheck b219 || distinguishes numericPairs b219 || distinguishes (singletonReturnKey 10) b219) = true := by
  rw [baseline219, Bool.true_or]

def b220 : Bucket := ([557, 191, 336], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs220 : b220.2.all (fun w => decide (numericShortKey w = b220.1)) = true := by decide +kernel

private theorem baseline220 : (mixedCheck b220 || distinguishes numericPairs b220) = true := by
  rw [show mixedCheck b220 = true from (numericMixedCheck_eq b220).symm.trans (by decide +kernel : numericMixedCheck b220 = true), Bool.true_or]

private theorem pass220 : (mixedCheck b220 || distinguishes numericPairs b220 || distinguishes (singletonReturnKey 10) b220) = true := by
  rw [baseline220, Bool.true_or]

def b221 : Bucket := ([558, 192, 336], [[6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (numericShortKey w = b221.1)) = true := by decide +kernel

private theorem baseline221 : (mixedCheck b221 || distinguishes numericPairs b221) = true := by
  rw [show mixedCheck b221 = true from (numericMixedCheck_eq b221).symm.trans (by decide +kernel : numericMixedCheck b221 = true), Bool.true_or]

private theorem pass221 : (mixedCheck b221 || distinguishes numericPairs b221 || distinguishes (singletonReturnKey 10) b221) = true := by
  rw [baseline221, Bool.true_or]

def b222 : Bucket := ([559, 185, 262], [[4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs222 : b222.2.all (fun w => decide (numericShortKey w = b222.1)) = true := by decide +kernel

private theorem baseline222 : (mixedCheck b222 || distinguishes numericPairs b222) = true := by
  rw [show mixedCheck b222 = true from (numericMixedCheck_eq b222).symm.trans (by decide +kernel : numericMixedCheck b222 = true), Bool.true_or]

private theorem pass222 : (mixedCheck b222 || distinguishes numericPairs b222 || distinguishes (singletonReturnKey 10) b222) = true := by
  rw [baseline222, Bool.true_or]

def b223 : Bucket := ([560, 176, 278], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs223 : b223.2.all (fun w => decide (numericShortKey w = b223.1)) = true := by decide +kernel

private theorem baseline223 : (mixedCheck b223 || distinguishes numericPairs b223) = true := by
  rw [show mixedCheck b223 = true from (numericMixedCheck_eq b223).symm.trans (by decide +kernel : numericMixedCheck b223 = true), Bool.true_or]

private theorem pass223 : (mixedCheck b223 || distinguishes numericPairs b223 || distinguishes (singletonReturnKey 10) b223) = true := by
  rw [baseline223, Bool.true_or]

def b224 : Bucket := ([561, 207, 324], [[10, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs224 : b224.2.all (fun w => decide (numericShortKey w = b224.1)) = true := by decide +kernel

private theorem baseline224 : (mixedCheck b224 || distinguishes numericPairs b224) = true := by
  rw [show mixedCheck b224 = true from (numericMixedCheck_eq b224).symm.trans (by decide +kernel : numericMixedCheck b224 = true), Bool.true_or]

private theorem pass224 : (mixedCheck b224 || distinguishes numericPairs b224 || distinguishes (singletonReturnKey 10) b224) = true := by
  rw [baseline224, Bool.true_or]

def b225 : Bucket := ([563, 179, 279], [[4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs225 : b225.2.all (fun w => decide (numericShortKey w = b225.1)) = true := by decide +kernel

private theorem baseline225 : (mixedCheck b225 || distinguishes numericPairs b225) = true := by
  rw [show mixedCheck b225 = true from (numericMixedCheck_eq b225).symm.trans (by decide +kernel : numericMixedCheck b225 = true), Bool.true_or]

private theorem pass225 : (mixedCheck b225 || distinguishes numericPairs b225 || distinguishes (singletonReturnKey 10) b225) = true := by
  rw [baseline225, Bool.true_or]

def b226 : Bucket := ([565, 181, 266], [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs226 : b226.2.all (fun w => decide (numericShortKey w = b226.1)) = true := by decide +kernel

private theorem baseline226 : (mixedCheck b226 || distinguishes numericPairs b226) = true := by
  rw [show mixedCheck b226 = true from (numericMixedCheck_eq b226).symm.trans (by decide +kernel : numericMixedCheck b226 = true), Bool.true_or]

private theorem pass226 : (mixedCheck b226 || distinguishes numericPairs b226 || distinguishes (singletonReturnKey 10) b226) = true := by
  rw [baseline226, Bool.true_or]

def b227 : Bucket := ([565, 181, 269], [[6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs227 : b227.2.all (fun w => decide (numericShortKey w = b227.1)) = true := by decide +kernel

private theorem baseline227 : (mixedCheck b227 || distinguishes numericPairs b227) = true := by
  rw [show mixedCheck b227 = true from (numericMixedCheck_eq b227).symm.trans (by decide +kernel : numericMixedCheck b227 = true), Bool.true_or]

private theorem pass227 : (mixedCheck b227 || distinguishes numericPairs b227 || distinguishes (singletonReturnKey 10) b227) = true := by
  rw [baseline227, Bool.true_or]

def b228 : Bucket := ([565, 195, 280], [[5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (numericShortKey w = b228.1)) = true := by decide +kernel

private theorem baseline228 : (mixedCheck b228 || distinguishes numericPairs b228) = true := by
  rw [show mixedCheck b228 = true from (numericMixedCheck_eq b228).symm.trans (by decide +kernel : numericMixedCheck b228 = true), Bool.true_or]

private theorem pass228 : (mixedCheck b228 || distinguishes numericPairs b228 || distinguishes (singletonReturnKey 10) b228) = true := by
  rw [baseline228, Bool.true_or]

def b229 : Bucket := ([567, 166, 266], [[4, 4, 4, 4, 4, 4, 3, 1, 1]])

private theorem hs229 : b229.2.all (fun w => decide (numericShortKey w = b229.1)) = true := by decide +kernel

private theorem baseline229 : (mixedCheck b229 || distinguishes numericPairs b229) = true := by
  rw [show mixedCheck b229 = true from (numericMixedCheck_eq b229).symm.trans (by decide +kernel : numericMixedCheck b229 = true), Bool.true_or]

private theorem pass229 : (mixedCheck b229 || distinguishes numericPairs b229 || distinguishes (singletonReturnKey 10) b229) = true := by
  rw [baseline229, Bool.true_or]

def b230 : Bucket := ([567, 177, 297], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (numericShortKey w = b230.1)) = true := by decide +kernel

private theorem baseline230 : (mixedCheck b230 || distinguishes numericPairs b230) = true := by
  rw [show mixedCheck b230 = true from (numericMixedCheck_eq b230).symm.trans (by decide +kernel : numericMixedCheck b230 = true), Bool.true_or]

private theorem pass230 : (mixedCheck b230 || distinguishes numericPairs b230 || distinguishes (singletonReturnKey 10) b230) = true := by
  rw [baseline230, Bool.true_or]

def b231 : Bucket := ([568, 166, 272], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs231 : b231.2.all (fun w => decide (numericShortKey w = b231.1)) = true := by decide +kernel

private theorem baseline231 : (mixedCheck b231 || distinguishes numericPairs b231) = true := by
  rw [show mixedCheck b231 = true from (numericMixedCheck_eq b231).symm.trans (by decide +kernel : numericMixedCheck b231 = true), Bool.true_or]

private theorem pass231 : (mixedCheck b231 || distinguishes numericPairs b231 || distinguishes (singletonReturnKey 10) b231) = true := by
  rw [baseline231, Bool.true_or]

def b232 : Bucket := ([569, 179, 283], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs232 : b232.2.all (fun w => decide (numericShortKey w = b232.1)) = true := by decide +kernel

private theorem baseline232 : (mixedCheck b232 || distinguishes numericPairs b232) = true := by
  rw [show mixedCheck b232 = true from (numericMixedCheck_eq b232).symm.trans (by decide +kernel : numericMixedCheck b232 = true), Bool.true_or]

private theorem pass232 : (mixedCheck b232 || distinguishes numericPairs b232 || distinguishes (singletonReturnKey 10) b232) = true := by
  rw [baseline232, Bool.true_or]

def b233 : Bucket := ([570, 210, 330], [[9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs233 : b233.2.all (fun w => decide (numericShortKey w = b233.1)) = true := by decide +kernel

private theorem baseline233 : (mixedCheck b233 || distinguishes numericPairs b233) = true := by
  rw [show mixedCheck b233 = true from (numericMixedCheck_eq b233).symm.trans (by decide +kernel : numericMixedCheck b233 = true), Bool.true_or]

private theorem pass233 : (mixedCheck b233 || distinguishes numericPairs b233 || distinguishes (singletonReturnKey 10) b233) = true := by
  rw [baseline233, Bool.true_or]

def b234 : Bucket := ([576, 210, 336], [[10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs234 : b234.2.all (fun w => decide (numericShortKey w = b234.1)) = true := by decide +kernel

private theorem baseline234 : (mixedCheck b234 || distinguishes numericPairs b234) = true := by
  rw [show mixedCheck b234 = true from (numericMixedCheck_eq b234).symm.trans (by decide +kernel : numericMixedCheck b234 = true), Bool.true_or]

private theorem pass234 : (mixedCheck b234 || distinguishes numericPairs b234 || distinguishes (singletonReturnKey 10) b234) = true := by
  rw [baseline234, Bool.true_or]

def b235 : Bucket := ([577, 197, 350], [[7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (numericShortKey w = b235.1)) = true := by decide +kernel

private theorem baseline235 : (mixedCheck b235 || distinguishes numericPairs b235) = true := by
  rw [show mixedCheck b235 = true from (numericMixedCheck_eq b235).symm.trans (by decide +kernel : numericMixedCheck b235 = true), Bool.true_or]

private theorem pass235 : (mixedCheck b235 || distinguishes numericPairs b235 || distinguishes (singletonReturnKey 10) b235) = true := by
  rw [baseline235, Bool.true_or]

def b236 : Bucket := ([579, 167, 270], [[4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs236 : b236.2.all (fun w => decide (numericShortKey w = b236.1)) = true := by decide +kernel

private theorem baseline236 : (mixedCheck b236 || distinguishes numericPairs b236) = true := by
  rw [show mixedCheck b236 = true from (numericMixedCheck_eq b236).symm.trans (by decide +kernel : numericMixedCheck b236 = true), Bool.true_or]

private theorem pass236 : (mixedCheck b236 || distinguishes numericPairs b236 || distinguishes (singletonReturnKey 10) b236) = true := by
  rw [baseline236, Bool.true_or]

def b237 : Bucket := ([579, 167, 273], [[4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs237 : b237.2.all (fun w => decide (numericShortKey w = b237.1)) = true := by decide +kernel

private theorem baseline237 : (mixedCheck b237 || distinguishes numericPairs b237) = true := by
  rw [show mixedCheck b237 = true from (numericMixedCheck_eq b237).symm.trans (by decide +kernel : numericMixedCheck b237 = true), Bool.true_or]

private theorem pass237 : (mixedCheck b237 || distinguishes numericPairs b237 || distinguishes (singletonReturnKey 10) b237) = true := by
  rw [baseline237, Bool.true_or]

def b238 : Bucket := ([579, 201, 348], [[8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs238 : b238.2.all (fun w => decide (numericShortKey w = b238.1)) = true := by decide +kernel

private theorem baseline238 : (mixedCheck b238 || distinguishes numericPairs b238) = true := by
  rw [show mixedCheck b238 = true from (numericMixedCheck_eq b238).symm.trans (by decide +kernel : numericMixedCheck b238 = true), Bool.true_or]

private theorem pass238 : (mixedCheck b238 || distinguishes numericPairs b238 || distinguishes (singletonReturnKey 10) b238) = true := by
  rw [baseline238, Bool.true_or]

def b239 : Bucket := ([580, 170, 270], [[4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2]])

private theorem hs239 : b239.2.all (fun w => decide (numericShortKey w = b239.1)) = true := by decide +kernel

private theorem baseline239 : (mixedCheck b239 || distinguishes numericPairs b239) = true := by
  rw [show mixedCheck b239 = true from (numericMixedCheck_eq b239).symm.trans (by decide +kernel : numericMixedCheck b239 = true), Bool.true_or]

private theorem pass239 : (mixedCheck b239 || distinguishes numericPairs b239 || distinguishes (singletonReturnKey 10) b239) = true := by
  rw [baseline239, Bool.true_or]

def b240 : Bucket := ([582, 216, 336], [[9, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (numericShortKey w = b240.1)) = true := by decide +kernel

private theorem baseline240 : (mixedCheck b240 || distinguishes numericPairs b240) = true := by
  have pass : numericMixedCheck b240 = true :=
    numericMixedCheck_of_doubleton (a := [9, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (b := [11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) rfl
      (numericEmptyRows_ne_of_return [9, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] 28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  rw [← numericMixedCheck_eq b240, pass, Bool.true_or]

private theorem pass240 : (mixedCheck b240 || distinguishes numericPairs b240 || distinguishes (singletonReturnKey 10) b240) = true := by
  rw [baseline240, Bool.true_or]

def b241 : Bucket := ([584, 178, 278], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs241 : b241.2.all (fun w => decide (numericShortKey w = b241.1)) = true := by decide +kernel

private theorem baseline241 : (mixedCheck b241 || distinguishes numericPairs b241) = true := by
  rw [show mixedCheck b241 = true from (numericMixedCheck_eq b241).symm.trans (by decide +kernel : numericMixedCheck b241 = true), Bool.true_or]

private theorem pass241 : (mixedCheck b241 || distinguishes numericPairs b241 || distinguishes (singletonReturnKey 10) b241) = true := by
  rw [baseline241, Bool.true_or]

def b242 : Bucket := ([585, 168, 276], [[4, 4, 4, 3, 3, 3, 3, 3, 2]])

private theorem hs242 : b242.2.all (fun w => decide (numericShortKey w = b242.1)) = true := by decide +kernel

private theorem baseline242 : (mixedCheck b242 || distinguishes numericPairs b242) = true := by
  rw [show mixedCheck b242 = true from (numericMixedCheck_eq b242).symm.trans (by decide +kernel : numericMixedCheck b242 = true), Bool.true_or]

private theorem pass242 : (mixedCheck b242 || distinguishes numericPairs b242 || distinguishes (singletonReturnKey 10) b242) = true := by
  rw [baseline242, Bool.true_or]

def b243 : Bucket := ([585, 195, 360], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs243 : b243.2.all (fun w => decide (numericShortKey w = b243.1)) = true := by decide +kernel

private theorem baseline243 : (mixedCheck b243 || distinguishes numericPairs b243) = true := by
  rw [show mixedCheck b243 = true from (numericMixedCheck_eq b243).symm.trans (by decide +kernel : numericMixedCheck b243 = true), Bool.true_or]

private theorem pass243 : (mixedCheck b243 || distinguishes numericPairs b243 || distinguishes (singletonReturnKey 10) b243) = true := by
  rw [baseline243, Bool.true_or]

def b244 : Bucket := ([587, 179, 279], [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs244 : b244.2.all (fun w => decide (numericShortKey w = b244.1)) = true := by decide +kernel

private theorem baseline244 : (mixedCheck b244 || distinguishes numericPairs b244) = true := by
  rw [show mixedCheck b244 = true from (numericMixedCheck_eq b244).symm.trans (by decide +kernel : numericMixedCheck b244 = true), Bool.true_or]

private theorem pass244 : (mixedCheck b244 || distinguishes numericPairs b244 || distinguishes (singletonReturnKey 10) b244) = true := by
  rw [baseline244, Bool.true_or]

def b245 : Bucket := ([591, 177, 288], [[5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs245 : b245.2.all (fun w => decide (numericShortKey w = b245.1)) = true := by decide +kernel

private theorem baseline245 : (mixedCheck b245 || distinguishes numericPairs b245) = true := by
  rw [show mixedCheck b245 = true from (numericMixedCheck_eq b245).symm.trans (by decide +kernel : numericMixedCheck b245 = true), Bool.true_or]

private theorem pass245 : (mixedCheck b245 || distinguishes numericPairs b245 || distinguishes (singletonReturnKey 10) b245) = true := by
  rw [baseline245, Bool.true_or]

def b246 : Bucket := ([595, 171, 278], [[4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs246 : b246.2.all (fun w => decide (numericShortKey w = b246.1)) = true := by decide +kernel

private theorem baseline246 : (mixedCheck b246 || distinguishes numericPairs b246) = true := by
  rw [show mixedCheck b246 = true from (numericMixedCheck_eq b246).symm.trans (by decide +kernel : numericMixedCheck b246 = true), Bool.true_or]

private theorem pass246 : (mixedCheck b246 || distinguishes numericPairs b246 || distinguishes (singletonReturnKey 10) b246) = true := by
  rw [baseline246, Bool.true_or]

def b247 : Bucket := ([595, 187, 313], [[4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs247 : b247.2.all (fun w => decide (numericShortKey w = b247.1)) = true := by decide +kernel

private theorem baseline247 : (mixedCheck b247 || distinguishes numericPairs b247) = true := by
  rw [show mixedCheck b247 = true from (numericMixedCheck_eq b247).symm.trans (by decide +kernel : numericMixedCheck b247 = true), Bool.true_or]

private theorem pass247 : (mixedCheck b247 || distinguishes numericPairs b247 || distinguishes (singletonReturnKey 10) b247) = true := by
  rw [baseline247, Bool.true_or]

def b248 : Bucket := ([595, 215, 350], [[9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs248 : b248.2.all (fun w => decide (numericShortKey w = b248.1)) = true := by decide +kernel

private theorem baseline248 : (mixedCheck b248 || distinguishes numericPairs b248) = true := by
  rw [show mixedCheck b248 = true from (numericMixedCheck_eq b248).symm.trans (by decide +kernel : numericMixedCheck b248 = true), Bool.true_or]

private theorem pass248 : (mixedCheck b248 || distinguishes numericPairs b248 || distinguishes (singletonReturnKey 10) b248) = true := by
  rw [baseline248, Bool.true_or]

def b249 : Bucket := ([597, 207, 360], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs249 : b249.2.all (fun w => decide (numericShortKey w = b249.1)) = true := by decide +kernel

private theorem baseline249 : (mixedCheck b249 || distinguishes numericPairs b249) = true := by
  rw [show mixedCheck b249 = true from (numericMixedCheck_eq b249).symm.trans (by decide +kernel : numericMixedCheck b249 = true), Bool.true_or]

private theorem pass249 : (mixedCheck b249 || distinguishes numericPairs b249 || distinguishes (singletonReturnKey 10) b249) = true := by
  rw [baseline249, Bool.true_or]

def b250 : Bucket := ([597, 216, 351], [[11, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs250 : b250.2.all (fun w => decide (numericShortKey w = b250.1)) = true := by decide +kernel

private theorem baseline250 : (mixedCheck b250 || distinguishes numericPairs b250) = true := by
  rw [show mixedCheck b250 = true from (numericMixedCheck_eq b250).symm.trans (by decide +kernel : numericMixedCheck b250 = true), Bool.true_or]

private theorem pass250 : (mixedCheck b250 || distinguishes numericPairs b250 || distinguishes (singletonReturnKey 10) b250) = true := by
  rw [baseline250, Bool.true_or]

def b251 : Bucket := ([598, 217, 351], [[9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs251 : b251.2.all (fun w => decide (numericShortKey w = b251.1)) = true := by decide +kernel

private theorem baseline251 : (mixedCheck b251 || distinguishes numericPairs b251) = true := by
  rw [show mixedCheck b251 = true from (numericMixedCheck_eq b251).symm.trans (by decide +kernel : numericMixedCheck b251 = true), Bool.true_or]

private theorem pass251 : (mixedCheck b251 || distinguishes numericPairs b251 || distinguishes (singletonReturnKey 10) b251) = true := by
  rw [baseline251, Bool.true_or]

def b252 : Bucket := ([600, 186, 292], [[5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs252 : b252.2.all (fun w => decide (numericShortKey w = b252.1)) = true := by decide +kernel

private theorem baseline252 : (mixedCheck b252 || distinguishes numericPairs b252) = true := by
  rw [show mixedCheck b252 = true from (numericMixedCheck_eq b252).symm.trans (by decide +kernel : numericMixedCheck b252 = true), Bool.true_or]

private theorem pass252 : (mixedCheck b252 || distinguishes numericPairs b252 || distinguishes (singletonReturnKey 10) b252) = true := by
  rw [baseline252, Bool.true_or]

def b253 : Bucket := ([601, 181, 290], [[4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs253 : b253.2.all (fun w => decide (numericShortKey w = b253.1)) = true := by decide +kernel

private theorem baseline253 : (mixedCheck b253 || distinguishes numericPairs b253) = true := by
  rw [show mixedCheck b253 = true from (numericMixedCheck_eq b253).symm.trans (by decide +kernel : numericMixedCheck b253 = true), Bool.true_or]

private theorem pass253 : (mixedCheck b253 || distinguishes numericPairs b253 || distinguishes (singletonReturnKey 10) b253) = true := by
  rw [baseline253, Bool.true_or]

def b254 : Bucket := ([601, 184, 319], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs254 : b254.2.all (fun w => decide (numericShortKey w = b254.1)) = true := by decide +kernel

private theorem baseline254 : (mixedCheck b254 || distinguishes numericPairs b254) = true := by
  rw [show mixedCheck b254 = true from (numericMixedCheck_eq b254).symm.trans (by decide +kernel : numericMixedCheck b254 = true), Bool.true_or]

private theorem pass254 : (mixedCheck b254 || distinguishes numericPairs b254 || distinguishes (singletonReturnKey 10) b254) = true := by
  rw [baseline254, Bool.true_or]

def b255 : Bucket := ([601, 220, 351], [[12, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs255 : b255.2.all (fun w => decide (numericShortKey w = b255.1)) = true := by decide +kernel

private theorem baseline255 : (mixedCheck b255 || distinguishes numericPairs b255) = true := by
  rw [show mixedCheck b255 = true from (numericMixedCheck_eq b255).symm.trans (by decide +kernel : numericMixedCheck b255 = true), Bool.true_or]

private theorem pass255 : (mixedCheck b255 || distinguishes numericPairs b255 || distinguishes (singletonReturnKey 10) b255) = true := by
  rw [baseline255, Bool.true_or]

def chunk03 : List Bucket := [b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255]

theorem chunk03_checks : chunk03.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk03, List.all_cons, List.all_nil, Bool.true_and, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242, pass243, pass244, pass245, pass246, pass247, pass248, pass249, pass250, pass251, pass252, pass253, pass254, pass255]

theorem chunk03_keys : chunk03.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk03, List.all_cons, List.all_nil, Bool.true_and, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242, hs243, hs244, hs245, hs246, hs247, hs248, hs249, hs250, hs251, hs252, hs253, hs254, hs255]

end AllDiagrams.NumericCompact29
