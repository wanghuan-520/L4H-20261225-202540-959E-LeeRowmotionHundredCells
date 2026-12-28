import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b192 : Bucket := ([541, 225, 285], [[12, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs192 : b192.2.all (fun w => decide (numericShortKey w = b192.1)) = true := by decide +kernel

private theorem pass192 : (mixedCheck b192 || distinguishes numericPairs b192) = true := by
  rw [show mixedCheck b192 = true from (numericMixedCheck_eq b192).symm.trans (by decide +kernel : numericMixedCheck b192 = true), Bool.true_or]

def b193 : Bucket := ([545, 193, 256], [[4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs193 : b193.2.all (fun w => decide (numericShortKey w = b193.1)) = true := by decide +kernel

private theorem pass193 : (mixedCheck b193 || distinguishes numericPairs b193) = true := by
  rw [show mixedCheck b193 = true from (numericMixedCheck_eq b193).symm.trans (by decide +kernel : numericMixedCheck b193 = true), Bool.true_or]

def b194 : Bucket := ([546, 195, 320], [[6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs194 : b194.2.all (fun w => decide (numericShortKey w = b194.1)) = true := by decide +kernel

private theorem pass194 : (mixedCheck b194 || distinguishes numericPairs b194) = true := by
  rw [show mixedCheck b194 = true from (numericMixedCheck_eq b194).symm.trans (by decide +kernel : numericMixedCheck b194 = true), Bool.true_or]

def b195 : Bucket := ([546, 225, 290], [[12, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs195 : b195.2.all (fun w => decide (numericShortKey w = b195.1)) = true := by decide +kernel

private theorem pass195 : (mixedCheck b195 || distinguishes numericPairs b195) = true := by
  rw [show mixedCheck b195 = true from (numericMixedCheck_eq b195).symm.trans (by decide +kernel : numericMixedCheck b195 = true), Bool.true_or]

def b196 : Bucket := ([549, 212, 306], [[8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs196 : b196.2.all (fun w => decide (numericShortKey w = b196.1)) = true := by decide +kernel

private theorem pass196 : (mixedCheck b196 || distinguishes numericPairs b196) = true := by
  rw [show mixedCheck b196 = true from (numericMixedCheck_eq b196).symm.trans (by decide +kernel : numericMixedCheck b196 = true), Bool.true_or]

def b197 : Bucket := ([549, 224, 294], [[8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs197 : b197.2.all (fun w => decide (numericShortKey w = b197.1)) = true := by decide +kernel

private theorem pass197 : (mixedCheck b197 || distinguishes numericPairs b197) = true := by
  rw [show mixedCheck b197 = true from (numericMixedCheck_eq b197).symm.trans (by decide +kernel : numericMixedCheck b197 = true), Bool.true_or]

def b198 : Bucket := ([550, 213, 306], [[9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs198 : b198.2.all (fun w => decide (numericShortKey w = b198.1)) = true := by decide +kernel

private theorem pass198 : (mixedCheck b198 || distinguishes numericPairs b198) = true := by
  rw [show mixedCheck b198 = true from (numericMixedCheck_eq b198).symm.trans (by decide +kernel : numericMixedCheck b198 = true), Bool.true_or]

def b199 : Bucket := ([552, 187, 262], [[5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs199 : b199.2.all (fun w => decide (numericShortKey w = b199.1)) = true := by decide +kernel

private theorem pass199 : (mixedCheck b199 || distinguishes numericPairs b199) = true := by
  rw [show mixedCheck b199 = true from (numericMixedCheck_eq b199).symm.trans (by decide +kernel : numericMixedCheck b199 = true), Bool.true_or]

def b200 : Bucket := ([554, 189, 280], [[6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs200 : b200.2.all (fun w => decide (numericShortKey w = b200.1)) = true := by decide +kernel

private theorem pass200 : (mixedCheck b200 || distinguishes numericPairs b200) = true := by
  rw [show mixedCheck b200 = true from (numericMixedCheck_eq b200).symm.trans (by decide +kernel : numericMixedCheck b200 = true), Bool.true_or]

def b201 : Bucket := ([554, 193, 330], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs201 : b201.2.all (fun w => decide (numericShortKey w = b201.1)) = true := by decide +kernel

private theorem pass201 : (mixedCheck b201 || distinguishes numericPairs b201) = true := by
  rw [show mixedCheck b201 = true from (numericMixedCheck_eq b201).symm.trans (by decide +kernel : numericMixedCheck b201 = true), Bool.true_or]

def b202 : Bucket := ([554, 229, 294], [[13, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs202 : b202.2.all (fun w => decide (numericShortKey w = b202.1)) = true := by decide +kernel

private theorem pass202 : (mixedCheck b202 || distinguishes numericPairs b202) = true := by
  rw [show mixedCheck b202 = true from (numericMixedCheck_eq b202).symm.trans (by decide +kernel : numericMixedCheck b202 = true), Bool.true_or]

def b203 : Bucket := ([556, 176, 274], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs203 : b203.2.all (fun w => decide (numericShortKey w = b203.1)) = true := by decide +kernel

private theorem pass203 : (mixedCheck b203 || distinguishes numericPairs b203) = true := by
  rw [show mixedCheck b203 = true from (numericMixedCheck_eq b203).symm.trans (by decide +kernel : numericMixedCheck b203 = true), Bool.true_or]

def b204 : Bucket := ([557, 229, 297], [[13, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs204 : b204.2.all (fun w => decide (numericShortKey w = b204.1)) = true := by decide +kernel

private theorem pass204 : (mixedCheck b204 || distinguishes numericPairs b204) = true := by
  rw [show mixedCheck b204 = true from (numericMixedCheck_eq b204).symm.trans (by decide +kernel : numericMixedCheck b204 = true), Bool.true_or]

def b205 : Bucket := ([559, 198, 330], [[8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs205 : b205.2.all (fun w => decide (numericShortKey w = b205.1)) = true := by decide +kernel

private theorem pass205 : (mixedCheck b205 || distinguishes numericPairs b205) = true := by
  rw [show mixedCheck b205 = true from (numericMixedCheck_eq b205).symm.trans (by decide +kernel : numericMixedCheck b205 = true), Bool.true_or]

def b206 : Bucket := ([560, 196, 265], [[5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs206 : b206.2.all (fun w => decide (numericShortKey w = b206.1)) = true := by decide +kernel

private theorem pass206 : (mixedCheck b206 || distinguishes numericPairs b206) = true := by
  rw [show mixedCheck b206 = true from (numericMixedCheck_eq b206).symm.trans (by decide +kernel : numericMixedCheck b206 = true), Bool.true_or]

def b207 : Bucket := ([560, 204, 268], [[4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs207 : b207.2.all (fun w => decide (numericShortKey w = b207.1)) = true := by decide +kernel

private theorem pass207 : (mixedCheck b207 || distinguishes numericPairs b207) = true := by
  rw [show mixedCheck b207 = true from (numericMixedCheck_eq b207).symm.trans (by decide +kernel : numericMixedCheck b207 = true), Bool.true_or]

def b208 : Bucket := ([561, 193, 272], [[4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs208 : b208.2.all (fun w => decide (numericShortKey w = b208.1)) = true := by decide +kernel

private theorem pass208 : (mixedCheck b208 || distinguishes numericPairs b208) = true := by
  rw [show mixedCheck b208 = true from (numericMixedCheck_eq b208).symm.trans (by decide +kernel : numericMixedCheck b208 = true), Bool.true_or]

def b209 : Bucket := ([561, 200, 330], [[7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs209 : b209.2.all (fun w => decide (numericShortKey w = b209.1)) = true := by decide +kernel

private theorem pass209 : (mixedCheck b209 || distinguishes numericPairs b209) = true := by
  rw [show mixedCheck b209 = true from (numericMixedCheck_eq b209).symm.trans (by decide +kernel : numericMixedCheck b209 = true), Bool.true_or]

def b210 : Bucket := ([561, 231, 299], [[14, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs210 : b210.2.all (fun w => decide (numericShortKey w = b210.1)) = true := by decide +kernel

private theorem pass210 : (mixedCheck b210 || distinguishes numericPairs b210) = true := by
  rw [show mixedCheck b210 = true from (numericMixedCheck_eq b210).symm.trans (by decide +kernel : numericMixedCheck b210 = true), Bool.true_or]

def b211 : Bucket := ([562, 231, 300], [[14, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs211 : b211.2.all (fun w => decide (numericShortKey w = b211.1)) = true := by decide +kernel

private theorem pass211 : (mixedCheck b211 || distinguishes numericPairs b211) = true := by
  rw [show mixedCheck b211 = true from (numericMixedCheck_eq b211).symm.trans (by decide +kernel : numericMixedCheck b211 = true), Bool.true_or]

def b212 : Bucket := ([563, 182, 266], [[4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs212 : b212.2.all (fun w => decide (numericShortKey w = b212.1)) = true := by decide +kernel

private theorem pass212 : (mixedCheck b212 || distinguishes numericPairs b212) = true := by
  rw [show mixedCheck b212 = true from (numericMixedCheck_eq b212).symm.trans (by decide +kernel : numericMixedCheck b212 = true), Bool.true_or]

def b213 : Bucket := ([566, 195, 340], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs213 : b213.2.all (fun w => decide (numericShortKey w = b213.1)) = true := by decide +kernel

private theorem pass213 : (mixedCheck b213 || distinguishes numericPairs b213) = true := by
  rw [show mixedCheck b213 = true from (numericMixedCheck_eq b213).symm.trans (by decide +kernel : numericMixedCheck b213 = true), Bool.true_or]

def b214 : Bucket := ([569, 223, 315], [[8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs214 : b214.2.all (fun w => decide (numericShortKey w = b214.1)) = true := by decide +kernel

private theorem pass214 : (mixedCheck b214 || distinguishes numericPairs b214) = true := by
  rw [show mixedCheck b214 = true from (numericMixedCheck_eq b214).symm.trans (by decide +kernel : numericMixedCheck b214 = true), Bool.true_or]

def b215 : Bucket := ([570, 168, 266], [[4, 4, 4, 4, 4, 4, 4, 1, 1]])

private theorem hs215 : b215.2.all (fun w => decide (numericShortKey w = b215.1)) = true := by decide +kernel

private theorem pass215 : (mixedCheck b215 || distinguishes numericPairs b215) = true := by
  rw [show mixedCheck b215 = true from (numericMixedCheck_eq b215).symm.trans (by decide +kernel : numericMixedCheck b215 = true), Bool.true_or]

def b216 : Bucket := ([570, 219, 320], [[8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs216 : b216.2.all (fun w => decide (numericShortKey w = b216.1)) = true := by decide +kernel

private theorem pass216 : (mixedCheck b216 || distinguishes numericPairs b216) = true := by
  rw [show mixedCheck b216 = true from (numericMixedCheck_eq b216).symm.trans (by decide +kernel : numericMixedCheck b216 = true), Bool.true_or]

def b217 : Bucket := ([575, 170, 274], [[4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs217 : b217.2.all (fun w => decide (numericShortKey w = b217.1)) = true := by decide +kernel

private theorem pass217 : (mixedCheck b217 || distinguishes numericPairs b217) = true := by
  rw [show mixedCheck b217 = true from (numericMixedCheck_eq b217).symm.trans (by decide +kernel : numericMixedCheck b217 = true), Bool.true_or]

def b218 : Bucket := ([576, 186, 284], [[4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs218 : b218.2.all (fun w => decide (numericShortKey w = b218.1)) = true := by decide +kernel

private theorem pass218 : (mixedCheck b218 || distinguishes numericPairs b218) = true := by
  rw [show mixedCheck b218 = true from (numericMixedCheck_eq b218).symm.trans (by decide +kernel : numericMixedCheck b218 = true), Bool.true_or]

def b219 : Bucket := ([577, 191, 283], [[7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs219 : b219.2.all (fun w => decide (numericShortKey w = b219.1)) = true := by decide +kernel

private theorem pass219 : (mixedCheck b219 || distinguishes numericPairs b219) = true := by
  rw [show mixedCheck b219 = true from (numericMixedCheck_eq b219).symm.trans (by decide +kernel : numericMixedCheck b219 = true), Bool.true_or]

def b220 : Bucket := ([579, 198, 282], [[5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs220 : b220.2.all (fun w => decide (numericShortKey w = b220.1)) = true := by decide +kernel

private theorem pass220 : (mixedCheck b220 || distinguishes numericPairs b220) = true := by
  rw [show mixedCheck b220 = true from (numericMixedCheck_eq b220).symm.trans (by decide +kernel : numericMixedCheck b220 = true), Bool.true_or]

def b221 : Bucket := ([579, 201, 286], [[4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs221 : b221.2.all (fun w => decide (numericShortKey w = b221.1)) = true := by decide +kernel

private theorem pass221 : (mixedCheck b221 || distinguishes numericPairs b221) = true := by
  rw [show mixedCheck b221 = true from (numericMixedCheck_eq b221).symm.trans (by decide +kernel : numericMixedCheck b221 = true), Bool.true_or]

def b222 : Bucket := ([580, 201, 348], [[6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs222 : b222.2.all (fun w => decide (numericShortKey w = b222.1)) = true := by decide +kernel

private theorem pass222 : (mixedCheck b222 || distinguishes numericPairs b222) = true := by
  rw [show mixedCheck b222 = true from (numericMixedCheck_eq b222).symm.trans (by decide +kernel : numericMixedCheck b222 = true), Bool.true_or]

def b223 : Bucket := ([580, 213, 336], [[9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs223 : b223.2.all (fun w => decide (numericShortKey w = b223.1)) = true := by decide +kernel

private theorem pass223 : (mixedCheck b223 || distinguishes numericPairs b223) = true := by
  rw [show mixedCheck b223 = true from (numericMixedCheck_eq b223).symm.trans (by decide +kernel : numericMixedCheck b223 = true), Bool.true_or]

def b224 : Bucket := ([581, 210, 280], [[5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs224 : b224.2.all (fun w => decide (numericShortKey w = b224.1)) = true := by decide +kernel

private theorem pass224 : (mixedCheck b224 || distinguishes numericPairs b224) = true := by
  rw [show mixedCheck b224 = true from (numericMixedCheck_eq b224).symm.trans (by decide +kernel : numericMixedCheck b224 = true), Bool.true_or]

def b225 : Bucket := ([585, 170, 272], [[4, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1]])

private theorem hs225 : b225.2.all (fun w => decide (numericShortKey w = b225.1)) = true := by decide +kernel

private theorem pass225 : (mixedCheck b225 || distinguishes numericPairs b225) = true := by
  rw [show mixedCheck b225 = true from (numericMixedCheck_eq b225).symm.trans (by decide +kernel : numericMixedCheck b225 = true), Bool.true_or]

def b226 : Bucket := ([585, 183, 306], [[4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs226 : b226.2.all (fun w => decide (numericShortKey w = b226.1)) = true := by decide +kernel

private theorem pass226 : (mixedCheck b226 || distinguishes numericPairs b226) = true := by
  rw [show mixedCheck b226 = true from (numericMixedCheck_eq b226).symm.trans (by decide +kernel : numericMixedCheck b226 = true), Bool.true_or]

def b227 : Bucket := ([589, 171, 276], [[4, 4, 4, 3, 3, 3, 3, 3, 3]])

private theorem hs227 : b227.2.all (fun w => decide (numericShortKey w = b227.1)) = true := by decide +kernel

private theorem pass227 : (mixedCheck b227 || distinguishes numericPairs b227) = true := by
  rw [show mixedCheck b227 = true from (numericMixedCheck_eq b227).symm.trans (by decide +kernel : numericMixedCheck b227 = true), Bool.true_or]

def b228 : Bucket := ([589, 222, 336], [[10, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs228 : b228.2.all (fun w => decide (numericShortKey w = b228.1)) = true := by decide +kernel

private theorem pass228 : (mixedCheck b228 || distinguishes numericPairs b228) = true := by
  rw [show mixedCheck b228 = true from (numericMixedCheck_eq b228).symm.trans (by decide +kernel : numericMixedCheck b228 = true), Bool.true_or]

def b229 : Bucket := ([590, 184, 294], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs229 : b229.2.all (fun w => decide (numericShortKey w = b229.1)) = true := by decide +kernel

private theorem pass229 : (mixedCheck b229 || distinguishes numericPairs b229) = true := by
  rw [show mixedCheck b229 = true from (numericMixedCheck_eq b229).symm.trans (by decide +kernel : numericMixedCheck b229 = true), Bool.true_or]

def b230 : Bucket := ([591, 192, 306], [[4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs230 : b230.2.all (fun w => decide (numericShortKey w = b230.1)) = true := by decide +kernel

private theorem pass230 : (mixedCheck b230 || distinguishes numericPairs b230) = true := by
  rw [show mixedCheck b230 = true from (numericMixedCheck_eq b230).symm.trans (by decide +kernel : numericMixedCheck b230 = true), Bool.true_or]

def b231 : Bucket := ([592, 201, 360], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs231 : b231.2.all (fun w => decide (numericShortKey w = b231.1)) = true := by decide +kernel

private theorem pass231 : (mixedCheck b231 || distinguishes numericPairs b231) = true := by
  rw [show mixedCheck b231 = true from (numericMixedCheck_eq b231).symm.trans (by decide +kernel : numericMixedCheck b231 = true), Bool.true_or]

def b232 : Bucket := ([595, 190, 284], [[6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs232 : b232.2.all (fun w => decide (numericShortKey w = b232.1)) = true := by decide +kernel

private theorem pass232 : (mixedCheck b232 || distinguishes numericPairs b232) = true := by
  rw [show mixedCheck b232 = true from (numericMixedCheck_eq b232).symm.trans (by decide +kernel : numericMixedCheck b232 = true), Bool.true_or]

def b233 : Bucket := ([595, 196, 280], [[4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs233 : b233.2.all (fun w => decide (numericShortKey w = b233.1)) = true := by decide +kernel

private theorem pass233 : (mixedCheck b233 || distinguishes numericPairs b233) = true := by
  rw [show mixedCheck b233 = true from (numericMixedCheck_eq b233).symm.trans (by decide +kernel : numericMixedCheck b233 = true), Bool.true_or]

def b234 : Bucket := ([595, 228, 336], [[9, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs234 : b234.2.all (fun w => decide (numericShortKey w = b234.1)) = true := by decide +kernel

private theorem pass234 : (mixedCheck b234 || distinguishes numericPairs b234) = true := by
  rw [show mixedCheck b234 = true from (numericMixedCheck_eq b234).symm.trans (by decide +kernel : numericMixedCheck b234 = true), Bool.true_or]

def b235 : Bucket := ([599, 191, 283], [[4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs235 : b235.2.all (fun w => decide (numericShortKey w = b235.1)) = true := by decide +kernel

private theorem pass235 : (mixedCheck b235 || distinguishes numericPairs b235) = true := by
  rw [show mixedCheck b235 = true from (numericMixedCheck_eq b235).symm.trans (by decide +kernel : numericMixedCheck b235 = true), Bool.true_or]

def b236 : Bucket := ([599, 204, 364], [[6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs236 : b236.2.all (fun w => decide (numericShortKey w = b236.1)) = true := by decide +kernel

private theorem pass236 : (mixedCheck b236 || distinguishes numericPairs b236) = true := by
  rw [show mixedCheck b236 = true from (numericMixedCheck_eq b236).symm.trans (by decide +kernel : numericMixedCheck b236 = true), Bool.true_or]

def b237 : Bucket := ([599, 206, 298], [[5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs237 : b237.2.all (fun w => decide (numericShortKey w = b237.1)) = true := by decide +kernel

private theorem pass237 : (mixedCheck b237 || distinguishes numericPairs b237) = true := by
  rw [show mixedCheck b237 = true from (numericMixedCheck_eq b237).symm.trans (by decide +kernel : numericMixedCheck b237 = true), Bool.true_or]

def b238 : Bucket := ([602, 190, 300], [[4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs238 : b238.2.all (fun w => decide (numericShortKey w = b238.1)) = true := by decide +kernel

private theorem pass238 : (mixedCheck b238 || distinguishes numericPairs b238) = true := by
  rw [show mixedCheck b238 = true from (numericMixedCheck_eq b238).symm.trans (by decide +kernel : numericMixedCheck b238 = true), Bool.true_or]

def b239 : Bucket := ([603, 204, 368], [[6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs239 : b239.2.all (fun w => decide (numericShortKey w = b239.1)) = true := by decide +kernel

private theorem pass239 : (mixedCheck b239 || distinguishes numericPairs b239) = true := by
  rw [show mixedCheck b239 = true from (numericMixedCheck_eq b239).symm.trans (by decide +kernel : numericMixedCheck b239 = true), Bool.true_or]

def b240 : Bucket := ([605, 222, 352], [[9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs240 : b240.2.all (fun w => decide (numericShortKey w = b240.1)) = true := by decide +kernel

private theorem pass240 : (mixedCheck b240 || distinguishes numericPairs b240) = true := by
  rw [show mixedCheck b240 = true from (numericMixedCheck_eq b240).symm.trans (by decide +kernel : numericMixedCheck b240 = true), Bool.true_or]

def b241 : Bucket := ([606, 215, 360], [[10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs241 : b241.2.all (fun w => decide (numericShortKey w = b241.1)) = true := by decide +kernel

private theorem pass241 : (mixedCheck b241 || distinguishes numericPairs b241) = true := by
  rw [show mixedCheck b241 = true from (numericMixedCheck_eq b241).symm.trans (by decide +kernel : numericMixedCheck b241 = true), Bool.true_or]

def b242 : Bucket := ([609, 189, 305], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs242 : b242.2.all (fun w => decide (numericShortKey w = b242.1)) = true := by decide +kernel

private theorem pass242 : (mixedCheck b242 || distinguishes numericPairs b242) = true := by
  rw [show mixedCheck b242 = true from (numericMixedCheck_eq b242).symm.trans (by decide +kernel : numericMixedCheck b242 = true), Bool.true_or]

def b243 : Bucket := ([609, 203, 375], [[7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs243 : b243.2.all (fun w => decide (numericShortKey w = b243.1)) = true := by decide +kernel

private theorem pass243 : (mixedCheck b243 || distinguishes numericPairs b243) = true := by
  rw [show mixedCheck b243 = true from (numericMixedCheck_eq b243).symm.trans (by decide +kernel : numericMixedCheck b243 = true), Bool.true_or]

def b244 : Bucket := ([610, 179, 284], [[4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs244 : b244.2.all (fun w => decide (numericShortKey w = b244.1)) = true := by decide +kernel

private theorem pass244 : (mixedCheck b244 || distinguishes numericPairs b244) = true := by
  rw [show mixedCheck b244 = true from (numericMixedCheck_eq b244).symm.trans (by decide +kernel : numericMixedCheck b244 = true), Bool.true_or]

def b245 : Bucket := ([612, 174, 297], [[5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs245 : b245.2.all (fun w => decide (numericShortKey w = b245.1)) = true := by decide +kernel

private theorem pass245 : (mixedCheck b245 || distinguishes numericPairs b245) = true := by
  rw [show mixedCheck b245 = true from (numericMixedCheck_eq b245).symm.trans (by decide +kernel : numericMixedCheck b245 = true), Bool.true_or]

def b246 : Bucket := ([613, 177, 286], [[4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs246 : b246.2.all (fun w => decide (numericShortKey w = b246.1)) = true := by decide +kernel

private theorem pass246 : (mixedCheck b246 || distinguishes numericPairs b246) = true := by
  rw [show mixedCheck b246 = true from (numericMixedCheck_eq b246).symm.trans (by decide +kernel : numericMixedCheck b246 = true), Bool.true_or]

def b247 : Bucket := ([613, 191, 307], [[4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs247 : b247.2.all (fun w => decide (numericShortKey w = b247.1)) = true := by decide +kernel

private theorem pass247 : (mixedCheck b247 || distinguishes numericPairs b247) = true := by
  rw [show mixedCheck b247 = true from (numericMixedCheck_eq b247).symm.trans (by decide +kernel : numericMixedCheck b247 = true), Bool.true_or]

def b248 : Bucket := ([613, 222, 360], [[10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs248 : b248.2.all (fun w => decide (numericShortKey w = b248.1)) = true := by decide +kernel

private theorem pass248 : (mixedCheck b248 || distinguishes numericPairs b248) = true := by
  rw [show mixedCheck b248 = true from (numericMixedCheck_eq b248).symm.trans (by decide +kernel : numericMixedCheck b248 = true), Bool.true_or]

def b249 : Bucket := ([614, 208, 375], [[7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs249 : b249.2.all (fun w => decide (numericShortKey w = b249.1)) = true := by decide +kernel

private theorem pass249 : (mixedCheck b249 || distinguishes numericPairs b249) = true := by
  rw [show mixedCheck b249 = true from (numericMixedCheck_eq b249).symm.trans (by decide +kernel : numericMixedCheck b249 = true), Bool.true_or]

def b250 : Bucket := ([615, 212, 372], [[8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs250 : b250.2.all (fun w => decide (numericShortKey w = b250.1)) = true := by decide +kernel

private theorem pass250 : (mixedCheck b250 || distinguishes numericPairs b250) = true := by
  rw [show mixedCheck b250 = true from (numericMixedCheck_eq b250).symm.trans (by decide +kernel : numericMixedCheck b250 = true), Bool.true_or]

def b251 : Bucket := ([616, 187, 294], [[5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs251 : b251.2.all (fun w => decide (numericShortKey w = b251.1)) = true := by decide +kernel

private theorem pass251 : (mixedCheck b251 || distinguishes numericPairs b251) = true := by
  rw [show mixedCheck b251 = true from (numericMixedCheck_eq b251).symm.trans (by decide +kernel : numericMixedCheck b251 = true), Bool.true_or]

def b252 : Bucket := ([616, 225, 360], [[10, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs252 : b252.2.all (fun w => decide (numericShortKey w = b252.1)) = true := by decide +kernel

private theorem pass252 : (mixedCheck b252 || distinguishes numericPairs b252) = true := by
  rw [show mixedCheck b252 = true from (numericMixedCheck_eq b252).symm.trans (by decide +kernel : numericMixedCheck b252 = true), Bool.true_or]

def b253 : Bucket := ([619, 188, 295], [[5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs253 : b253.2.all (fun w => decide (numericShortKey w = b253.1)) = true := by decide +kernel

private theorem pass253 : (mixedCheck b253 || distinguishes numericPairs b253) = true := by
  rw [show mixedCheck b253 = true from (numericMixedCheck_eq b253).symm.trans (by decide +kernel : numericMixedCheck b253 = true), Bool.true_or]

def b254 : Bucket := ([620, 229, 360], [[11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs254 : b254.2.all (fun w => decide (numericShortKey w = b254.1)) = true := by decide +kernel

private theorem pass254 : (mixedCheck b254 || distinguishes numericPairs b254) = true := by
  rw [show mixedCheck b254 = true from (numericMixedCheck_eq b254).symm.trans (by decide +kernel : numericMixedCheck b254 = true), Bool.true_or]

def b255 : Bucket := ([624, 186, 305], [[5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs255 : b255.2.all (fun w => decide (numericShortKey w = b255.1)) = true := by decide +kernel

private theorem pass255 : (mixedCheck b255 || distinguishes numericPairs b255) = true := by
  rw [show mixedCheck b255 = true from (numericMixedCheck_eq b255).symm.trans (by decide +kernel : numericMixedCheck b255 = true), Bool.true_or]

def chunk03 : List Bucket := [b192, b193, b194, b195, b196, b197, b198, b199, b200, b201, b202, b203, b204, b205, b206, b207, b208, b209, b210, b211, b212, b213, b214, b215, b216, b217, b218, b219, b220, b221, b222, b223, b224, b225, b226, b227, b228, b229, b230, b231, b232, b233, b234, b235, b236, b237, b238, b239, b240, b241, b242, b243, b244, b245, b246, b247, b248, b249, b250, b251, b252, b253, b254, b255]

theorem chunk03_checks : chunk03.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk03, List.all_cons, List.all_nil, Bool.true_and, pass192, pass193, pass194, pass195, pass196, pass197, pass198, pass199, pass200, pass201, pass202, pass203, pass204, pass205, pass206, pass207, pass208, pass209, pass210, pass211, pass212, pass213, pass214, pass215, pass216, pass217, pass218, pass219, pass220, pass221, pass222, pass223, pass224, pass225, pass226, pass227, pass228, pass229, pass230, pass231, pass232, pass233, pass234, pass235, pass236, pass237, pass238, pass239, pass240, pass241, pass242, pass243, pass244, pass245, pass246, pass247, pass248, pass249, pass250, pass251, pass252, pass253, pass254, pass255]

theorem chunk03_keys : chunk03.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk03, List.all_cons, List.all_nil, Bool.true_and, hs192, hs193, hs194, hs195, hs196, hs197, hs198, hs199, hs200, hs201, hs202, hs203, hs204, hs205, hs206, hs207, hs208, hs209, hs210, hs211, hs212, hs213, hs214, hs215, hs216, hs217, hs218, hs219, hs220, hs221, hs222, hs223, hs224, hs225, hs226, hs227, hs228, hs229, hs230, hs231, hs232, hs233, hs234, hs235, hs236, hs237, hs238, hs239, hs240, hs241, hs242, hs243, hs244, hs245, hs246, hs247, hs248, hs249, hs250, hs251, hs252, hs253, hs254, hs255]

end AllDiagrams.NumericCompact30
