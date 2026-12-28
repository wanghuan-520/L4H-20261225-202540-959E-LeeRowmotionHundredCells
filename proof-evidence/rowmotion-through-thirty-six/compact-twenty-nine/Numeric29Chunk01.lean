import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b64 : Bucket := ([334, 153, 151], [[3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs64 : b64.2.all (fun w => decide (numericShortKey w = b64.1)) = true := by decide +kernel

private theorem baseline64 : (mixedCheck b64 || distinguishes numericPairs b64) = true := by
  rw [show mixedCheck b64 = true from (numericMixedCheck_eq b64).symm.trans (by decide +kernel : numericMixedCheck b64 = true), Bool.true_or]

private theorem pass64 : (mixedCheck b64 || distinguishes numericPairs b64 || distinguishes (singletonReturnKey 10) b64) = true := by
  rw [baseline64, Bool.true_or]

def b65 : Bucket := ([335, 149, 137], [[4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs65 : b65.2.all (fun w => decide (numericShortKey w = b65.1)) = true := by decide +kernel

private theorem baseline65 : (mixedCheck b65 || distinguishes numericPairs b65) = true := by
  rw [show mixedCheck b65 = true from (numericMixedCheck_eq b65).symm.trans (by decide +kernel : numericMixedCheck b65 = true), Bool.true_or]

private theorem pass65 : (mixedCheck b65 || distinguishes numericPairs b65 || distinguishes (singletonReturnKey 10) b65) = true := by
  rw [baseline65, Bool.true_or]

def b66 : Bucket := ([338, 152, 156], [[6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs66 : b66.2.all (fun w => decide (numericShortKey w = b66.1)) = true := by decide +kernel

private theorem baseline66 : (mixedCheck b66 || distinguishes numericPairs b66) = true := by
  rw [show mixedCheck b66 = true from (numericMixedCheck_eq b66).symm.trans (by decide +kernel : numericMixedCheck b66 = true), Bool.true_or]

private theorem pass66 : (mixedCheck b66 || distinguishes numericPairs b66 || distinguishes (singletonReturnKey 10) b66) = true := by
  rw [baseline66, Bool.true_or]

def b67 : Bucket := ([340, 144, 166], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs67 : b67.2.all (fun w => decide (numericShortKey w = b67.1)) = true := by decide +kernel

private theorem baseline67 : (mixedCheck b67 || distinguishes numericPairs b67) = true := by
  rw [show mixedCheck b67 = true from (numericMixedCheck_eq b67).symm.trans (by decide +kernel : numericMixedCheck b67 = true), Bool.true_or]

private theorem pass67 : (mixedCheck b67 || distinguishes numericPairs b67 || distinguishes (singletonReturnKey 10) b67) = true := by
  rw [baseline67, Bool.true_or]

def b68 : Bucket := ([340, 156, 154], [[3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs68 : b68.2.all (fun w => decide (numericShortKey w = b68.1)) = true := by decide +kernel

private theorem baseline68 : (mixedCheck b68 || distinguishes numericPairs b68) = true := by
  rw [show mixedCheck b68 = true from (numericMixedCheck_eq b68).symm.trans (by decide +kernel : numericMixedCheck b68 = true), Bool.true_or]

private theorem pass68 : (mixedCheck b68 || distinguishes numericPairs b68 || distinguishes (singletonReturnKey 10) b68) = true := by
  rw [baseline68, Bool.true_or]

def b69 : Bucket := ([343, 150, 163], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs69 : b69.2.all (fun w => decide (numericShortKey w = b69.1)) = true := by decide +kernel

private theorem baseline69 : (mixedCheck b69 || distinguishes numericPairs b69) = true := by
  rw [show mixedCheck b69 = true from (numericMixedCheck_eq b69).symm.trans (by decide +kernel : numericMixedCheck b69 = true), Bool.true_or]

private theorem pass69 : (mixedCheck b69 || distinguishes numericPairs b69 || distinguishes (singletonReturnKey 10) b69) = true := by
  rw [baseline69, Bool.true_or]

def b70 : Bucket := ([344, 153, 161], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs70 : b70.2.all (fun w => decide (numericShortKey w = b70.1)) = true := by decide +kernel

private theorem baseline70 : (mixedCheck b70 || distinguishes numericPairs b70) = true := by
  rw [show mixedCheck b70 = true from (numericMixedCheck_eq b70).symm.trans (by decide +kernel : numericMixedCheck b70 = true), Bool.true_or]

private theorem pass70 : (mixedCheck b70 || distinguishes numericPairs b70 || distinguishes (singletonReturnKey 10) b70) = true := by
  rw [baseline70, Bool.true_or]

def b71 : Bucket := ([345, 151, 164], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1]])

private theorem hs71 : b71.2.all (fun w => decide (numericShortKey w = b71.1)) = true := by decide +kernel

private theorem baseline71 : (mixedCheck b71 || distinguishes numericPairs b71) = true := by
  rw [show mixedCheck b71 = true from (numericMixedCheck_eq b71).symm.trans (by decide +kernel : numericMixedCheck b71 = true), Bool.true_or]

private theorem pass71 : (mixedCheck b71 || distinguishes numericPairs b71 || distinguishes (singletonReturnKey 10) b71) = true := by
  rw [baseline71, Bool.true_or]

def b72 : Bucket := ([350, 170, 150], [[3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs72 : b72.2.all (fun w => decide (numericShortKey w = b72.1)) = true := by decide +kernel

private theorem baseline72 : (mixedCheck b72 || distinguishes numericPairs b72) = true := by
  rw [show mixedCheck b72 = true from (numericMixedCheck_eq b72).symm.trans (by decide +kernel : numericMixedCheck b72 = true), Bool.true_or]

private theorem pass72 : (mixedCheck b72 || distinguishes numericPairs b72 || distinguishes (singletonReturnKey 10) b72) = true := by
  rw [baseline72, Bool.true_or]

def b73 : Bucket := ([351, 150, 171], [[5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs73 : b73.2.all (fun w => decide (numericShortKey w = b73.1)) = true := by decide +kernel

private theorem baseline73 : (mixedCheck b73 || distinguishes numericPairs b73) = true := by
  rw [show mixedCheck b73 = true from (numericMixedCheck_eq b73).symm.trans (by decide +kernel : numericMixedCheck b73 = true), Bool.true_or]

private theorem pass73 : (mixedCheck b73 || distinguishes numericPairs b73 || distinguishes (singletonReturnKey 10) b73) = true := by
  rw [baseline73, Bool.true_or]

def b74 : Bucket := ([353, 187, 136], [[10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs74 : b74.2.all (fun w => decide (numericShortKey w = b74.1)) = true := by decide +kernel

private theorem baseline74 : (mixedCheck b74 || distinguishes numericPairs b74) = true := by
  rw [show mixedCheck b74 = true from (numericMixedCheck_eq b74).symm.trans (by decide +kernel : numericMixedCheck b74 = true), Bool.true_or]

private theorem pass74 : (mixedCheck b74 || distinguishes numericPairs b74 || distinguishes (singletonReturnKey 10) b74) = true := by
  rw [baseline74, Bool.true_or]

def b75 : Bucket := ([355, 155, 170], [[4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs75 : b75.2.all (fun w => decide (numericShortKey w = b75.1)) = true := by decide +kernel

private theorem baseline75 : (mixedCheck b75 || distinguishes numericPairs b75) = true := by
  rw [show mixedCheck b75 = true from (numericMixedCheck_eq b75).symm.trans (by decide +kernel : numericMixedCheck b75 = true), Bool.true_or]

private theorem pass75 : (mixedCheck b75 || distinguishes numericPairs b75 || distinguishes (singletonReturnKey 10) b75) = true := by
  rw [baseline75, Bool.true_or]

def b76 : Bucket := ([355, 165, 160], [[3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs76 : b76.2.all (fun w => decide (numericShortKey w = b76.1)) = true := by decide +kernel

private theorem baseline76 : (mixedCheck b76 || distinguishes numericPairs b76) = true := by
  rw [show mixedCheck b76 = true from (numericMixedCheck_eq b76).symm.trans (by decide +kernel : numericMixedCheck b76 = true), Bool.true_or]

private theorem pass76 : (mixedCheck b76 || distinguishes numericPairs b76 || distinguishes (singletonReturnKey 10) b76) = true := by
  rw [baseline76, Bool.true_or]

def b77 : Bucket := ([358, 152, 176], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs77 : b77.2.all (fun w => decide (numericShortKey w = b77.1)) = true := by decide +kernel

private theorem baseline77 : (mixedCheck b77 || distinguishes numericPairs b77) = true := by
  rw [show mixedCheck b77 = true from (numericMixedCheck_eq b77).symm.trans (by decide +kernel : numericMixedCheck b77 = true), Bool.true_or]

private theorem pass77 : (mixedCheck b77 || distinguishes numericPairs b77 || distinguishes (singletonReturnKey 10) b77) = true := by
  rw [baseline77, Bool.true_or]

def b78 : Bucket := ([358, 160, 168], [[3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs78 : b78.2.all (fun w => decide (numericShortKey w = b78.1)) = true := by decide +kernel

private theorem baseline78 : (mixedCheck b78 || distinguishes numericPairs b78) = true := by
  rw [show mixedCheck b78 = true from (numericMixedCheck_eq b78).symm.trans (by decide +kernel : numericMixedCheck b78 = true), Bool.true_or]

private theorem pass78 : (mixedCheck b78 || distinguishes numericPairs b78 || distinguishes (singletonReturnKey 10) b78) = true := by
  rw [baseline78, Bool.true_or]

def b79 : Bucket := ([364, 158, 176], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs79 : b79.2.all (fun w => decide (numericShortKey w = b79.1)) = true := by decide +kernel

private theorem baseline79 : (mixedCheck b79 || distinguishes numericPairs b79) = true := by
  rw [show mixedCheck b79 = true from (numericMixedCheck_eq b79).symm.trans (by decide +kernel : numericMixedCheck b79 = true), Bool.true_or]

private theorem pass79 : (mixedCheck b79 || distinguishes numericPairs b79 || distinguishes (singletonReturnKey 10) b79) = true := by
  rw [baseline79, Bool.true_or]

def b80 : Bucket := ([367, 166, 171], [[6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs80 : b80.2.all (fun w => decide (numericShortKey w = b80.1)) = true := by decide +kernel

private theorem baseline80 : (mixedCheck b80 || distinguishes numericPairs b80) = true := by
  rw [show mixedCheck b80 = true from (numericMixedCheck_eq b80).symm.trans (by decide +kernel : numericMixedCheck b80 = true), Bool.true_or]

private theorem pass80 : (mixedCheck b80 || distinguishes numericPairs b80 || distinguishes (singletonReturnKey 10) b80) = true := by
  rw [baseline80, Bool.true_or]

def b81 : Bucket := ([368, 167, 171], [[7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs81 : b81.2.all (fun w => decide (numericShortKey w = b81.1)) = true := by decide +kernel

private theorem baseline81 : (mixedCheck b81 || distinguishes numericPairs b81) = true := by
  rw [show mixedCheck b81 = true from (numericMixedCheck_eq b81).symm.trans (by decide +kernel : numericMixedCheck b81 = true), Bool.true_or]

private theorem pass81 : (mixedCheck b81 || distinguishes numericPairs b81 || distinguishes (singletonReturnKey 10) b81) = true := by
  rw [baseline81, Bool.true_or]

def b82 : Bucket := ([369, 195, 144], [[11, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs82 : b82.2.all (fun w => decide (numericShortKey w = b82.1)) = true := by decide +kernel

private theorem baseline82 : (mixedCheck b82 || distinguishes numericPairs b82) = true := by
  rw [show mixedCheck b82 = true from (numericMixedCheck_eq b82).symm.trans (by decide +kernel : numericMixedCheck b82 = true), Bool.true_or]

private theorem pass82 : (mixedCheck b82 || distinguishes numericPairs b82 || distinguishes (singletonReturnKey 10) b82) = true := by
  rw [baseline82, Bool.true_or]

def b83 : Bucket := ([371, 156, 185], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs83 : b83.2.all (fun w => decide (numericShortKey w = b83.1)) = true := by decide +kernel

private theorem baseline83 : (mixedCheck b83 || distinguishes numericPairs b83) = true := by
  rw [show mixedCheck b83 = true from (numericMixedCheck_eq b83).symm.trans (by decide +kernel : numericMixedCheck b83 = true), Bool.true_or]

private theorem pass83 : (mixedCheck b83 || distinguishes numericPairs b83 || distinguishes (singletonReturnKey 10) b83) = true := by
  rw [baseline83, Bool.true_or]

def b84 : Bucket := ([373, 164, 179], [[3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs84 : b84.2.all (fun w => decide (numericShortKey w = b84.1)) = true := by decide +kernel

private theorem baseline84 : (mixedCheck b84 || distinguishes numericPairs b84) = true := by
  rw [show mixedCheck b84 = true from (numericMixedCheck_eq b84).symm.trans (by decide +kernel : numericMixedCheck b84 = true), Bool.true_or]

private theorem pass84 : (mixedCheck b84 || distinguishes numericPairs b84 || distinguishes (singletonReturnKey 10) b84) = true := by
  rw [baseline84, Bool.true_or]

def b85 : Bucket := ([375, 171, 157], [[4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs85 : b85.2.all (fun w => decide (numericShortKey w = b85.1)) = true := by decide +kernel

private theorem baseline85 : (mixedCheck b85 || distinguishes numericPairs b85) = true := by
  rw [show mixedCheck b85 = true from (numericMixedCheck_eq b85).symm.trans (by decide +kernel : numericMixedCheck b85 = true), Bool.true_or]

private theorem pass85 : (mixedCheck b85 || distinguishes numericPairs b85 || distinguishes (singletonReturnKey 10) b85) = true := by
  rw [baseline85, Bool.true_or]

def b86 : Bucket := ([376, 162, 166], [[4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs86 : b86.2.all (fun w => decide (numericShortKey w = b86.1)) = true := by decide +kernel

private theorem baseline86 : (mixedCheck b86 || distinguishes numericPairs b86) = true := by
  rw [show mixedCheck b86 = true from (numericMixedCheck_eq b86).symm.trans (by decide +kernel : numericMixedCheck b86 = true), Bool.true_or]

private theorem pass86 : (mixedCheck b86 || distinguishes numericPairs b86 || distinguishes (singletonReturnKey 10) b86) = true := by
  rw [baseline86, Bool.true_or]

def b87 : Bucket := ([376, 163, 183], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs87 : b87.2.all (fun w => decide (numericShortKey w = b87.1)) = true := by decide +kernel

private theorem baseline87 : (mixedCheck b87 || distinguishes numericPairs b87) = true := by
  rw [show mixedCheck b87 = true from (numericMixedCheck_eq b87).symm.trans (by decide +kernel : numericMixedCheck b87 = true), Bool.true_or]

private theorem pass87 : (mixedCheck b87 || distinguishes numericPairs b87 || distinguishes (singletonReturnKey 10) b87) = true := by
  rw [baseline87, Bool.true_or]

def b88 : Bucket := ([378, 150, 198], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]])

private theorem hs88 : b88.2.all (fun w => decide (numericShortKey w = b88.1)) = true := by decide +kernel

private theorem baseline88 : (mixedCheck b88 || distinguishes numericPairs b88) = true := by
  rw [show mixedCheck b88 = true from (numericMixedCheck_eq b88).symm.trans (by decide +kernel : numericMixedCheck b88 = true), Bool.true_or]

private theorem pass88 : (mixedCheck b88 || distinguishes numericPairs b88 || distinguishes (singletonReturnKey 10) b88) = true := by
  rw [baseline88, Bool.true_or]

def b89 : Bucket := ([378, 162, 186], [[4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs89 : b89.2.all (fun w => decide (numericShortKey w = b89.1)) = true := by decide +kernel

private theorem baseline89 : (mixedCheck b89 || distinguishes numericPairs b89) = true := by
  rw [show mixedCheck b89 = true from (numericMixedCheck_eq b89).symm.trans (by decide +kernel : numericMixedCheck b89 = true), Bool.true_or]

private theorem pass89 : (mixedCheck b89 || distinguishes numericPairs b89 || distinguishes (singletonReturnKey 10) b89) = true := by
  rw [baseline89, Bool.true_or]

def b90 : Bucket := ([379, 165, 184], [[3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs90 : b90.2.all (fun w => decide (numericShortKey w = b90.1)) = true := by decide +kernel

private theorem baseline90 : (mixedCheck b90 || distinguishes numericPairs b90) = true := by
  rw [show mixedCheck b90 = true from (numericMixedCheck_eq b90).symm.trans (by decide +kernel : numericMixedCheck b90 = true), Bool.true_or]

private theorem pass90 : (mixedCheck b90 || distinguishes numericPairs b90 || distinguishes (singletonReturnKey 10) b90) = true := by
  rw [baseline90, Bool.true_or]

def b91 : Bucket := ([380, 160, 190], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs91 : b91.2.all (fun w => decide (numericShortKey w = b91.1)) = true := by decide +kernel

private theorem baseline91 : (mixedCheck b91 || distinguishes numericPairs b91) = true := by
  rw [show mixedCheck b91 = true from (numericMixedCheck_eq b91).symm.trans (by decide +kernel : numericMixedCheck b91 = true), Bool.true_or]

private theorem pass91 : (mixedCheck b91 || distinguishes numericPairs b91 || distinguishes (singletonReturnKey 10) b91) = true := by
  rw [baseline91, Bool.true_or]

def b92 : Bucket := ([381, 159, 192], [[3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1]])

private theorem hs92 : b92.2.all (fun w => decide (numericShortKey w = b92.1)) = true := by decide +kernel

private theorem baseline92 : (mixedCheck b92 || distinguishes numericPairs b92) = true := by
  rw [show mixedCheck b92 = true from (numericMixedCheck_eq b92).symm.trans (by decide +kernel : numericMixedCheck b92 = true), Bool.true_or]

private theorem pass92 : (mixedCheck b92 || distinguishes numericPairs b92 || distinguishes (singletonReturnKey 10) b92) = true := by
  rw [baseline92, Bool.true_or]

def b93 : Bucket := ([381, 201, 150], [[12, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs93 : b93.2.all (fun w => decide (numericShortKey w = b93.1)) = true := by decide +kernel

private theorem baseline93 : (mixedCheck b93 || distinguishes numericPairs b93) = true := by
  rw [show mixedCheck b93 = true from (numericMixedCheck_eq b93).symm.trans (by decide +kernel : numericMixedCheck b93 = true), Bool.true_or]

private theorem pass93 : (mixedCheck b93 || distinguishes numericPairs b93 || distinguishes (singletonReturnKey 10) b93) = true := by
  rw [baseline93, Bool.true_or]

def b94 : Bucket := ([382, 156, 196], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs94 : b94.2.all (fun w => decide (numericShortKey w = b94.1)) = true := by decide +kernel

private theorem baseline94 : (mixedCheck b94 || distinguishes numericPairs b94) = true := by
  rw [show mixedCheck b94 = true from (numericMixedCheck_eq b94).symm.trans (by decide +kernel : numericMixedCheck b94 = true), Bool.true_or]

private theorem pass94 : (mixedCheck b94 || distinguishes numericPairs b94 || distinguishes (singletonReturnKey 10) b94) = true := by
  rw [baseline94, Bool.true_or]

def b95 : Bucket := ([382, 165, 187], [[3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs95 : b95.2.all (fun w => decide (numericShortKey w = b95.1)) = true := by decide +kernel

private theorem baseline95 : (mixedCheck b95 || distinguishes numericPairs b95) = true := by
  rw [show mixedCheck b95 = true from (numericMixedCheck_eq b95).symm.trans (by decide +kernel : numericMixedCheck b95 = true), Bool.true_or]

private theorem pass95 : (mixedCheck b95 || distinguishes numericPairs b95 || distinguishes (singletonReturnKey 10) b95) = true := by
  rw [baseline95, Bool.true_or]

def b96 : Bucket := ([382, 167, 185], [[7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs96 : b96.2.all (fun w => decide (numericShortKey w = b96.1)) = true := by decide +kernel

private theorem baseline96 : (mixedCheck b96 || distinguishes numericPairs b96) = true := by
  rw [show mixedCheck b96 = true from (numericMixedCheck_eq b96).symm.trans (by decide +kernel : numericMixedCheck b96 = true), Bool.true_or]

private theorem pass96 : (mixedCheck b96 || distinguishes numericPairs b96 || distinguishes (singletonReturnKey 10) b96) = true := by
  rw [baseline96, Bool.true_or]

def b97 : Bucket := ([385, 185, 170], [[6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs97 : b97.2.all (fun w => decide (numericShortKey w = b97.1)) = true := by decide +kernel

private theorem baseline97 : (mixedCheck b97 || distinguishes numericPairs b97) = true := by
  rw [show mixedCheck b97 = true from (numericMixedCheck_eq b97).symm.trans (by decide +kernel : numericMixedCheck b97 = true), Bool.true_or]

private theorem pass97 : (mixedCheck b97 || distinguishes numericPairs b97 || distinguishes (singletonReturnKey 10) b97) = true := by
  rw [baseline97, Bool.true_or]

def b98 : Bucket := ([387, 177, 180], [[6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs98 : b98.2.all (fun w => decide (numericShortKey w = b98.1)) = true := by decide +kernel

private theorem baseline98 : (mixedCheck b98 || distinguishes numericPairs b98) = true := by
  rw [show mixedCheck b98 = true from (numericMixedCheck_eq b98).symm.trans (by decide +kernel : numericMixedCheck b98 = true), Bool.true_or]

private theorem pass98 : (mixedCheck b98 || distinguishes numericPairs b98 || distinguishes (singletonReturnKey 10) b98) = true := by
  rw [baseline98, Bool.true_or]

def b99 : Bucket := ([389, 149, 173], [[4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs99 : b99.2.all (fun w => decide (numericShortKey w = b99.1)) = true := by decide +kernel

private theorem baseline99 : (mixedCheck b99 || distinguishes numericPairs b99) = true := by
  rw [show mixedCheck b99 = true from (numericMixedCheck_eq b99).symm.trans (by decide +kernel : numericMixedCheck b99 = true), Bool.true_or]

private theorem pass99 : (mixedCheck b99 || distinguishes numericPairs b99 || distinguishes (singletonReturnKey 10) b99) = true := by
  rw [baseline99, Bool.true_or]

def b100 : Bucket := ([389, 205, 154], [[13, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs100 : b100.2.all (fun w => decide (numericShortKey w = b100.1)) = true := by decide +kernel

private theorem baseline100 : (mixedCheck b100 || distinguishes numericPairs b100) = true := by
  rw [show mixedCheck b100 = true from (numericMixedCheck_eq b100).symm.trans (by decide +kernel : numericMixedCheck b100 = true), Bool.true_or]

private theorem pass100 : (mixedCheck b100 || distinguishes numericPairs b100 || distinguishes (singletonReturnKey 10) b100) = true := by
  rw [baseline100, Bool.true_or]

def b101 : Bucket := ([390, 158, 202], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs101 : b101.2.all (fun w => decide (numericShortKey w = b101.1)) = true := by decide +kernel

private theorem baseline101 : (mixedCheck b101 || distinguishes numericPairs b101) = true := by
  rw [show mixedCheck b101 = true from (numericMixedCheck_eq b101).symm.trans (by decide +kernel : numericMixedCheck b101 = true), Bool.true_or]

private theorem pass101 : (mixedCheck b101 || distinguishes numericPairs b101 || distinguishes (singletonReturnKey 10) b101) = true := by
  rw [baseline101, Bool.true_or]

def b102 : Bucket := ([390, 164, 196], [[3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1]])

private theorem hs102 : b102.2.all (fun w => decide (numericShortKey w = b102.1)) = true := by decide +kernel

private theorem baseline102 : (mixedCheck b102 || distinguishes numericPairs b102) = true := by
  rw [show mixedCheck b102 = true from (numericMixedCheck_eq b102).symm.trans (by decide +kernel : numericMixedCheck b102 = true), Bool.true_or]

private theorem pass102 : (mixedCheck b102 || distinguishes numericPairs b102 || distinguishes (singletonReturnKey 10) b102) = true := by
  rw [baseline102, Bool.true_or]

def b103 : Bucket := ([392, 162, 200], [[3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs103 : b103.2.all (fun w => decide (numericShortKey w = b103.1)) = true := by decide +kernel

private theorem baseline103 : (mixedCheck b103 || distinguishes numericPairs b103) = true := by
  rw [show mixedCheck b103 = true from (numericMixedCheck_eq b103).symm.trans (by decide +kernel : numericMixedCheck b103 = true), Bool.true_or]

private theorem pass103 : (mixedCheck b103 || distinguishes numericPairs b103 || distinguishes (singletonReturnKey 10) b103) = true := by
  rw [baseline103, Bool.true_or]

def b104 : Bucket := ([392, 166, 196], [[4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs104 : b104.2.all (fun w => decide (numericShortKey w = b104.1)) = true := by decide +kernel

private theorem baseline104 : (mixedCheck b104 || distinguishes numericPairs b104) = true := by
  rw [show mixedCheck b104 = true from (numericMixedCheck_eq b104).symm.trans (by decide +kernel : numericMixedCheck b104 = true), Bool.true_or]

private theorem pass104 : (mixedCheck b104 || distinguishes numericPairs b104 || distinguishes (singletonReturnKey 10) b104) = true := by
  rw [baseline104, Bool.true_or]

def b105 : Bucket := ([392, 177, 185], [[3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs105 : b105.2.all (fun w => decide (numericShortKey w = b105.1)) = true := by decide +kernel

private theorem baseline105 : (mixedCheck b105 || distinguishes numericPairs b105) = true := by
  rw [show mixedCheck b105 = true from (numericMixedCheck_eq b105).symm.trans (by decide +kernel : numericMixedCheck b105 = true), Bool.true_or]

private theorem pass105 : (mixedCheck b105 || distinguishes numericPairs b105 || distinguishes (singletonReturnKey 10) b105) = true := by
  rw [baseline105, Bool.true_or]

def b106 : Bucket := ([393, 165, 198], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs106 : b106.2.all (fun w => decide (numericShortKey w = b106.1)) = true := by decide +kernel

private theorem baseline106 : (mixedCheck b106 || distinguishes numericPairs b106) = true := by
  rw [show mixedCheck b106 = true from (numericMixedCheck_eq b106).symm.trans (by decide +kernel : numericMixedCheck b106 = true), Bool.true_or]

private theorem pass106 : (mixedCheck b106 || distinguishes numericPairs b106 || distinguishes (singletonReturnKey 10) b106) = true := by
  rw [baseline106, Bool.true_or]

def b107 : Bucket := ([393, 207, 156], [[14, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs107 : b107.2.all (fun w => decide (numericShortKey w = b107.1)) = true := by decide +kernel

private theorem baseline107 : (mixedCheck b107 || distinguishes numericPairs b107) = true := by
  rw [show mixedCheck b107 = true from (numericMixedCheck_eq b107).symm.trans (by decide +kernel : numericMixedCheck b107 = true), Bool.true_or]

private theorem pass107 : (mixedCheck b107 || distinguishes numericPairs b107 || distinguishes (singletonReturnKey 10) b107) = true := by
  rw [baseline107, Bool.true_or]

def b108 : Bucket := ([396, 163, 203], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs108 : b108.2.all (fun w => decide (numericShortKey w = b108.1)) = true := by decide +kernel

private theorem baseline108 : (mixedCheck b108 || distinguishes numericPairs b108) = true := by
  rw [show mixedCheck b108 = true from (numericMixedCheck_eq b108).symm.trans (by decide +kernel : numericMixedCheck b108 = true), Bool.true_or]

private theorem pass108 : (mixedCheck b108 || distinguishes numericPairs b108 || distinguishes (singletonReturnKey 10) b108) = true := by
  rw [baseline108, Bool.true_or]

def b109 : Bucket := ([397, 167, 200], [[4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs109 : b109.2.all (fun w => decide (numericShortKey w = b109.1)) = true := by decide +kernel

private theorem baseline109 : (mixedCheck b109 || distinguishes numericPairs b109) = true := by
  rw [show mixedCheck b109 = true from (numericMixedCheck_eq b109).symm.trans (by decide +kernel : numericMixedCheck b109 = true), Bool.true_or]

private theorem pass109 : (mixedCheck b109 || distinguishes numericPairs b109 || distinguishes (singletonReturnKey 10) b109) = true := by
  rw [baseline109, Bool.true_or]

def b110 : Bucket := ([398, 152, 178], [[5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs110 : b110.2.all (fun w => decide (numericShortKey w = b110.1)) = true := by decide +kernel

private theorem baseline110 : (mixedCheck b110 || distinguishes numericPairs b110) = true := by
  rw [show mixedCheck b110 = true from (numericMixedCheck_eq b110).symm.trans (by decide +kernel : numericMixedCheck b110 = true), Bool.true_or]

private theorem pass110 : (mixedCheck b110 || distinguishes numericPairs b110 || distinguishes (singletonReturnKey 10) b110) = true := by
  rw [baseline110, Bool.true_or]

def b111 : Bucket := ([402, 162, 210], [[5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs111 : b111.2.all (fun w => decide (numericShortKey w = b111.1)) = true := by decide +kernel

private theorem baseline111 : (mixedCheck b111 || distinguishes numericPairs b111) = true := by
  rw [show mixedCheck b111 = true from (numericMixedCheck_eq b111).symm.trans (by decide +kernel : numericMixedCheck b111 = true), Bool.true_or]

private theorem pass111 : (mixedCheck b111 || distinguishes numericPairs b111 || distinguishes (singletonReturnKey 10) b111) = true := by
  rw [baseline111, Bool.true_or]

def b112 : Bucket := ([405, 173, 202], [[3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs112 : b112.2.all (fun w => decide (numericShortKey w = b112.1)) = true := by decide +kernel

private theorem baseline112 : (mixedCheck b112 || distinguishes numericPairs b112) = true := by
  rw [show mixedCheck b112 = true from (numericMixedCheck_eq b112).symm.trans (by decide +kernel : numericMixedCheck b112 = true), Bool.true_or]

private theorem pass112 : (mixedCheck b112 || distinguishes numericPairs b112 || distinguishes (singletonReturnKey 10) b112) = true := by
  rw [baseline112, Bool.true_or]

def b113 : Bucket := ([407, 177, 200], [[3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs113 : b113.2.all (fun w => decide (numericShortKey w = b113.1)) = true := by decide +kernel

private theorem baseline113 : (mixedCheck b113 || distinguishes numericPairs b113) = true := by
  rw [show mixedCheck b113 = true from (numericMixedCheck_eq b113).symm.trans (by decide +kernel : numericMixedCheck b113 = true), Bool.true_or]

private theorem pass113 : (mixedCheck b113 || distinguishes numericPairs b113 || distinguishes (singletonReturnKey 10) b113) = true := by
  rw [baseline113, Bool.true_or]

def b114 : Bucket := ([408, 175, 203], [[3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs114 : b114.2.all (fun w => decide (numericShortKey w = b114.1)) = true := by decide +kernel

private theorem baseline114 : (mixedCheck b114 || distinguishes numericPairs b114) = true := by
  rw [show mixedCheck b114 = true from (numericMixedCheck_eq b114).symm.trans (by decide +kernel : numericMixedCheck b114 = true), Bool.true_or]

private theorem pass114 : (mixedCheck b114 || distinguishes numericPairs b114 || distinguishes (singletonReturnKey 10) b114) = true := by
  rw [baseline114, Bool.true_or]

def b115 : Bucket := ([408, 180, 198], [[8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs115 : b115.2.all (fun w => decide (numericShortKey w = b115.1)) = true := by decide +kernel

private theorem baseline115 : (mixedCheck b115 || distinguishes numericPairs b115) = true := by
  rw [show mixedCheck b115 = true from (numericMixedCheck_eq b115).symm.trans (by decide +kernel : numericMixedCheck b115 = true), Bool.true_or]

private theorem pass115 : (mixedCheck b115 || distinguishes numericPairs b115 || distinguishes (singletonReturnKey 10) b115) = true := by
  rw [baseline115, Bool.true_or]

def b116 : Bucket := ([412, 165, 217], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs116 : b116.2.all (fun w => decide (numericShortKey w = b116.1)) = true := by decide +kernel

private theorem baseline116 : (mixedCheck b116 || distinguishes numericPairs b116) = true := by
  rw [show mixedCheck b116 = true from (numericMixedCheck_eq b116).symm.trans (by decide +kernel : numericMixedCheck b116 = true), Bool.true_or]

private theorem pass116 : (mixedCheck b116 || distinguishes numericPairs b116 || distinguishes (singletonReturnKey 10) b116) = true := by
  rw [baseline116, Bool.true_or]

def b117 : Bucket := ([412, 166, 216], [[6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs117 : b117.2.all (fun w => decide (numericShortKey w = b117.1)) = true := by decide +kernel

private theorem baseline117 : (mixedCheck b117 || distinguishes numericPairs b117) = true := by
  rw [show mixedCheck b117 = true from (numericMixedCheck_eq b117).symm.trans (by decide +kernel : numericMixedCheck b117 = true), Bool.true_or]

private theorem pass117 : (mixedCheck b117 || distinguishes numericPairs b117 || distinguishes (singletonReturnKey 10) b117) = true := by
  rw [baseline117, Bool.true_or]

def b118 : Bucket := ([412, 171, 211], [[3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs118 : b118.2.all (fun w => decide (numericShortKey w = b118.1)) = true := by decide +kernel

private theorem baseline118 : (mixedCheck b118 || distinguishes numericPairs b118) = true := by
  rw [show mixedCheck b118 = true from (numericMixedCheck_eq b118).symm.trans (by decide +kernel : numericMixedCheck b118 = true), Bool.true_or]

private theorem pass118 : (mixedCheck b118 || distinguishes numericPairs b118 || distinguishes (singletonReturnKey 10) b118) = true := by
  rw [baseline118, Bool.true_or]

def b119 : Bucket := ([420, 180, 210], [[8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs119 : b119.2.all (fun w => decide (numericShortKey w = b119.1)) = true := by decide +kernel

private theorem baseline119 : (mixedCheck b119 || distinguishes numericPairs b119) = true := by
  rw [show mixedCheck b119 = true from (numericMixedCheck_eq b119).symm.trans (by decide +kernel : numericMixedCheck b119 = true), Bool.true_or]

private theorem pass119 : (mixedCheck b119 || distinguishes numericPairs b119 || distinguishes (singletonReturnKey 10) b119) = true := by
  rw [baseline119, Bool.true_or]

def b120 : Bucket := ([422, 167, 225], [[3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs120 : b120.2.all (fun w => decide (numericShortKey w = b120.1)) = true := by decide +kernel

private theorem baseline120 : (mixedCheck b120 || distinguishes numericPairs b120) = true := by
  rw [show mixedCheck b120 = true from (numericMixedCheck_eq b120).symm.trans (by decide +kernel : numericMixedCheck b120 = true), Bool.true_or]

private theorem pass120 : (mixedCheck b120 || distinguishes numericPairs b120 || distinguishes (singletonReturnKey 10) b120) = true := by
  rw [baseline120, Bool.true_or]

def b121 : Bucket := ([423, 162, 231], [[5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs121 : b121.2.all (fun w => decide (numericShortKey w = b121.1)) = true := by decide +kernel

private theorem baseline121 : (mixedCheck b121 || distinguishes numericPairs b121) = true := by
  rw [show mixedCheck b121 = true from (numericMixedCheck_eq b121).symm.trans (by decide +kernel : numericMixedCheck b121 = true), Bool.true_or]

private theorem pass121 : (mixedCheck b121 || distinguishes numericPairs b121 || distinguishes (singletonReturnKey 10) b121) = true := by
  rw [baseline121, Bool.true_or]

def b122 : Bucket := ([424, 170, 224], [[3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs122 : b122.2.all (fun w => decide (numericShortKey w = b122.1)) = true := by decide +kernel

private theorem baseline122 : (mixedCheck b122 || distinguishes numericPairs b122) = true := by
  rw [show mixedCheck b122 = true from (numericMixedCheck_eq b122).symm.trans (by decide +kernel : numericMixedCheck b122 = true), Bool.true_or]

private theorem pass122 : (mixedCheck b122 || distinguishes numericPairs b122 || distinguishes (singletonReturnKey 10) b122) = true := by
  rw [baseline122, Bool.true_or]

def b123 : Bucket := ([426, 180, 216], [[7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs123 : b123.2.all (fun w => decide (numericShortKey w = b123.1)) = true := by decide +kernel

private theorem baseline123 : (mixedCheck b123 || distinguishes numericPairs b123) = true := by
  rw [show mixedCheck b123 = true from (numericMixedCheck_eq b123).symm.trans (by decide +kernel : numericMixedCheck b123 = true), Bool.true_or]

private theorem pass123 : (mixedCheck b123 || distinguishes numericPairs b123 || distinguishes (singletonReturnKey 10) b123) = true := by
  rw [baseline123, Bool.true_or]

def b124 : Bucket := ([427, 163, 199], [[4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs124 : b124.2.all (fun w => decide (numericShortKey w = b124.1)) = true := by decide +kernel

private theorem baseline124 : (mixedCheck b124 || distinguishes numericPairs b124) = true := by
  rw [show mixedCheck b124 = true from (numericMixedCheck_eq b124).symm.trans (by decide +kernel : numericMixedCheck b124 = true), Bool.true_or]

private theorem pass124 : (mixedCheck b124 || distinguishes numericPairs b124 || distinguishes (singletonReturnKey 10) b124) = true := by
  rw [baseline124, Bool.true_or]

def b125 : Bucket := ([428, 174, 224], [[3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs125 : b125.2.all (fun w => decide (numericShortKey w = b125.1)) = true := by decide +kernel

private theorem baseline125 : (mixedCheck b125 || distinguishes numericPairs b125) = true := by
  rw [show mixedCheck b125 = true from (numericMixedCheck_eq b125).symm.trans (by decide +kernel : numericMixedCheck b125 = true), Bool.true_or]

private theorem pass125 : (mixedCheck b125 || distinguishes numericPairs b125 || distinguishes (singletonReturnKey 10) b125) = true := by
  rw [baseline125, Bool.true_or]

def b126 : Bucket := ([430, 168, 232], [[3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs126 : b126.2.all (fun w => decide (numericShortKey w = b126.1)) = true := by decide +kernel

private theorem baseline126 : (mixedCheck b126 || distinguishes numericPairs b126) = true := by
  rw [show mixedCheck b126 = true from (numericMixedCheck_eq b126).symm.trans (by decide +kernel : numericMixedCheck b126 = true), Bool.true_or]

private theorem pass126 : (mixedCheck b126 || distinguishes numericPairs b126 || distinguishes (singletonReturnKey 10) b126) = true := by
  rw [baseline126, Bool.true_or]

def b127 : Bucket := ([430, 171, 229], [[3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs127 : b127.2.all (fun w => decide (numericShortKey w = b127.1)) = true := by decide +kernel

private theorem baseline127 : (mixedCheck b127 || distinguishes numericPairs b127) = true := by
  rw [show mixedCheck b127 = true from (numericMixedCheck_eq b127).symm.trans (by decide +kernel : numericMixedCheck b127 = true), Bool.true_or]

private theorem pass127 : (mixedCheck b127 || distinguishes numericPairs b127 || distinguishes (singletonReturnKey 10) b127) = true := by
  rw [baseline127, Bool.true_or]

def chunk01 : List Bucket := [b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127]

theorem chunk01_checks : chunk01.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk01, List.all_cons, List.all_nil, Bool.true_and, pass64, pass65, pass66, pass67, pass68, pass69, pass70, pass71, pass72, pass73, pass74, pass75, pass76, pass77, pass78, pass79, pass80, pass81, pass82, pass83, pass84, pass85, pass86, pass87, pass88, pass89, pass90, pass91, pass92, pass93, pass94, pass95, pass96, pass97, pass98, pass99, pass100, pass101, pass102, pass103, pass104, pass105, pass106, pass107, pass108, pass109, pass110, pass111, pass112, pass113, pass114, pass115, pass116, pass117, pass118, pass119, pass120, pass121, pass122, pass123, pass124, pass125, pass126, pass127]

theorem chunk01_keys : chunk01.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk01, List.all_cons, List.all_nil, Bool.true_and, hs64, hs65, hs66, hs67, hs68, hs69, hs70, hs71, hs72, hs73, hs74, hs75, hs76, hs77, hs78, hs79, hs80, hs81, hs82, hs83, hs84, hs85, hs86, hs87, hs88, hs89, hs90, hs91, hs92, hs93, hs94, hs95, hs96, hs97, hs98, hs99, hs100, hs101, hs102, hs103, hs104, hs105, hs106, hs107, hs108, hs109, hs110, hs111, hs112, hs113, hs114, hs115, hs116, hs117, hs118, hs119, hs120, hs121, hs122, hs123, hs124, hs125, hs126, hs127]

end AllDiagrams.NumericCompact29
