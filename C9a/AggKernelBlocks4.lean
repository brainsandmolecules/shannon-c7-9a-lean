module

public import C9a.AggKernelCommon

@[expose] public section

namespace C9aShannon.AggKernel

open C9aShannon.AggData C9aShannon.BlocksData C9aShannon.AggIndexData

private theorem metaL_ok_4 : checkLeftBlockMeta 4 = true := by decide +kernel
private theorem metaR_ok_4 : checkRightBlockMeta 4 = true := by decide +kernel

private theorem lbins_ok_4_0_a : (_leftBins4_c0.take 12).all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_0_b : (_leftBins4_c0.drop 12).all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_0 : _leftBins4_c0.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins4_c0, List.all_append, lbins_ok_4_0_a, lbins_ok_4_0_b]; rfl
private theorem lbins_ok_4_1_a : (_leftBins4_c1.take 12).all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_1_b : (_leftBins4_c1.drop 12).all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_1 : _leftBins4_c1.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins4_c1, List.all_append, lbins_ok_4_1_a, lbins_ok_4_1_b]; rfl
private theorem lbins_ok_4_2_a : (_leftBins4_c2.take 12).all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_2_b : (_leftBins4_c2.drop 12).all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_2 : _leftBins4_c2.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by
  rw [← List.take_append_drop 12 _leftBins4_c2, List.all_append, lbins_ok_4_2_a, lbins_ok_4_2_b]; rfl
private theorem lbins_ok_4_3 : _leftBins4_c3.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_4 : _leftBins4_c4.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_5 : _leftBins4_c5.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_6 : _leftBins4_c6.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_7 : _leftBins4_c7.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_8 : _leftBins4_c8.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_9 : _leftBins4_c9.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_10 : _leftBins4_c10.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_11 : _leftBins4_c11.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_12 : _leftBins4_c12.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_13 : _leftBins4_c13.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel
private theorem lbins_ok_4_14 : _leftBins4_c14.all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by decide +kernel

private theorem rbins_ok_4_0_a : (_rightBins4_c0.take 12).all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_0_b : (_rightBins4_c0.drop 12).all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_0 : _rightBins4_c0.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins4_c0, List.all_append, rbins_ok_4_0_a, rbins_ok_4_0_b]; rfl
private theorem rbins_ok_4_1_a : (_rightBins4_c1.take 12).all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_1_b : (_rightBins4_c1.drop 12).all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_1 : _rightBins4_c1.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins4_c1, List.all_append, rbins_ok_4_1_a, rbins_ok_4_1_b]; rfl
private theorem rbins_ok_4_2_a : (_rightBins4_c2.take 12).all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_2_b : (_rightBins4_c2.drop 12).all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_2 : _rightBins4_c2.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by
  rw [← List.take_append_drop 12 _rightBins4_c2, List.all_append, rbins_ok_4_2_a, rbins_ok_4_2_b]; rfl
private theorem rbins_ok_4_3 : _rightBins4_c3.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_4 : _rightBins4_c4.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_5 : _rightBins4_c5.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_6 : _rightBins4_c6.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_7 : _rightBins4_c7.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_8 : _rightBins4_c8.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_9 : _rightBins4_c9.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel
private theorem rbins_ok_4_10 : _rightBins4_c10.all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by decide +kernel

private theorem all_lbins_ok_4 : (allLeftBins[4]!).all (checkLeftBin (allLeftBlockRows[4]!).size (leftRowRawT 4) statePackT) = true := by
  have heq : allLeftBins[4]! = leftBins4 := rfl
  rw [heq]; unfold leftBins4
  simp only [List.all_append, lbins_ok_4_0, lbins_ok_4_1, lbins_ok_4_2, lbins_ok_4_3, lbins_ok_4_4, lbins_ok_4_5, lbins_ok_4_6, lbins_ok_4_7, lbins_ok_4_8, lbins_ok_4_9, lbins_ok_4_10, lbins_ok_4_11, lbins_ok_4_12, lbins_ok_4_13, lbins_ok_4_14, Bool.and_true]

private theorem all_rbins_ok_4 : (allRightBins[4]!).all (checkRightBin (allRightBlockRows[4]!).size (rightRowRawT 4) statePackT) = true := by
  have heq : allRightBins[4]! = rightBins4 := rfl
  rw [heq]; unfold rightBins4
  simp only [List.all_append, rbins_ok_4_0, rbins_ok_4_1, rbins_ok_4_2, rbins_ok_4_3, rbins_ok_4_4, rbins_ok_4_5, rbins_ok_4_6, rbins_ok_4_7, rbins_ok_4_8, rbins_ok_4_9, rbins_ok_4_10, Bool.and_true]

theorem blockBins_ok_4 : checkBlockBins 4 = true := by
  unfold checkBlockBins; dsimp only
  rw [metaL_ok_4, all_lbins_ok_4, metaR_ok_4, all_rbins_ok_4]
  rfl

end C9aShannon.AggKernel
